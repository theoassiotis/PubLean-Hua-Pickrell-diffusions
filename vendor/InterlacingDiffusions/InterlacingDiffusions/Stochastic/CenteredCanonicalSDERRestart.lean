module

public import InterlacingDiffusions.Stochastic.CenteredCanonicalDrivers
public import InterlacingDiffusions.Stochastic.CenteredRestartRegulator
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedItoLawTransport
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftPrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPositionKernel
public import Mathlib.MeasureTheory.Integral.Prod

/-! A deterministic restart of the canonical reflected equation uses
the actual shifted positions and the centered original pushes and drivers. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000
set_option maxHeartbeats 2400000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
open MatrixBougerol.CanonicalItoTimeShift
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

open ContinuousPathHorizon

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [LT κ]

local notation "Pair" => (ι → ℝ) × (κ → ℝ)
local notation "Inc" => (ι → ℝ) × (ι → ℝ) × (ι → ℝ)
local notation "V" => ReflectedPathValues ι κ
local notation "Path" => C(ℝ≥0,V)

private def wallContactValue (j : Option κ) (i : ι) : C(Pair,ℝ) :=
  match j with
  | some k => ⟨fun p => p.1 i-p.2 k, ((continuous_apply i).comp continuous_fst).sub
      ((continuous_apply k).comp continuous_snd)⟩
  | none => ContinuousMap.const _ 1

omit [Fintype ι] [Fintype κ] [LT κ] in
private theorem wallContactValue_zero_iff (j : Option κ) (i : ι) (p : Pair) :
    wallContactValue j i p = 0 ↔ ∃ k, j = some k ∧ p.1 i = p.2 k := by
  cases j with
  | none => simp [wallContactValue]
  | some k => simp [wallContactValue,sub_eq_zero]

/-- The original-coefficient stochastic equation and the two individual
contact supports hold on the literal centered positive-time restart law. -/
theorem centeredRestart_hasCanonicalReflectedSDER
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (w : InterlacingWallIndices ι κ)
    (ν : Measure Path) [IsProbabilityMeasure ν] (s : ℝ≥0)
    (h : HasCanonicalReflectedSDER ν a b I w) :
    let T : Path → Path := shiftCentered s
    let Q := ν.map T
    letI : IsProbabilityMeasure Q :=
      (Measure.isProbabilityMeasure_map_iff (measurable_shiftCentered (E := Pair) (G := Inc) s).aemeasurable).2
        inferInstance
    HasCanonicalReflectedSDER Q a b I w := by
  let T : Path → Path := shiftCentered s
  let Q := ν.map T
  let hQ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (measurable_shiftCentered (E := Pair) (G := Inc) s).aemeasurable).2
      inferInstance
  change HasCanonicalReflectedSDER Q a b I w
  intro i
  let ℱ := canonicalFiltration (E := V)
  let CX : C(V,ℝ) := ⟨fun p => p.1.1 i, (continuous_apply i).comp
    (continuous_fst.comp continuous_fst)⟩
  let CB := canonicalReflectedDriver (κ := κ) i
  let readL : C(Inc,ℝ) := ⟨fun p => p.1 i,(continuous_apply i).comp continuous_fst⟩
  let readU : C(Inc,ℝ) := ⟨fun p => p.2.1 i,(continuous_apply i).comp
    (continuous_fst.comp continuous_snd)⟩
  let L := readL.comp (⟨Prod.snd,continuous_snd⟩ : C(V,Inc))
  let U := readU.comp (⟨Prod.snd,continuous_snd⟩ : C(V,Inc))
  let X (t : ℝ≥0) (p : Path) := CX (p t)
  let B (t : ℝ≥0) (p : Path) := CB (p t)
  let σ (r : ℝ) := Real.sqrt (2*a r)
  let K (t : ℝ≥0) (p : Path) := interiorCoefficient I σ (X t p)
  have hT : Measurable T := measurable_shiftCentered s
  obtain ⟨hB,hInd,hKa,hKc,hIn,hEq,hL,hU⟩ := h i
  have hBa : StronglyAdapted ℱ B := canonicalFiltration_adapted CB
  obtain ⟨hBQ,hIndQ⟩ := centeredRestart_driver_contract ν s i hB hInd
  have hKaQ : StronglyAdapted ℱ K := by
    intro t
    have hXa : StronglyMeasurable[ℱ t] (X t) := canonicalFiltration_adapted CX t
    have hσ : ContinuousOn σ I := Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.mul R.diffusion.continuousOn)
    exact ((measurable_interiorCoefficient R.isOpen.measurableSet hσ).comp hXa.measurable).stronglyMeasurable
  have hInQ : ∀ᵐ (p : Path) ∂Q, ∀ t : ℝ≥0, X t p ∈ I := by
    have hOpen : IsOpen (CX ⁻¹' I) := R.isOpen.preimage CX.continuous
    apply (ae_map_iff hT.aemeasurable
      (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem hOpen.isLocallyClosed)).2
    exact hIn.mono fun p hp t => (hp (s+t)).1
  have hInQ' : ∀ᵐ (p : Path) ∂Q, ∀ t : ℝ≥0, X t p ∈ I ∧ K t p = σ (X t p) :=
    hInQ.mono fun p hp t => ⟨hp t,interiorCoefficient_eq_of_mem σ (hp t)⟩
  have hKcQ : ∀ᵐ (p : Path) ∂Q, Continuous (fun t => K t p) := by
    filter_upwards [hInQ'] with p hp
    have hσ : ContinuousOn σ I := Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.mul R.diffusion.continuousOn)
    exact (hσ.comp_continuous (CX.continuous.comp p.continuous) (fun t => (hp t).1)).congr
      (fun t => (hp t).2.symm)
  refine ⟨hBQ,hIndQ,hKaQ,hKcQ,hInQ',?_,?_,?_⟩
  · let A (t : ℝ≥0) (p : Path) := ∫ r in Ioc (0 : ℝ) (t : ℝ),
      interiorCoefficient I b (X r.toNNReal p)
    let D (t : ℝ≥0) (p : Path) := X t p-X 0 p-A t p-(L (p t)-U (p t))
    have hAeq (Q' : Measure Path) (hQ' : ∀ᵐ (p : Path) ∂Q', ∀ t : ℝ≥0, X t p ∈ I) :
        ∀ᵐ (p : Path) ∂Q', ∀ t : ℝ≥0, A t p = ∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal p) := by
      filter_upwards [hQ'] with p hp t
      exact integral_congr_ae (Eventually.of_forall fun r => interiorCoefficient_eq_of_mem b (hp r.toNNReal))
    have hAm (t : ℝ≥0) : Measurable (A t) := by
      have hXm : Continuous (fun q : Path × ℝ => X q.2.toNNReal q.1) :=
        CX.continuous.comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
      have h := (measurable_interiorCoefficient R.isOpen.measurableSet R.drift).comp hXm.measurable
      exact h.stronglyMeasurable.integral_prod_right'.measurable
    have hDm (t : ℝ≥0) : Measurable (D t) := by
      have hXm (r : ℝ≥0) : Measurable (X r) := CX.continuous.measurable.comp (ContinuousMap.measurable_eval r)
      have hLm := L.continuous.measurable.comp (ContinuousMap.measurable_eval t)
      have hUm := U.continuous.measurable.comp (ContinuousMap.measurable_eval t)
      exact (((hXm t).sub (hXm 0)).sub (hAm t)).sub (hLm.sub hUm)
    have hId : IdentDistrib T (id : Path → Path) ν Q :=
      ⟨hT.aemeasurable,measurable_id.aemeasurable,(Measure.map_id (μ := Q)).symm⟩
    have hDrift (Q' : Measure Path) (hQ' : ∀ᵐ (p : Path) ∂Q', ∀ t : ℝ≥0, X t p ∈ I) :
        ∀ᵐ (p : Path) ∂Q', Continuous (fun t => b (X t p)) := hQ'.mono fun p hp =>
      R.drift.comp_continuous (CX.continuous.comp p.continuous) hp
    have hRaw : ∀ᵐ (p : Path) ∂ν, ∀ t : ℝ≥0, D t (T p) =
        continuousLocalIto (shiftedBrownian_isBrownian hB s) (shiftedFiltration ℱ s)
        (shiftedBrownian_adapted ℱ B hBa s) (shiftedBrownian_increment_indep ℱ B hInd s)
        (shiftedIntegrand K s) (shiftedIntegrand_adapted ℱ K hKa s)
        (shiftedIntegrand_continuous K hKc s) t p := by
      filter_upwards [hIn,hEq,hDrift ν (hIn.mono fun _ hp t => (hp t).1),
        continuousLocalIto_timeShift hB ℱ hBa hInd K hKa hKc s] with p hi he hc hs t
      have hAshift : A t (T p) = ∫ r in Ioc (0 : ℝ) (t : ℝ), b (X (s+r.toNNReal) p) :=
        integral_congr_ae (Eventually.of_forall fun r => interiorCoefficient_eq_of_mem b (hi (s+r.toNNReal)).1)
      have hDrift' := ScalarStartLaw.scalarDriftIntegral_timeShift (fun r => b (X r p)) hc s t
      have hz : X 0 (T p) = X s p := by simp only [X,T,shiftCentered,recenter_apply,shift_apply,add_zero]; rfl
      have hx : X t (T p) = X (s+t) p := rfl
      have hls : L (T p t) = L (p (s+t))-L (p s) := by
        simp only [T,shiftCentered,recenter_apply,shift_apply,add_zero,L,readL,ContinuousMap.comp_apply,
          ContinuousMap.coe_mk,Prod.fst_sub,Pi.sub_apply]
      have hus : U (T p t) = U (p (s+t))-U (p s) := by
        simp only [T,shiftCentered,recenter_apply,shift_apply,add_zero,U,readU,ContinuousMap.comp_apply,
          ContinuousMap.coe_mk,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply]
      unfold D
      rw [hx,hz,hAshift,hls,hus]
      have hRawEq (r : ℝ≥0) : X r p-X 0 p-(∫ z in Ioc (0 : ℝ) (r : ℝ), b (X z.toNNReal p)) -
            (L (p r)-U (p r)) =
          continuousLocalIto hB ℱ hBa hInd K hKa hKc r p := he r
      linarith only [hRawEq (s+t),hRawEq s,hDrift',hs t]
    let J := continuousLocalIto hBQ ℱ hBa hIndQ K hKaQ hKcQ
    have hOne (t : ℝ≥0) : D t =ᵐ[Q] J t := by
      have hT₁ (r : ℝ≥0) (p : Path) :
          B r (T p) = shiftedBrownian B s r p ∧ K r (T p) = shiftedIntegrand K s r p :=
        ⟨canonicalReflectedDriver_shiftCentered_apply i s r p,rfl⟩
      have hTrans := continuousLocalIto_eq_of_window_identDistrib (shiftedBrownian_isBrownian hB s) hBQ
        (shiftedFiltration ℱ s) ℱ (shiftedBrownian_adapted ℱ B hBa s) hBa
        (shiftedBrownian_increment_indep ℱ B hInd s) hIndQ
        (shiftedIntegrand_adapted ℱ K hKa s) hKaQ (shiftedIntegrand_continuous K hKc s) hKcQ
        T id hId B K (fun r => ((hBa r).mono (ℱ.le r)).measurable)
        (fun r => ((hKaQ r).mono (ℱ.le r)).measurable) t (D t) (hDm t)
        (Eventually.of_forall fun p r _ => hT₁ r p)
        (Eventually.of_forall fun _ _ _ => ⟨rfl,rfl⟩)
        (hRaw.mono fun _ hp => hp t)
      exact hTrans
    have hDc : ∀ᵐ (p : Path) ∂Q, Continuous (fun t => D t p) := by
      filter_upwards [hDrift Q hInQ,hAeq Q hInQ] with p hc ha
      have hAc := continuous_time_integral_of_path (fun t f => b (X t f)) p hc
      exact (((CX.continuous.comp p.continuous).sub continuous_const).sub (hAc.congr fun t => (ha t).symm)).sub
        ((L.continuous.comp p.continuous).sub (U.continuous.comp p.continuous))
    have hJc := (continuousLocalIto_spec hBQ ℱ hBa hIndQ K hKaQ hKcQ).2.1
    have hFull := continuous_process_indistinguishable D J hDc hJc hOne
    filter_upwards [hFull,hAeq Q hInQ] with p hp ha t
    have he := hp t
    change D t p = J t p at he
    change X t p-X 0 p-(∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal p))-
      (L (p t)-U (p t)) = J t p
    simpa only [D,ha] using he
  · have hSupp : ∀ᵐ (p : Path) ∂ν, Monotone (fun t => readL (p t).2) ∧
        ∀ᵐ t ∂(canonicalPathRegulator L p).measure, wallContactValue (w.lower i) i (p t).1 = 0 :=
      hL.mono fun p hp => ⟨hp.1,hp.2.2.mono fun t ht => (wallContactValue_zero_iff _ _ _).2 ht⟩
    exact (ae_canonicalContact_of_shiftCentered ν s readL (fun _ _ => rfl) (wallContactValue (w.lower i) i)
      hSupp).mono fun p hp => ⟨hp.1,hp.2.1,hp.2.2.mono fun t ht => (wallContactValue_zero_iff _ _ _).1 ht⟩
  · have hSupp : ∀ᵐ (p : Path) ∂ν, Monotone (fun t => readU (p t).2) ∧
        ∀ᵐ t ∂(canonicalPathRegulator U p).measure, wallContactValue (w.upper i) i (p t).1 = 0 :=
      hU.mono fun p hp => ⟨hp.1,hp.2.2.mono fun t ht => (wallContactValue_zero_iff _ _ _).2 ht⟩
    exact (ae_canonicalContact_of_shiftCentered ν s readU (fun _ _ => rfl) (wallContactValue (w.upper i) i)
      hSupp).mono fun p hp => ⟨hp.1,hp.2.1,hp.2.2.mono fun t ht => (wallContactValue_zero_iff _ _ _).1 ht⟩

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
