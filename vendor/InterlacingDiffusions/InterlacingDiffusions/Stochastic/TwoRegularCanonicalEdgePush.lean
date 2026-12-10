module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularCanonicalCouplingLaw
public import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartPayoff
public import InterlacingDiffusions.Stochastic.StoppedCanonicalLocalIto
public import InterlacingDiffusions.Reflection.Stopped
public import Mathlib.MeasureTheory.Integral.Prod

/-! Edge regulator bounds at the actual physical chart exit of the
two-regular canonical law. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option Elab.async false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

open ContinuousPathHorizon PositiveTimePathLaw

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [LT κ]

local notation "V" => ReflectedPathValues ι κ
local notation "Path" => C(ℝ≥0,V)
local notation "Pair" => (ι → ℝ) × (κ → ℝ)

private theorem stoppedPush_eq_zero_of_no_contact
    (K : StieltjesFunction ℝ≥0) (hK : K 0 = 0) (t : ℝ≥0)
    (h : ∀ᵐ _ ∂K.measure.restrict (Iic t), False) : K t = 0 := by
  have hh := ae_eq_bot.mp (eventually_false_iff_eq_bot.mp h)
  have h0 : ENNReal.ofReal (K t-K 0) = 0 := by
    rw [← Reflection.stieltjes_measure_Iic_nnreal,← Measure.restrict_apply_univ,hh]
    simp
  exact le_antisymm (hK ▸ sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp h0)) (hK ▸ K.mono zero_le)

/-- On an interior chart a fixed boundary contributes no push. Thus
one signed equation and the zero mean of its stopped integral control
each original edge push by the diameter and the drift bound. -/
theorem lintegral_twoRegularCanonicalChartEdgePush_le
    {a b : ℝ → ℝ} {l u : ℝ} (R : ScalarDiffusionRegularOn a b (Ioo l u))
    {w : InterlacingWallIndices ι κ} (ν : Measure Path) [IsProbabilityMeasure ν]
    (hSDER : HasCanonicalTwoRegularReflectedSDER ν a b l u w)
    (T : ℝ≥0) (L U : ℝ) (hSeg : Icc L U ⊆ Ioo l u)
    (hInitial : ∀ᵐ p : Path ∂ν, 0 ≤ jointIntervalChartSensor (ι := ι) (κ := κ) L U (p 0).1)
    (D : ℝ≥0) (hD : ∀ x ∈ Icc L U, ‖b x‖ ≤ (D : ℝ))
    (i : ι) (hEdge : w.lower i = none ∨ w.upper i = none) (lower : Bool) :
    (∫⁻ p : Path, coincidenceStoppedPushPayoff (ι := ι) (κ := κ)
      (jointIntervalChartSensor (ι := ι) (κ := κ) L U) T lower i
      (canonicalReflectedPositionPushPaths (ι := ι) (κ := κ) p) ∂ν) ≤ ENNReal.ofReal (U-L+(T : ℝ)*(D : ℝ)) := by
  let ℱ := canonicalFiltration (E := V)
  let sensor : C(Pair,ℝ) := jointIntervalChartSensor L U
  let read : Path → C(ℝ≥0,Pair) := canonicalReflectedPositions
  let ρ (p : Path) := continuousChartExit sensor T (read p)
  let q (t : ℝ≥0) (p : Path) := sensor (p t).1
  have hρm : Measurable ρ := (measurable_continuousChartExit sensor T).comp measurable_canonicalReflectedPositions
  have hρT (p : Path) : ρ p ≤ T := continuousChartExit_le sensor T (read p)
  have hqA : StronglyAdapted ℱ q :=
    canonicalFiltration_adapted (sensor.comp canonicalReflectedPair)
  have hqC : ∀ᵐ p ∂ν, Continuous (fun t => q t p) :=
    ae_of_all _ fun p => sensor.continuous.comp (continuous_fst.comp p.continuous)
  let CX : C(V,ℝ) := ⟨fun e => e.1.1 i,(continuous_apply i).comp (continuous_fst.comp continuous_fst)⟩
  let X (t : ℝ≥0) (p : Path) := CX (p t)
  let Lp : C(V,ℝ) := ⟨fun e => e.2.1 i,(continuous_apply i).comp canonicalReflectedLowerPush.continuous⟩
  let Up : C(V,ℝ) := ⟨fun e => e.2.2.1 i,(continuous_apply i).comp canonicalReflectedUpperPush.continuous⟩
  let K (t : ℝ≥0) (p : Path) := interiorCoefficient (Icc l u) (fun r => Real.sqrt (2*a r)) (X t p)
  let B (t : ℝ≥0) (p : Path) := canonicalReflectedDriver i (p t)
  obtain ⟨hB,hInd,hKa,hKc,hIn,hSDE,hL,hU⟩ := hSDER i
  have hBa : StronglyAdapted ℱ B := canonicalFiltration_adapted (canonicalReflectedDriver (κ := κ) i)
  let J (p : Path) := continuousLocalIto hB ℱ hBa hInd K hKa hKc (ρ p) p
  have hRange : ∀ᵐ p ∂ν, ∀ t ≤ ρ p, X t p ∈ Icc L U := by
    filter_upwards [hInitial] with p hp t ht
    exact ((jointIntervalChartSensor_nonneg_iff L U _).mp
      (continuousChartExit_nonneg_through sensor T (read p) hp ht)).1 i
  have hσ : ContinuousOn (fun r => Real.sqrt (2*a r)) (Icc L U) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul (R.diffusion.continuousOn.mono hSeg))
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ
  let N₀ : ℝ≥0 := ⟨max N 0,le_max_right _ _⟩
  have hb : ∀ᵐ p ∂ν, ∀ t ≤ ρ p, ‖K t p‖ ≤ (N₀ : ℝ) := by
    filter_upwards [hRange,hIn] with p hp hi t ht
    change ‖K t p‖ ≤ (N₀ : ℝ)
    rw [show K t p = Real.sqrt (2*a (X t p)) from (hi t).2]
    exact (hN _ (hp t ht)).trans (le_max_left _ _)
  have hClock (p : Path) : min T (boundedClosedExitTime q T p) = ρ p :=
    min_eq_right (hρT p)
  have hBnd : ∀ᵐ p ∂ν, ∀ t ≤ min T (boundedClosedExitTime q T p), ‖K t p‖ ≤ (N₀ : ℝ) :=
    hb.mono fun p hp t ht => hp t ((hClock p) ▸ ht)
  obtain ⟨hJI,hMeanJ⟩ := continuousLocalIto_closed_exit_prefix_mean hB ℱ hBa hInd K hKa hKc
    q hqA hqC T T le_rfl N₀ hBnd
  have hJex : (fun p => continuousLocalIto hB ℱ hBa hInd K hKa hKc
      (min T (boundedClosedExitTime q T p)) p) = J := by
    funext p
    rw [hClock]
  rw [hJex] at hJI hMeanJ
  let Δ (p : Path) := X (ρ p) p - X 0 p
  let A (p : Path) := ∫ r in Ioc (0 : ℝ) (ρ p : ℝ), b (X r.toNNReal p)
  have hΔm : Measurable Δ :=
    (CX.continuous.measurable.comp (continuous_eval.measurable.comp (measurable_id.prodMk hρm))).sub
      (CX.continuous.measurable.comp (ContinuousMap.measurable_eval 0))
  have hΔb : ∀ᵐ p ∂ν, ‖Δ p‖ ≤ U-L := by
    filter_upwards [hRange] with p hp
    have h₀ := hp 0 zero_le
    have hρ := hp (ρ p) le_rfl
    rw [Real.norm_eq_abs,abs_le]
    dsimp only [Δ]
    constructor <;> linarith only [h₀.1,h₀.2,hρ.1,hρ.2]
  have hAm : AEStronglyMeasurable A ν := by
    let b₀ := interiorCoefficient (Ioo l u) b
    have hb₀ : Measurable b₀ := measurable_interiorCoefficient R.isOpen.measurableSet R.drift
    let f (p : Path × ℝ) := b₀ (X p.2.toNNReal p.1)
    have hf : Measurable f := hb₀.comp (CX.continuous.measurable.comp
      (continuous_eval.measurable.comp (measurable_fst.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))))
    let S : Set (Path × ℝ) := {p | p.2 ∈ Ioc (0 : ℝ) (ρ p.1 : ℝ)}
    have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (NNReal.continuous_coe.measurable.comp (hρm.comp measurable_fst)))
    have hMeas : StronglyMeasurable (fun p : Path => ∫ r : ℝ, S.indicator f (p,r) ∂volume) :=
      (hf.indicator hS).stronglyMeasurable.integral_prod_right'
    apply hMeas.aestronglyMeasurable.congr
    filter_upwards [hRange] with p hp
    change (∫ r : ℝ, S.indicator f (p,r)) = A p
    have hInd : (fun r : ℝ => S.indicator f (p,r)) =
        (Ioc (0 : ℝ) (ρ p : ℝ)).indicator (fun r => b₀ (X r.toNNReal p)) := by
      funext r
      rfl
    rw [hInd,integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    change b₀ (X r.toNNReal p) = b (X r.toNNReal p)
    exact interiorCoefficient_eq_of_mem b (hSeg (hp _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)))
  have hAb : ∀ᵐ p ∂ν, ‖A p‖ ≤ (T : ℝ)*(D : ℝ) := by
    filter_upwards [hRange] with p hp
    have he := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := Ioc (0 : ℝ) (ρ p : ℝ)) (f := fun r => b (X r.toNNReal p))
      (C := (D : ℝ)) (by simp [Real.volume_Ioc])
      (fun r hr => hD _ (hp _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)))
    have ha : ‖A p‖ ≤ (D : ℝ)*(ρ p : ℝ) := by
      simpa only [A,measureReal_def,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal (ρ p).coe_nonneg] using he
    exact ha.trans ((mul_le_mul_of_nonneg_left (hρT p) D.coe_nonneg).trans_eq (mul_comm _ _))
  have hΔI : Integrable Δ ν := (integrable_const (U-L)).mono' hΔm.aestronglyMeasurable hΔb
  have hAI : Integrable A ν := (integrable_const ((T : ℝ)*(D : ℝ))).mono' hAm hAb
  have hEq : ∀ᵐ p ∂ν, Δ p-A p-(Lp (p (ρ p))-Up (p (ρ p))) = J p :=
    hSDE.mono fun p hp => hp (ρ p)
  have hGone : (∀ᵐ p ∂ν, Lp (p (ρ p)) = 0) ∨ (∀ᵐ p ∂ν, Up (p (ρ p)) = 0) := by
    rcases hEdge with hl | hu
    · left
      filter_upwards [hRange,hL] with p hp hm
      have hRead := canonicalPathRegulator_eq hm.1
      have hZero : canonicalPathRegulator Lp p 0 = 0 := by
        rw [show canonicalPathRegulator Lp p 0 = Lp (p 0) from congrFun hRead 0]
        exact hm.2.1
      rw [← show canonicalPathRegulator Lp p (ρ p) = Lp (p (ρ p)) from congrFun hRead (ρ p)]
      apply stoppedPush_eq_zero_of_no_contact _ hZero _
      filter_upwards [ae_restrict_of_ae hm.2.2,ae_restrict_mem measurableSet_Iic] with t hc ht
      rcases hc with ⟨j,hj,_⟩ | ⟨_,hw⟩
      · simp [hl] at hj
      · exact (hSeg (hp t ht)).1.ne' hw
    · right
      filter_upwards [hRange,hU] with p hp hm
      have hRead := canonicalPathRegulator_eq hm.1
      have hZero : canonicalPathRegulator Up p 0 = 0 := by
        rw [show canonicalPathRegulator Up p 0 = Up (p 0) from congrFun hRead 0]
        exact hm.2.1
      rw [← show canonicalPathRegulator Up p (ρ p) = Up (p (ρ p)) from congrFun hRead (ρ p)]
      apply stoppedPush_eq_zero_of_no_contact _ hZero _
      filter_upwards [ae_restrict_of_ae hm.2.2,ae_restrict_mem measurableSet_Iic] with t hc ht
      rcases hc with ⟨j,hj,_⟩ | ⟨_,hw⟩
      · simp [hu] at hj
      · exact (hSeg (hp t ht)).2.ne hw
  let Push (p : Path) := Lp (p (ρ p)) + Up (p (ρ p))
  obtain ⟨ε,hε,hSign⟩ : ∃ ε : ℝ, ‖ε‖ = 1 ∧ Push =ᵐ[ν] fun p => ε*(Δ p-A p)-ε*J p := by
    rcases hGone with hl | hu
    · refine ⟨-1,by simp,?_⟩
      filter_upwards [hl,hEq] with p hp he
      dsimp only [Push]
      rw [hp,zero_add]
      rw [hp,zero_sub] at he
      linarith only [he]
    · refine ⟨1,by simp,?_⟩
      filter_upwards [hu,hEq] with p hp he
      dsimp only [Push]
      rw [hp,add_zero]
      rw [hp,sub_zero] at he
      linarith only [he]
  have hGI : Integrable (fun p => ε*(Δ p-A p)) ν := (hΔI.sub hAI).const_mul ε
  have hNI : Integrable (fun p => ε*J p) ν := hJI.const_mul ε
  have hPushI : Integrable Push ν := (hGI.sub hNI).congr hSign.symm
  have hPushMean : (∫ p, Push p ∂ν) ≤ U-L+(T : ℝ)*(D : ℝ) := by
    rw [integral_congr_ae hSign,integral_sub hGI hNI,integral_const_mul ε J,hMeanJ,mul_zero,sub_zero]
    calc
      _ ≤ ∫ _ : Path, U-L+(T : ℝ)*(D : ℝ) ∂ν := by
        apply integral_mono_ae hGI (integrable_const _)
        filter_upwards [hΔb,hAb] with p hΔ hA
        calc
          _ ≤ ‖ε*(Δ p-A p)‖ := le_abs_self _
          _ = ‖Δ p-A p‖ := by rw [norm_mul,hε,one_mul]
          _ ≤ ‖Δ p‖+‖A p‖ := norm_sub_le _ _
          _ ≤ _ := add_le_add hΔ hA
      _ = _ := by simp
  have hNonneg : ∀ᵐ p ∂ν, 0 ≤ Lp (p (ρ p)) ∧ 0 ≤ Up (p (ρ p)) := by
    filter_upwards [hL,hU] with p hl hu
    have hL₀ : Lp (p 0) = 0 := hl.2.1
    have hU₀ : Up (p 0) = 0 := hu.2.1
    exact ⟨hL₀ ▸ hl.1 (show 0 ≤ ρ p from zero_le), hU₀ ▸ hu.1 (show 0 ≤ ρ p from zero_le)⟩
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal (Push p) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hNonneg] with p hp
      rw [coincidenceStoppedPushPayoff_canonicalReflectedPositionPushPaths]
      apply ENNReal.ofReal_le_ofReal
      cases lower
      · exact le_add_of_nonneg_left hp.1
      · exact le_add_of_nonneg_right hp.2
    _ = ENNReal.ofReal (∫ p, Push p ∂ν) :=
      (ofReal_integral_eq_lintegral_ofReal hPushI (hNonneg.mono fun _ hp => add_nonneg hp.1 hp.2)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hPushMean

end InterlacingDiffusions.Stochastic
