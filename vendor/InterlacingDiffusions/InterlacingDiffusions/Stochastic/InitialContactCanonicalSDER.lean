module

public import InterlacingDiffusions.Stochastic.InitialContactCanonicalDrivers
public import InterlacingDiffusions.Stochastic.InitialContactItoAttachment
public import InterlacingDiffusions.Stochastic.CenteredRestartRegulator
public import InterlacingDiffusions.Stochastic.CanonicalSDERMixture

/-! The actual reflected equation and both individual contact supports
extend to time zero when the full continuous record already exists. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option maxRecDepth 2400

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal MatrixBougerol.CanonicalItoTimeShift
open InterlacingDiffusions.Reflection InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw
open ContinuousPathHorizon

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [LT κ]

local notation "Pair" => (ι → ℝ) × (κ → ℝ)
local notation "Inc" => (ι → ℝ) × (ι → ℝ) × (ι → ℝ)
local notation "V" => ReflectedPathValues ι κ
local notation "Path" => C(ℝ≥0,V)

omit [LT κ] in
private theorem full_contact_of_centered_restarts
    (ν : Measure Path) (a : ℕ → ℝ≥0) (hLim : Tendsto a atTop (𝓝 0))
    (read : C(Inc,ℝ)) (hSub : ∀ x y : Inc, read (x-y) = read x-read y)
    (G : C(Pair,ℝ))
    (hInit : ∀ᵐ (p : Path) ∂ν, read (p 0).2 = 0)
    (hRest : ∀ n, ∀ᵐ (p : Path) ∂ν.map (shiftCentered (a n)),
      Monotone (fun t => read (p t).2) ∧
      ∀ᵐ t ∂(canonicalPathRegulator (read.comp (⟨Prod.snd,continuous_snd⟩ : C(V,Inc))) p).measure,
        G (p t).1 = 0) :
    ∀ᵐ (p : Path) ∂ν, Monotone (fun t => read (p t).2) ∧ read (p 0).2 = 0 ∧
      ∀ᵐ t ∂(canonicalPathRegulator (read.comp (⟨Prod.snd,continuous_snd⟩ : C(V,Inc))) p).measure,
        G (p t).1 = 0 := by
  let read' := read.comp (⟨Prod.snd,continuous_snd⟩ : C(V,Inc))
  have hP (n : ℕ) := ae_of_ae_map (measurable_shiftCentered (a n)).aemeasurable (hRest n)
  filter_upwards [ae_all_iff.mpr hP,hInit] with p hp h0
  let K (t : ℝ≥0) := read (p t).2
  have hK : Continuous K := read.continuous.comp p.continuous.snd
  have hRead (n : ℕ) (t : ℝ≥0) : read (shiftCentered (a n) p t).2 = K (a n+t)-K (a n) := by
    simp only [shiftCentered,recenter_apply,shift_apply,add_zero,K,hSub]
  have hPos (s t : ℝ≥0) (hs : 0 < s) (hst : s ≤ t) : K s ≤ K t := by
    obtain ⟨n,hn⟩ := (hLim.eventually (Iio_mem_nhds hs)).exists
    have hh := (hp n).1 (show s-a n ≤ t-a n from tsub_le_tsub_right hst _)
    change read (shiftCentered (a n) p (s-a n)).2 ≤
      read (shiftCentered (a n) p (t-a n)).2 at hh
    rw [hRead,hRead,add_tsub_cancel_of_le hn.le,add_tsub_cancel_of_le (hn.le.trans hst)] at hh
    linarith
  have hMono : Monotone K := by
    intro s t hst
    by_cases hs : 0 < s
    · exact hPos s t hs hst
    · have hs₀ : s = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hs)
      subst s
      by_cases ht : 0 < t
      · have hn : ∀ᶠ u in 𝓝[>] (0 : ℝ≥0), u < t :=
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ≥0) ≤ 𝓝 0) (Iio_mem_nhds ht)
        have hp : ∀ᶠ u : ℝ≥0 in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
        have hLimK : Tendsto K (𝓝[>] (0 : ℝ≥0)) (𝓝 (K 0)) :=
          (hK.continuousAt (x := 0)).continuousWithinAt
        have hOrder : ∀ᶠ u : ℝ≥0 in 𝓝[>] 0, K u ≤ K t :=
          (hp.and hn).mono fun u hu => hPos u t hu.1 hu.2.le
        exact le_of_tendsto hLimK hOrder
      · have htz : t = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht)
        rw [htz]
  refine ⟨hMono,h0,?_⟩
  let A : Set ℝ≥0 := {t | G (p t).1 ≠ 0}
  have hA : MeasurableSet A := (measurableSet_eq_fun
    (G.continuous.comp p.continuous.fst).measurable measurable_const).compl
  have hg (t : ℝ≥0) : canonicalPathRegulator read' p t = K t :=
    congrFun (canonicalPathRegulator_eq (p := read') hMono) t
  have hCont : Continuous (canonicalPathRegulator read' p) := hK.congr fun t => (hg t).symm
  apply ae_iff.mpr
  change (canonicalPathRegulator read' p).measure A = 0
  apply stieltjes_contact_null_of_delayed_restarts _ hCont a hLim hA
  intro n
  obtain ⟨hCont',hShift⟩ := canonicalPathRegulator_shiftCentered read hSub p (a n) hMono
  have hAfter := (hp n).2
  change ∀ᵐ t ∂(canonicalPathRegulator read' (shiftCentered (a n) p)).measure,
    G (p (a n+t)).1 = 0 at hAfter
  rw [hShift] at hAfter
  exact ae_iff.mp hAfter

/-- The moving interlacing gap, with a constant nonzero gap on an absent face. -/
def interlacingContactGap (j : Option κ) (i : ι) : C(Pair,ℝ) :=
  match j with
  | some k => ⟨fun p => p.1 i-p.2 k,((continuous_apply i).comp continuous_fst).sub
      ((continuous_apply k).comp continuous_snd)⟩
  | none => ContinuousMap.const _ 1

omit [Fintype ι] [Fintype κ] [LT κ] in
private theorem interlacingContactGap_zero_iff (j : Option κ) (i : ι) (p : Pair) :
    interlacingContactGap j i p = 0 ↔ ∃ k, j = some k ∧ p.1 i = p.2 k := by
  cases j with
  | none => simp [interlacingContactGap]
  | some k => simp [interlacingContactGap,sub_eq_zero]

omit [LT κ] in
/-- A continuous record with finite, zero-initialized individual pushes
satisfies the original reflected SDER through time zero if its literal
centered restarts do. Brownian past independence follows from those
restart laws. The Brownian marginal is the attached original driver. -/
theorem hasCanonicalContactSDER_of_centered_restarts
    {a b : ℝ → ℝ} {I : Set ℝ} (hIm : MeasurableSet I)
    (haCont : ContinuousOn a I) (hbCont : ContinuousOn b I)
    (lower upper : ι → C(Pair,ℝ)) (ν : Measure Path) [IsProbabilityMeasure ν]
    (x₀ : Pair) (hx₀ : ∀ i, x₀.1 i ∈ I)
    (hInit : ∀ᵐ (p : Path) ∂ν, p 0 = (x₀,0))
    (δ : ℕ → ℝ≥0) (hAnti : Antitone δ) (hLim : Tendsto δ atTop (𝓝 0))
    (hB : ∀ i, IsBrownianReal (fun (t : ℝ≥0) (p : Path) => canonicalReflectedDriver i (p t)) ν)
    (hRest : ∀ n,
      let Q := ν.map (shiftCentered (δ n))
      letI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
        (measurable_shiftCentered (E := Pair) (G := Inc) (δ n)).aemeasurable).2 inferInstance
      HasCanonicalContactSDER Q a b I
        (fun i => (lower i).comp canonicalReflectedPair)
        (fun i => (upper i).comp canonicalReflectedPair)) :
    HasCanonicalContactSDER ν a b I
      (fun i => (lower i).comp canonicalReflectedPair)
      (fun i => (upper i).comp canonicalReflectedPair) := by
  intro i
  let ℱ := canonicalFiltration (E := V)
  let CX : C(V,ℝ) := ⟨fun p => p.1.1 i,(continuous_apply i).comp (continuous_fst.comp continuous_fst)⟩
  let CB := canonicalReflectedDriver (κ := κ) i
  let readL : C(Inc,ℝ) := ⟨fun p => p.1 i,(continuous_apply i).comp continuous_fst⟩
  let readU : C(Inc,ℝ) := ⟨fun p => p.2.1 i,(continuous_apply i).comp (continuous_fst.comp continuous_snd)⟩
  let L := readL.comp (⟨Prod.snd,continuous_snd⟩ : C(V,Inc))
  let U := readU.comp (⟨Prod.snd,continuous_snd⟩ : C(V,Inc))
  let X (t : ℝ≥0) (p : Path) := CX (p t)
  let B (t : ℝ≥0) (p : Path) := CB (p t)
  let σ (r : ℝ) := Real.sqrt (2*a r)
  let K (t : ℝ≥0) (p : Path) := interiorCoefficient I σ (X t p)
  have hBa : StronglyAdapted ℱ B := canonicalFiltration_adapted CB
  have hTm (n : ℕ) : Measurable (shiftCentered (E := Pair) (G := Inc) (δ n)) := measurable_shiftCentered _
  have hInd := canonicalReflectedDriver_indep_of_centered_restarts ν x₀ hInit δ hAnti hLim i
    (by
      intro n
      obtain ⟨_,hI,_,_,_,_,_,_⟩ := hRest n i
      exact hI)
  have hInP (n : ℕ) : ∀ᵐ (p : Path) ∂ν, ∀ t : ℝ≥0, X (δ n+t) p ∈ I := by
    obtain ⟨_,_,_,_,hIn,_,_,_⟩ := hRest n i
    exact (ae_of_ae_map (hTm n).aemeasurable hIn).mono fun p hp t => (hp t).1
  have hIn : ∀ᵐ (p : Path) ∂ν, ∀ t : ℝ≥0, X t p ∈ I := by
    filter_upwards [hInit,ae_all_iff.mpr hInP] with p hp hP t
    by_cases ht : 0 < t
    · obtain ⟨n,hn⟩ := (hLim.eventually (Iio_mem_nhds ht)).exists
      simpa only [add_tsub_cancel_of_le hn.le] using hP n (t-δ n)
    · have hz : t = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht)
      change (p t).1.1 i ∈ I
      rw [hz,hp]
      exact hx₀ i
  have hIn' : ∀ᵐ (p : Path) ∂ν, ∀ t : ℝ≥0, X t p ∈ I ∧ K t p = σ (X t p) :=
    hIn.mono fun _ hp t => ⟨hp t,interiorCoefficient_eq_of_mem σ (hp t)⟩
  have hσ : ContinuousOn σ I := Real.continuous_sqrt.comp_continuousOn
    (continuousOn_const.mul haCont)
  have hKa : StronglyAdapted ℱ K := by
    intro t
    have hXa : StronglyMeasurable[ℱ t] (X t) := canonicalFiltration_adapted CX t
    exact ((measurable_interiorCoefficient hIm hσ).comp hXa.measurable).stronglyMeasurable
  have hKc : ∀ᵐ (p : Path) ∂ν, Continuous (fun t => K t p) := by
    filter_upwards [hIn'] with p hp
    exact (hσ.comp_continuous (CX.continuous.comp p.continuous) (fun t => (hp t).1)).congr
      fun t => (hp t).2.symm
  refine ⟨hB i,hInd,hKa,hKc,hIn',?_,?_,?_⟩
  · let A (t : ℝ≥0) (p : Path) := ∫ r in Ioc (0 : ℝ) (t : ℝ),
      interiorCoefficient I b (X r.toNNReal p)
    let F (t : ℝ≥0) (p : Path) := X t p-X 0 p-A t p-(L (p t)-U (p t))
    have hAm (t : ℝ≥0) : Measurable (A t) := by
      have hXm : Continuous (fun q : Path × ℝ => X q.2.toNNReal q.1) :=
        CX.continuous.comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
      have h := (measurable_interiorCoefficient hIm hbCont).comp hXm.measurable
      exact h.stronglyMeasurable.integral_prod_right'.measurable
    have hFm (t : ℝ≥0) : Measurable (F t) := by
      have hXm (r : ℝ≥0) : Measurable (X r) := CX.continuous.measurable.comp (ContinuousMap.measurable_eval r)
      have hLm := L.continuous.measurable.comp (ContinuousMap.measurable_eval t)
      have hUm := U.continuous.measurable.comp (ContinuousMap.measurable_eval t)
      exact (((hXm t).sub (hXm 0)).sub (hAm t)).sub (hLm.sub hUm)
    have hb (Q : Measure Path) (hQ : ∀ᵐ (p : Path) ∂Q, ∀ t : ℝ≥0, X t p ∈ I) :
        ∀ᵐ (p : Path) ∂Q, Continuous (fun t => b (X t p)) ∧
          ∀ t : ℝ≥0, A t p = ∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal p) := by
      filter_upwards [hQ] with p hp
      exact ⟨hbCont.comp_continuous (CX.continuous.comp p.continuous) hp,
        fun t => integral_congr_ae (Eventually.of_forall fun r => interiorCoefficient_eq_of_mem b (hp _))⟩
    have hRestart (n : ℕ) : ∀ᵐ (p : Path) ∂ν, ∀ t : ℝ≥0,
        X (δ n+t) p - X (δ n) p =
        (A (δ n+t) p - A (δ n) p) + (L (p (δ n+t)) - L (p (δ n))) -
          (U (p (δ n+t)) - U (p (δ n))) +
        continuousLocalIto (shiftedBrownian_isBrownian (hB i) (δ n)) (shiftedFiltration ℱ (δ n))
          (shiftedBrownian_adapted ℱ B hBa (δ n)) (shiftedBrownian_increment_indep ℱ B hInd (δ n))
          (shiftedIntegrand K (δ n)) (shiftedIntegrand_adapted ℱ K hKa (δ n))
          (shiftedIntegrand_continuous K hKc (δ n)) t p := by
      let s := δ n
      let T : Path → Path := shiftCentered s
      let Q := ν.map T
      have hT : Measurable T := hTm n
      let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
      obtain ⟨hBQ,hIndQ,hKaQ,hKcQ,hInQ,hEqQ,_,_⟩ := hRest n i
      let J := continuousLocalIto (shiftedBrownian_isBrownian (hB i) s) (shiftedFiltration ℱ s)
          (shiftedBrownian_adapted ℱ B hBa s) (shiftedBrownian_increment_indep ℱ B hInd s)
          (shiftedIntegrand K s) (shiftedIntegrand_adapted ℱ K hKa s)
          (shiftedIntegrand_continuous K hKc s)
      have hFQ : ∀ᵐ (p : Path) ∂Q, ∀ t : ℝ≥0, F t p =
          continuousLocalIto hBQ ℱ hBa hIndQ K hKaQ hKcQ t p := by
        filter_upwards [hEqQ,hb Q (hInQ.mono fun _ hp t => (hp t).1)] with p hp hbp t
        simpa only [F,hbp.2,L,U,readL,readU,CX,X,K,σ,ℱ,canonicalReflectedLowerPush,
          canonicalReflectedUpperPush,ContinuousMap.comp_apply,ContinuousMap.coe_mk] using hp t
      have hId : IdentDistrib (id : Path → Path) T Q ν :=
        ⟨measurable_id.aemeasurable,hT.aemeasurable,Measure.map_id⟩
      have hOne (t : ℝ≥0) : (fun p => F t (T p)) =ᵐ[ν] J t := by
        have hTrans := continuousLocalIto_eq_of_window_identDistrib hBQ
          (shiftedBrownian_isBrownian (hB i) s) ℱ (shiftedFiltration ℱ s) hBa
          (shiftedBrownian_adapted ℱ B hBa s) hIndQ
          (shiftedBrownian_increment_indep ℱ B hInd s) hKaQ
          (shiftedIntegrand_adapted ℱ K hKa s) hKcQ (shiftedIntegrand_continuous K hKc s)
          id T hId B K (fun r => ((hBa r).mono (ℱ.le r)).measurable)
          (fun r => ((hKaQ r).mono (ℱ.le r)).measurable) t (F t) (hFm t)
          (Eventually.of_forall fun _ _ _ => ⟨rfl,rfl⟩)
          (Eventually.of_forall fun p r _ => ⟨canonicalReflectedDriver_shiftCentered_apply i s r p,rfl⟩)
          (hFQ.mono fun _ hp => hp t)
        exact hTrans
      have hFc : ∀ᵐ (p : Path) ∂ν, Continuous (fun t => F t (T p)) := by
        have he := hb Q (hInQ.mono fun _ hp t => (hp t).1)
        filter_upwards [ae_of_ae_map hT.aemeasurable he] with p hp
        have hAc := continuous_time_integral_of_path (fun t f => b (X t f)) (T p) hp.1
        exact (((CX.continuous.comp (T p).continuous).sub continuous_const).sub
          (hAc.congr fun t => (hp.2 t).symm)).sub
          ((L.continuous.comp (T p).continuous).sub (U.continuous.comp (T p).continuous))
      have hJc := (continuousLocalIto_spec (shiftedBrownian_isBrownian (hB i) s) (shiftedFiltration ℱ s)
        (shiftedBrownian_adapted ℱ B hBa s) (shiftedBrownian_increment_indep ℱ B hInd s)
        (shiftedIntegrand K s) (shiftedIntegrand_adapted ℱ K hKa s)
        (shiftedIntegrand_continuous K hKc s)).2.1
      have hFull := continuous_process_indistinguishable (fun t p => F t (T p)) J hFc hJc hOne
      filter_upwards [hFull,hIn,hb ν hIn] with p hp hI hbp t
      have hAshift : A t (T p) = ∫ r in Ioc (0 : ℝ) (t : ℝ), b (X (s+r.toNNReal) p) :=
        integral_congr_ae (Eventually.of_forall fun r => interiorCoefficient_eq_of_mem b (hI _))
      have hDrift := ScalarStartLaw.scalarDriftIntegral_timeShift (fun r => b (X r p)) hbp.1 s t
      have he := hp t
      change F t (T p) = J t p at he
      have hLs : L (T p t) = L (p (s+t))-L (p s) := by
        simp only [T,shiftCentered,recenter_apply,shift_apply,add_zero,L,readL,ContinuousMap.comp_apply,
          ContinuousMap.coe_mk,Prod.fst_sub,Pi.sub_apply]
      have hUs : U (T p t) = U (p (s+t))-U (p s) := by
        simp only [T,shiftCentered,recenter_apply,shift_apply,add_zero,U,readU,ContinuousMap.comp_apply,
          ContinuousMap.coe_mk,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply]
      have hz : X 0 (T p) = X s p := by simp only [X,T,shiftCentered,recenter_apply,shift_apply,add_zero]; rfl
      have ht : X t (T p) = X (s+t) p := rfl
      dsimp only [F] at he
      rw [hAshift,hLs,hUs,hz,ht] at he
      change X (s+t) p-X s p = _ + J t p
      rw [hbp.2,hbp.2]
      linarith
    have hCont : ∀ᵐ (p : Path) ∂ν, Continuous (fun t => X t p) ∧ Continuous (fun t => A t p) ∧
        Continuous (fun t => L (p t)) ∧ Continuous (fun t => U (p t)) := by
      filter_upwards [hb ν hIn] with p hp
      have hAc := continuous_time_integral_of_path (fun t f => b (X t f)) p hp.1
      exact ⟨CX.continuous.comp p.continuous,hAc.congr fun t => (hp.2 t).symm,
        L.continuous.comp p.continuous,U.continuous.comp p.continuous⟩
    have hEq := continuousLocalIto_equation_of_delayed_restarts (hB := hB i) (hBa := hBa) (hind := hInd) K hKa hKc X A
      (fun t p => L (p t)) (fun t p => U (p t)) hCont δ hLim hRestart
    filter_upwards [hEq,hb ν hIn,hInit] with p hp hbp hp₀ t
    have hzero : A 0 p = 0 := by simp [A]
    have hLzero : L (p 0) = 0 := by rw [hp₀]; rfl
    have hUzero : U (p 0) = 0 := by rw [hp₀]; rfl
    have he := hp t
    rw [hzero,hLzero,hUzero,hbp.2] at he
    change X t p-X 0 p-(∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal p)) -
      (L (p t)-U (p t)) = continuousLocalIto (hB i) ℱ hBa hInd K hKa hKc t p
    linarith only [he]
  · have hz : ∀ᵐ (p : Path) ∂ν, readL (p 0).2 = 0 := hInit.mono fun p hp => by rw [hp]; rfl
    have hSupp (n : ℕ) : ∀ᵐ (p : Path) ∂ν.map (shiftCentered (δ n)),
        Monotone (fun t => readL (p t).2) ∧
        ∀ᵐ t ∂(canonicalPathRegulator L p).measure, lower i (p t).1 = 0 := by
      obtain ⟨_,_,_,_,_,_,hL,_⟩ := hRest n i
      exact hL.mono fun _ hp => ⟨hp.1,hp.2.2⟩
    exact full_contact_of_centered_restarts ν δ hLim readL (fun _ _ => rfl) (lower i) hz hSupp
  · have hz : ∀ᵐ (p : Path) ∂ν, readU (p 0).2 = 0 := hInit.mono fun p hp => by rw [hp]; rfl
    have hSupp (n : ℕ) : ∀ᵐ (p : Path) ∂ν.map (shiftCentered (δ n)),
        Monotone (fun t => readU (p t).2) ∧
        ∀ᵐ t ∂(canonicalPathRegulator U p).measure, upper i (p t).1 = 0 := by
      obtain ⟨_,_,_,_,_,_,_,hU⟩ := hRest n i
      exact hU.mono fun _ hp => ⟨hp.1,hp.2.2⟩
    exact full_contact_of_centered_restarts ν δ hLim readU (fun _ _ => rfl) (upper i) hz hSupp

/-- Moving interlacing gap zeros are exactly the supports in the canonical
equation for the interior carrier. -/
theorem hasCanonicalContactSDER_interlacing_iff
    {a b : ℝ → ℝ} {I : Set ℝ} (w : InterlacingWallIndices ι κ)
    (ν : Measure Path) [IsProbabilityMeasure ν] :
    HasCanonicalContactSDER ν a b I
      (fun i => (interlacingContactGap (w.lower i) i).comp canonicalReflectedPair)
      (fun i => (interlacingContactGap (w.upper i) i).comp canonicalReflectedPair) ↔
    HasCanonicalReflectedSDER ν a b I w := by
  constructor
  · intro H i
    obtain ⟨hB,hInd,hKa,hKc,hIn,hEq,hL,hU⟩ := H i
    exact ⟨hB,hInd,hKa,hKc,hIn,hEq,
      hL.mono (fun p hp => ⟨hp.1,hp.2.1,hp.2.2.mono fun t ht =>
        (interlacingContactGap_zero_iff (w.lower i) i (p t).1).mp ht⟩),
      hU.mono (fun p hp => ⟨hp.1,hp.2.1,hp.2.2.mono fun t ht =>
        (interlacingContactGap_zero_iff (w.upper i) i (p t).1).mp ht⟩)⟩
  · intro H i
    obtain ⟨hB,hInd,hKa,hKc,hIn,hEq,hL,hU⟩ := H i
    exact ⟨hB,hInd,hKa,hKc,hIn,hEq,
      hL.mono (fun p hp => ⟨hp.1,hp.2.1,hp.2.2.mono fun t ht =>
        (interlacingContactGap_zero_iff (w.lower i) i (p t).1).mpr ht⟩),
      hU.mono (fun p hp => ⟨hp.1,hp.2.1,hp.2.2.mono fun t ht =>
        (interlacingContactGap_zero_iff (w.upper i) i (p t).1).mpr ht⟩)⟩

/-- Centered restarts determine the original moving-wall equation at time zero. -/
theorem hasCanonicalReflectedSDER_of_centered_restarts
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (w : InterlacingWallIndices ι κ) (ν : Measure Path) [IsProbabilityMeasure ν]
    (x₀ : Pair) (hx₀ : ∀ i, x₀.1 i ∈ I)
    (hInit : ∀ᵐ (p : Path) ∂ν, p 0 = (x₀,0))
    (δ : ℕ → ℝ≥0) (hAnti : Antitone δ) (hLim : Tendsto δ atTop (𝓝 0))
    (hB : ∀ i, IsBrownianReal (fun (t : ℝ≥0) (p : Path) => canonicalReflectedDriver i (p t)) ν)
    (hRest : ∀ n,
      let Q := ν.map (shiftCentered (δ n))
      letI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
        (measurable_shiftCentered (E := Pair) (G := Inc) (δ n)).aemeasurable).2 inferInstance
      HasCanonicalReflectedSDER Q a b I w) :
    HasCanonicalReflectedSDER ν a b I w := by
  apply (hasCanonicalContactSDER_interlacing_iff w ν).mp
  apply hasCanonicalContactSDER_of_centered_restarts R.isOpen.measurableSet
    R.diffusion.continuousOn R.drift
    (fun i => interlacingContactGap (w.lower i) i)
    (fun i => interlacingContactGap (w.upper i) i)
    ν x₀ hx₀ hInit δ hAnti hLim hB
  intro n
  let T := shiftCentered (E := Pair) (G := Inc) (δ n)
  let : IsProbabilityMeasure (ν.map T) := (Measure.isProbabilityMeasure_map_iff
    (measurable_shiftCentered (E := Pair) (G := Inc) (δ n)).aemeasurable).2 inferInstance
  exact (hasCanonicalContactSDER_interlacing_iff w (ν.map T)).mpr (hRest n)

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
