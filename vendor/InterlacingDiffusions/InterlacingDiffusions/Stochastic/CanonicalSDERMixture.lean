module

public import InterlacingDiffusions.Stochastic.CanonicalLawMixture
public import InterlacingDiffusions.Stochastic.CenteredCanonicalSDERRestart
public import MatrixBougerol.CanonicalItoLeftSum
public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalSDER

/-! A Borel family of actual canonical reflected equations remains a
canonical reflected equation after randomizing its initial row. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000
set_option maxHeartbeats 2300000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
open MatrixBougerol.InitiallyKnownItoReversal (randomLeftSum)
open MatrixBougerol.CanonicalItoLeftSum
open InterlacingDiffusions.Analysis InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic

open ContinuousPathHorizon

variable {D ι κ : Type*} [MeasurableSpace D] [Fintype ι] [Fintype κ] [LT κ]

local notation "V" => ReflectedPathValues ι κ
local notation "Path" => C(ℝ≥0,V)

omit [LT κ] in
/-- The measurable finite-window contact conditions allow exact mixing
of the nonnegative individual Stieltjes supports. -/
private theorem ae_canonicalContact_of_mixture
    (ξ : Measure D) (P : Kernel D Path)
    (push gap : C(V,ℝ))
    (h : ∀ x, ∀ᵐ f ∂P x, Monotone (fun t => push (f t)) ∧ push (f 0) = 0 ∧
      ∀ᵐ t ∂(canonicalPathRegulator push f).measure, gap (f t) = 0) :
    ∀ᵐ f ∂P ∘ₘ ξ, Monotone (fun t => push (f t)) ∧ push (f 0) = 0 ∧
      ∀ᵐ t ∂(canonicalPathRegulator push f).measure, gap (f t) = 0 := by
  let Q := P ∘ₘ ξ
  let Z (t : ℝ≥0) (p : Path) := p t
  let W (n : ℕ) := ContinuousPathHorizon.restrict (E := V) n
  have hLaw (n : ℕ) : IdentDistrib (W n) (ContinuousPathHorizon.restrict n) Q Q :=
    ⟨(measurable_restrict n).aemeasurable,(measurable_restrict n).aemeasurable,rfl⟩
  apply ae_regulator_support_of_windows (fun _ => Q) Z W
    (fun _ => Eventually.of_forall fun _ _ => rfl) hLaw push gap
  intro n
  let U := {p : Path | push (p 0) = 0 ∧
    Monotone (fun t : Iic (n : ℝ≥0) => push (p t.val)) ∧ RegulatorWindowContact push gap (W n p)}
  have he : MeasurableSet U := (measurableSet_eq_fun
    (push.continuous.measurable.comp (ContinuousMap.measurable_eval 0)) measurable_const).inter
    (((isClosed_setOf_monotone_window_regulator n push).measurableSet.preimage (measurable_restrict n)).inter
      ((isClosed_setOf_regulatorWindowContact n push gap).measurableSet.preimage (measurable_restrict n)))
  have hRow (x : D) : ∀ᵐ p ∂P x, p ∈ U := by
    filter_upwards [h x] with p h
    let k := canonicalPathRegulator push p
    have hK (t : ℝ≥0) : k t = push (p t) := congrFun (canonicalPathRegulator_eq h.1) t
    refine ⟨h.2.1,fun s t hst => h.1 hst,?_⟩
    intro s t hst hnc
    have hNull : k.measure (Ioc s.val t.val) = 0 := by
      apply measure_mono_null (t := {v | gap (p v) ≠ 0}) _ (ae_iff.mp h.2.2)
      intro v hv
      let v' : Iic (n : ℝ≥0) := ⟨v,hv.2.trans t.property⟩
      exact hnc (show v' ∈ Icc s t from ⟨hv.1.le,hv.2⟩)
    change push (p s.val) = push (p t.val)
    rw [← hK,← hK]
    exact stieltjes_eq_of_measure_Ioc_zero k hst hNull
  have hMixture : ∀ᵐ p ∂Q, p ∈ U := Measure.ae_comp_of_ae_ae he (Eventually.of_forall hRow)
  filter_upwards [hMixture] with p hp
  refine ⟨hp.1,?_,?_⟩
  · intro s hs t ht hst
    exact hp.2.1 (show (⟨s,hs⟩ : Iic (n : ℝ≥0)) ≤ ⟨t,ht⟩ from hst)
  · intro s t hst ht hnc
    let s' : Iic (n : ℝ≥0) := ⟨s,hst.trans ht⟩
    let t' : Iic (n : ℝ≥0) := ⟨t,ht⟩
    exact hp.2.2 s' t' hst (fun v hv => hnc _ hv)

omit [MeasurableSpace D] [LT κ] in
/-- Canonical reflected equations on a physical carrier with continuous contact gaps. -/
def HasCanonicalContactSDER
    (ν : Measure C(ℝ≥0,ReflectedPathValues ι κ)) [IsProbabilityMeasure ν]
    (a b : ℝ → ℝ) (I : Set ℝ) (lower upper : ι → C(ReflectedPathValues ι κ,ℝ)) : Prop :=
  ∀ i,
    let X (t : ℝ≥0) (f : C(ℝ≥0,ReflectedPathValues ι κ)) := (f t).1.1 i
    let K (t : ℝ≥0) (f : C(ℝ≥0,ReflectedPathValues ι κ)) :=
      interiorCoefficient I (fun r => Real.sqrt (2*a r)) (X t f)
    let D (t : ℝ≥0) (f : C(ℝ≥0,ReflectedPathValues ι κ)) := canonicalReflectedDriver i (f t)
    let L : C(ReflectedPathValues ι κ,ℝ) := ⟨fun e => e.2.1 i,
      (continuous_apply i).comp canonicalReflectedLowerPush.continuous⟩
    let U : C(ReflectedPathValues ι κ,ℝ) := ⟨fun e => e.2.2.1 i,
      (continuous_apply i).comp canonicalReflectedUpperPush.continuous⟩
    ∃ (hD : IsBrownianReal D ν)
      (hindD : ∀ s t, s ≤ t → Indep
        (MeasurableSpace.comap (fun f => D t f-D s f) inferInstance) (canonicalFiltration s) ν)
      (hKa : StronglyAdapted canonicalFiltration K)
      (hKc : ∀ᵐ f ∂ν, Continuous (fun t => K t f)),
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, X t f ∈ I ∧ K t f = Real.sqrt (2*a (X t f))) ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, X t f-X 0 f-(∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal f)) -
        (L (f t)-U (f t)) =
          continuousLocalIto hD canonicalFiltration
            (canonicalFiltration_adapted (canonicalReflectedDriver (κ := κ) i))
            hindD K hKa hKc t f) ∧
      (∀ᵐ f ∂ν, Monotone (fun t => L (f t)) ∧ L (f 0) = 0 ∧
        ∀ᵐ t ∂(canonicalPathRegulator L f).measure, lower i (f t) = 0) ∧
      (∀ᵐ f ∂ν, Monotone (fun t => U (f t)) ∧ U (f 0) = 0 ∧
        ∀ᵐ t ∂(canonicalPathRegulator U f).measure, upper i (f t) = 0)

omit [LT κ] in
/-- Probability mixing preserves the canonical equations and each actual push. -/
theorem hasCanonicalContactSDER_mixture
    {a b : ℝ → ℝ} {I : Set ℝ} (hI : IsLocallyClosed I)
    (ha : ContinuousOn a I) (hb : ContinuousOn b I)
    (lower upper : ι → C(ReflectedPathValues ι κ,ℝ))
    (ξ : Measure D) [IsProbabilityMeasure ξ] (P : Kernel D Path) [IsMarkovKernel P]
    (hSDER : ∀ x, HasCanonicalContactSDER (P x) a b I lower upper) :
    HasCanonicalContactSDER (P ∘ₘ ξ) a b I lower upper := by
  have hIm : MeasurableSet I := by
    obtain ⟨O,C,hO,hC,hEq⟩ := hI
    rw [hEq]
    exact hO.measurableSet.inter hC.measurableSet
  intro i
  let Q := P ∘ₘ ξ
  let ℱ := canonicalFiltration (E := V)
  let CB := canonicalReflectedDriver (κ := κ) i
  let CX : C(V,ℝ) := ⟨fun p => p.1.1 i,(continuous_apply i).comp (continuous_fst.comp continuous_fst)⟩
  let L : C(V,ℝ) := ⟨fun p => p.2.1 i,(continuous_apply i).comp canonicalReflectedLowerPush.continuous⟩
  let U : C(V,ℝ) := ⟨fun p => p.2.2.1 i,(continuous_apply i).comp canonicalReflectedUpperPush.continuous⟩
  let B (t : ℝ≥0) (p : Path) := CB (p t)
  let X (t : ℝ≥0) (p : Path) := CX (p t)
  let σ (r : ℝ) := Real.sqrt (2*a r)
  let K (t : ℝ≥0) (p : Path) := interiorCoefficient I σ (X t p)
  have hBrow (x : D) : IsBrownianReal B (P x) := by
    obtain ⟨hB,_,_,_,_,_,_,_⟩ := hSDER x i
    exact hB
  have hB : IsBrownianReal B Q := by
    refine ⟨⟨fun S => ?_⟩,Eventually.of_forall fun p => CB.continuous.comp p.continuous⟩
    let f (p : Path) := S.restrict (fun t => B t p)
    have hf : Measurable f := Measurable.of_eval fun t =>
      CB.continuous.measurable.comp (ContinuousMap.measurable_eval t.val)
    exact ⟨hf.aemeasurable,map_mixture_eq_of_fixed_row_law ξ P f hf _
      (fun x => ((hBrow x).hasLaw S).map_eq)⟩
  have hInd (s t : ℝ≥0) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun p : Path => B t p-B s p) inferInstance) (ℱ s) Q := by
    let f (p : Path) := B t p-B s p
    let g (p : Path) (r : Iic s) := p r.val
    have hf : Measurable f := (CB.continuous.measurable.comp (ContinuousMap.measurable_eval t)).sub
      (CB.continuous.measurable.comp (ContinuousMap.measurable_eval s))
    have hg : Measurable g := Measurable.of_eval fun r => ContinuousMap.measurable_eval r.val
    change Indep (MeasurableSpace.comap f inferInstance) (canonicalFiltration (E := V) s) Q
    rw [canonicalFiltration_eq_comap]
    have hRow (x : D) : IndepFun f g (P x) := by
      obtain ⟨_,hInd,_,_,_,_,_,_⟩ := hSDER x i
      have h := hInd s t hst
      rw [canonicalFiltration_eq_comap] at h
      exact h
    let ρ := gaussianReal 0 (nndist (t : ℝ) (s : ℝ))
    apply indepFun_mixture_of_fixed_row_law ξ P f g hf hg ρ _ hRow
    intro x
    exact ((hBrow x).toIsPreBrownianReal.hasLaw_sub t s).map_eq
  have hBa : StronglyAdapted ℱ B := canonicalFiltration_adapted CB
  have hKa : StronglyAdapted ℱ K := by
    intro t
    have hXa : StronglyMeasurable[ℱ t] (X t) := canonicalFiltration_adapted CX t
    have hσ : ContinuousOn σ I := Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.mul ha)
    exact ((measurable_interiorCoefficient hIm hσ).comp hXa.measurable).stronglyMeasurable
  have hInRow (x : D) : ∀ᵐ (p : Path) ∂P x, ∀ t : ℝ≥0, X t p ∈ I := by
    obtain ⟨_,_,_,_,hIn,_,_,_⟩ := hSDER x i
    exact hIn.mono fun _ hp t => (hp t).1
  have hIn : ∀ᵐ (p : Path) ∂Q, ∀ t : ℝ≥0, X t p ∈ I :=
    Measure.ae_comp_of_ae_ae
      (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem
        (hI.preimage CX.continuous)) (Eventually.of_forall hInRow)
  have hPhysical : ∀ᵐ (p : Path) ∂Q, ∀ t : ℝ≥0, X t p ∈ I ∧ K t p = σ (X t p) :=
    hIn.mono fun p hp t => ⟨hp t,interiorCoefficient_eq_of_mem σ (hp t)⟩
  have hKc : ∀ᵐ (p : Path) ∂Q, Continuous (fun t => K t p) := by
    filter_upwards [hPhysical] with p hp
    have hσ : ContinuousOn σ I := Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.mul ha)
    exact (hσ.comp_continuous (CX.continuous.comp p.continuous) (fun t => (hp t).1)).congr
      (fun t => (hp t).2.symm)
  refine ⟨hB,hInd,hKa,hKc,hPhysical,?_,?_,?_⟩
  · let A (t : ℝ≥0) (p : Path) := ∫ r in Ioc (0 : ℝ) (t : ℝ),
      interiorCoefficient I b (X r.toNNReal p)
    let E (t : ℝ≥0) (p : Path) := X t p-X 0 p-A t p-(L (p t)-U (p t))
    have hAeq (Q' : Measure Path) (hQ' : ∀ᵐ (p : Path) ∂Q', ∀ t : ℝ≥0, X t p ∈ I) :
        ∀ᵐ (p : Path) ∂Q', ∀ t : ℝ≥0, A t p = ∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal p) := by
      filter_upwards [hQ'] with p hp t
      exact integral_congr_ae (Eventually.of_forall fun r => interiorCoefficient_eq_of_mem b (hp r.toNNReal))
    have hEm (t : ℝ≥0) : Measurable (E t) := by
      have hX (r : ℝ≥0) : Measurable (X r) := CX.continuous.measurable.comp (ContinuousMap.measurable_eval r)
      have hXprod : Continuous (fun q : Path × ℝ => X q.2.toNNReal q.1) :=
        CX.continuous.comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
      have hA := (measurable_interiorCoefficient hIm hb).comp hXprod.measurable
      have hA' : Measurable (A t) := hA.stronglyMeasurable.integral_prod_right'.measurable
      have hLm := L.continuous.measurable.comp (ContinuousMap.measurable_eval t)
      have hUm := U.continuous.measurable.comp (ContinuousMap.measurable_eval t)
      exact (((hX t).sub (hX 0)).sub hA').sub (hLm.sub hUm)
    let J := continuousLocalIto hB ℱ hBa hInd K hKa hKc
    have hOne (t : ℝ≥0) : E t =ᵐ[Q] J t := by
      have hM (n : ℕ) : Measurable (randomLeftSum B K t n) := randomLeftSum_measurable ℱ hBa K hKa t n
      apply tendstoInMeasure_ae_unique
        (tendstoInMeasure_mixture_of_rows ξ P (randomLeftSum B K t) (E t) hM (hEm t) ?_)
        (continuousLocalIto_leftSum_tendstoInMeasure hB ℱ hBa hInd K hKa hKc t)
      intro x
      obtain ⟨hBx,hIdx,hKax,hKcx,_,hEqx,_,_⟩ := hSDER x i
      apply TendstoInMeasure.congr_right _
        (continuousLocalIto_leftSum_tendstoInMeasure hBx ℱ hBa hIdx K hKax hKcx t)
      filter_upwards [hEqx,hAeq (P x) (hInRow x)] with p hx ha
      have he : X t p-X 0 p-(∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal p))-
          (L (p t)-U (p t)) = continuousLocalIto hBx ℱ hBa hIdx K hKax hKcx t p := hx t
      exact ((show E t p = _ from by unfold E; rw [ha]).trans he).symm
    have hEc : ∀ᵐ (p : Path) ∂Q, Continuous (fun t => E t p) := by
      filter_upwards [hAeq Q hIn,hIn] with p he hp
      have hc := hb.comp_continuous (CX.continuous.comp p.continuous) hp
      have hAc := continuous_time_integral_of_path (fun t f => b (X t f)) p hc
      exact (((CX.continuous.comp p.continuous).sub continuous_const).sub (hAc.congr fun t => (he t).symm)).sub
        ((L.continuous.comp p.continuous).sub (U.continuous.comp p.continuous))
    have hJc := (continuousLocalIto_spec hB ℱ hBa hInd K hKa hKc).2.1
    have hFull := continuous_process_indistinguishable E J hEc hJc hOne
    filter_upwards [hFull,hAeq Q hIn] with p hp ha t
    change X t p-X 0 p-(∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal p))-
      (L (p t)-U (p t)) = J t p
    simpa only [E,ha] using hp t
  · apply ae_canonicalContact_of_mixture ξ P L (lower i)
    intro x
    obtain ⟨_,_,_,_,_,_,hL,_⟩ := hSDER x i
    exact hL
  · apply ae_canonicalContact_of_mixture ξ P U (upper i)
    intro x
    obtain ⟨_,_,_,_,_,_,_,hU⟩ := hSDER x i
    exact hU

private def movingContactGap
    (wall : ι → Option κ) (i : ι) : C(V,ℝ) :=
  match wall i with
  | none => ContinuousMap.const _ 1
  | some j => ⟨fun p => p.1.1 i-p.1.2 j,
      ((continuous_apply i).comp (continuous_fst.comp continuous_fst)).sub
        ((continuous_apply j).comp (continuous_snd.comp continuous_fst))⟩

omit [Fintype ι] [Fintype κ] [LT κ] in
private theorem movingContactGap_zero_iff (wall : ι → Option κ) (i : ι) (p : V) :
    movingContactGap wall i p = 0 ↔ ∃ j, wall i = some j ∧ p.1.1 i = p.1.2 j := by
  cases h : wall i <;> simp [movingContactGap,h,sub_eq_zero]

/-- Probability mixing retains the actual original-coefficient SDER. -/
theorem hasCanonicalReflectedSDER_mixture
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (w : InterlacingWallIndices ι κ) (ξ : Measure D) [IsProbabilityMeasure ξ]
    (P : Kernel D Path) [IsMarkovKernel P]
    (hSDER : ∀ x, HasCanonicalReflectedSDER (P x) a b I w) :
    HasCanonicalReflectedSDER (P ∘ₘ ξ) a b I w := by
  let lower := movingContactGap w.lower
  let upper := movingContactGap w.upper
  have hGap (ν : Measure Path) [IsProbabilityMeasure ν] :
      HasCanonicalContactSDER ν a b I lower upper ↔ HasCanonicalReflectedSDER ν a b I w := by
    constructor
    · intro H i
      obtain ⟨hB,hInd,hKa,hKc,hIn,hEq,hL,hU⟩ := H i
      exact ⟨hB,hInd,hKa,hKc,hIn,hEq,
        hL.mono (fun p hp => ⟨hp.1,hp.2.1,hp.2.2.mono fun t ht => (movingContactGap_zero_iff w.lower i (p t)).mp ht⟩),
        hU.mono (fun p hp => ⟨hp.1,hp.2.1,hp.2.2.mono fun t ht => (movingContactGap_zero_iff w.upper i (p t)).mp ht⟩)⟩
    · intro H i
      obtain ⟨hB,hInd,hKa,hKc,hIn,hEq,hL,hU⟩ := H i
      exact ⟨hB,hInd,hKa,hKc,hIn,hEq,
        hL.mono (fun p hp => ⟨hp.1,hp.2.1,hp.2.2.mono fun t ht => (movingContactGap_zero_iff w.lower i (p t)).mpr ht⟩),
        hU.mono (fun p hp => ⟨hp.1,hp.2.1,hp.2.2.mono fun t ht => (movingContactGap_zero_iff w.upper i (p t)).mpr ht⟩)⟩
  exact (hGap (P ∘ₘ ξ)).mp (hasCanonicalContactSDER_mixture R.isOpen.isLocallyClosed
    R.diffusion.continuousOn R.drift lower upper ξ P (fun x => (hGap (P x)).mpr (hSDER x)))

/-- Probability mixing preserves the one-wall equation on the whole
physical carrier and the supports of both original Stieltjes pushes. -/
theorem hasCanonicalOneWallReflectedSDER_mixture
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (w : InterlacingWallIndices ι κ) {isLower : Bool} {wall : ℝ}
    (Dwall : ScalarRegularEndpointLimits a b I wall) (hI : IsLocallyClosed (insert wall I))
    (ξ : Measure D) [IsProbabilityMeasure ξ] (P : Kernel D Path) [IsMarkovKernel P]
    (hSDER : ∀ x, HasCanonicalOneWallReflectedSDER (P x) a b I w isLower wall) :
    HasCanonicalOneWallReflectedSDER (P ∘ₘ ξ) a b I w isLower wall := by
  let lower (i : ι) := (oneWallLowerContactGap w isLower wall i).comp canonicalReflectedPair
  let upper (i : ι) := (oneWallUpperContactGap w isLower wall i).comp canonicalReflectedPair
  have hGap (ν : Measure Path) [IsProbabilityMeasure ν] :
      HasCanonicalContactSDER ν a b (insert wall I) lower upper ↔ HasCanonicalOneWallReflectedSDER ν a b I w isLower wall := by
    constructor
    · intro H i
      obtain ⟨hB,hInd,hKa,hKc,hIn,hEq,hL,hU⟩ := H i
      exact ⟨hB,hInd,hKa,hKc,hIn,hEq,
        hL.mono (fun p hp => ⟨hp.1,hp.2.1,hp.2.2.mono fun t ht => (oneWallLowerContactGap_zero_iff w isLower wall i (p t).1).mp ht⟩),
        hU.mono (fun p hp => ⟨hp.1,hp.2.1,hp.2.2.mono fun t ht => (oneWallUpperContactGap_zero_iff w isLower wall i (p t).1).mp ht⟩)⟩
    · intro H i
      obtain ⟨hB,hInd,hKa,hKc,hIn,hEq,hL,hU⟩ := H i
      exact ⟨hB,hInd,hKa,hKc,hIn,hEq,
        hL.mono (fun p hp => ⟨hp.1,hp.2.1,hp.2.2.mono fun t ht => (oneWallLowerContactGap_zero_iff w isLower wall i (p t).1).mpr ht⟩),
        hU.mono (fun p hp => ⟨hp.1,hp.2.1,hp.2.2.mono fun t ht => (oneWallUpperContactGap_zero_iff w isLower wall i (p t).1).mpr ht⟩)⟩
  obtain ⟨ha,hb⟩ := Dwall.continuousOn_insertWall R
  exact (hGap (P ∘ₘ ξ)).mp (hasCanonicalContactSDER_mixture hI ha hb lower upper ξ P
    (fun x => (hGap (P x)).mpr (hSDER x)))

end InterlacingDiffusions.Stochastic
