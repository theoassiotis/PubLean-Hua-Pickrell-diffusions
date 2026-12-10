module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularDoobComparison

/-! Law comparison with the actual left-reflecting lower row. Only the
right physical wall is inserted as an upper comparison rank, so a
lower visit to the reflecting left endpoint is allowed. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage

open OneWallRegularTwoLevelStage ScalarStartLaw

variable {n : ℕ}
local notation "Row" => (Fin (n+1) → ℝ)
local notation "ranked" => InterlacingWallIndices.equal (n+1)
local notation "rankPad" => oneWallComparisonIndices (InterlacingWallIndices.equal (n+1)) false

/-- Each upward X regulator is attached to a lower coordinate. Thus the
same literal two-regular prefix has only one physical X contact, at the
right wall, without any restriction on left reflection of the Y row. -/
@[no_expose] def SuppliedTwoRegularRankedReflectedPrefix.toEqualFiniteMixedRightPrefix
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
    {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {σ b : ℝ → ℝ} {l u : ℝ} {X Y : ℝ≥0 → Ω → Row} {r : Ω → ℝ≥0}
    (U : SuppliedTwoRegularRankedReflectedPrefix P B hB ℱ hBa hind σ b ranked l u X Y r) :
    SuppliedOneWallRankedReflectedPrefix P B hB ℱ hBa hind σ b ranked false u X Y r where
  lower := U.lower
  upper := U.upper
  equation := U.equation
  path_eq := U.path_eq
  lower_support i := (U.lower_support i).mono fun _ h =>
    h.mono fun _ ht => by
      rcases ht with ⟨h,_⟩ | h
      · rw [InterlacingWallIndices.equal_lower] at h
        exact (Option.some_ne_none _ h).elim
      · exact Or.inr h
  upper_support i := (U.upper_support i).mono fun _ h =>
    h.mono fun _ ht => by
      rcases ht with ⟨h,he⟩ | h
      · exact Or.inl ⟨by simp [physicalUpper,h],he⟩
      · exact Or.inr h

private theorem finiteMixed_padded_geometry {l u : ℝ} (X Y : Row)
    (hY : StrictMono Y) (hYI : ∀ j, Y j ∈ Ico l u) (hX : ∀ i, X i ∈ Icc l u)
    (hL : ∀ i j, (ranked).lower i = some j → Y j ≤ X i)
    (hU : ∀ i j, (ranked).upper i = some j → X i ≤ Y j) :
    StrictMono (oneWallComparisonRow false u Y) ∧
    (∀ i j, (rankPad).lower i = some j → oneWallComparisonRow false u Y j ≤ X i) ∧
    (∀ i j, (rankPad).upper i = some j → X i ≤ oneWallComparisonRow false u Y j) :=
  ⟨oneWallComparisonRow_strictMono false u Y hY (fun j => (hYI j).2),
    oneWallComparisonIncidence ranked false u X Y (fun i => (hX i).2) hL hU⟩

/-- Equal laws of the entire actual lower row and the upper driver history
identify the raw upper/lower position law for the finite mixed system. -/
theorem suppliedFiniteMixed_pair_joint_identDistrib_of_ae_continuous
    {a b : ℝ → ℝ} {l u : ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
    (x fallback : Row) (hXstart : ∀ i, x i ∈ Icc l u) (hFallbackI : ∀ j, fallback j ∈ Ico l u)
    (hFallbackStrict : StrictMono fallback)
    (hFallbackL : ∀ i j, (ranked).lower i = some j → fallback j ≤ x i)
    (hFallbackU : ∀ i j, (ranked).upper i = some j → x i ≤ fallback j)
    {Ω Ω' δ : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [P.IsComplete] [Q.IsComplete]
    {ℱ : Filtration ℝ≥0 mΩ} {𝒢 : Filtration ℝ≥0 mΩ'}
    {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {B' : Fin (n+1) → ℝ≥0 → Ω' → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hB' : ∀ i, IsBrownianReal (B' i) Q) (hB'a : ∀ i, StronglyAdapted 𝒢 (B' i))
    (hind' : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B' i t ω-B' i s ω) inferInstance) (𝒢 s) Q)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hNull' : ∀ N : Set Ω', MeasurableSet N → Q N = 0 → MeasurableSet[𝒢 0] N)
    (driver : Fin (n+1) → ℝ≥0 → δ) (Wread : Ω → δ → ℝ) (Wread' : Ω' → δ → ℝ)
    (hW : ∀ i ω t, Wread ω (driver i t) = B i t ω)
    (hW' : ∀ i ω t, Wread' ω (driver i t) = B' i t ω)
    (Y : ℝ≥0 → Ω → Row) (Y' : ℝ≥0 → Ω' → Row)
    (hYA : StronglyAdapted ℱ Y) (hYA' : StronglyAdapted 𝒢 Y')
    (hYC : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (hYC' : ∀ᵐ ω ∂Q, Continuous (fun t => Y' t ω))
    (hLaw : IdentDistrib (fun ω => (Wread ω,fun t => Y t ω))
      (fun ω => (Wread' ω,fun t => Y' t ω)) P Q)
    (X : ℝ≥0 → Ω → Row) (X' : ℝ≥0 → Ω' → Row)
    (hXA : StronglyAdapted ℱ X) (hXA' : StronglyAdapted 𝒢 X')
    (hXC : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hXC' : ∀ᵐ ω ∂Q, Continuous (fun t => X' t ω))
    (hx : ∀ᵐ ω ∂P, ∀ i, X 0 ω i = x i) (hx' : ∀ᵐ ω ∂Q, ∀ i, X' 0 ω i = x i)
    (hGeo : ∀ᵐ ω ∂P, ∀ t,
      StrictMono (Y t ω) ∧ (∀ k, Y t ω k ∈ Ico l u) ∧ (∀ i, X t ω i ∈ Icc l u) ∧
        (∀ i k, (ranked).lower i = some k → Y t ω k ≤ X t ω i) ∧
        (∀ i k, (ranked).upper i = some k → X t ω i ≤ Y t ω k))
    (hGeo' : ∀ᵐ ω ∂Q, ∀ t,
      StrictMono (Y' t ω) ∧ (∀ k, Y' t ω k ∈ Ico l u) ∧ (∀ i, X' t ω i ∈ Icc l u) ∧
        (∀ i k, (ranked).lower i = some k → Y' t ω k ≤ X' t ω i) ∧
        (∀ i k, (ranked).upper i = some k → X' t ω i ≤ Y' t ω k))
    (hUpper : ∀ T : ℝ≥0, Nonempty (SuppliedTwoRegularRankedReflectedPrefix P B hB ℱ hBa hind
      (fun r => Real.sqrt (2*a r)) b ranked l u X Y (fun _ => T)))
    (hUpper' : ∀ T : ℝ≥0, Nonempty (SuppliedTwoRegularRankedReflectedPrefix Q B' hB' 𝒢 hB'a hind'
      (fun r => Real.sqrt (2*a r)) b ranked l u X' Y' (fun _ => T))) :
    IdentDistrib (fun ω => (Wread ω,fun t => (X t ω,Y t ω)))
      (fun ω => (Wread' ω,fun t => (X' t ω,Y' t ω))) P Q := by
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion (I := (univ : Set ℝ))
    isOpen_univ ordConnected_univ (mem_univ l)
  let pad := oneWallComparisonRow (n := n) false u
  obtain ⟨hStrict,hL,hU⟩ :=
    finiteMixed_padded_geometry x fallback hFallbackStrict hFallbackI hXstart hFallbackL hFallbackU
  obtain ⟨Dcap⟩ := SuppliedLiveLowerCharts.exists_charts E
    (fun i => mem_univ (x i)) (fun i => mem_univ (pad fallback i)) hStrict hL hU
  let σ (v : ℝ) := Real.sqrt (2*a v)
  let σ' := retractCoefficient σ l u hlu.le
  let b' := retractCoefficient b l u hlu.le
  obtain ⟨K,hbC,hσ,hN⟩ := exists_closed_coefficients R hlu Dₗ Dᵤ L hb
  have hσC : ContinuousOn σ' univ := (retractCoefficient_uniformContinuous hlu.le hσ).continuous.continuousOn
  have hbL : LipschitzOnWith L b' univ := (lipschitzWith_retractCoefficient_of_lipschitzOnWith hlu.le hbC).lipschitzOnWith
  have hσEq : EqOn σ σ' (Icc l u) := fun _ hv => (retractCoefficient_eq hlu.le hv).symm
  have hbEq : EqOn b b' (Icc l u) := fun _ hv => (retractCoefficient_eq hlu.le hv).symm
  have hNoise (s : ℝ) (_hs : s ∈ univ) (r : ℝ) (_hr : r ∈ univ) (hne : s ≠ r) :
      (σ' s - σ' r)^2 ≤ (K : ℝ)*|s-r| :=
    yw_bound_retractCoefficient hlu.le scalarLinearYWModulus K (fun x hx y hy _ => hN x hx y hy) hne
  let Z (t : ℝ≥0) (ω : Ω) := pad (Y t ω)
  let Z' (t : ℝ≥0) (ω : Ω') := pad (Y' t ω)
  have hp := continuous_oneWallComparisonRow (n := n) false u
  let augment (q : (δ → ℝ) × (ℝ≥0 → Row)) := (q.1,fun t => pad (q.2 t))
  have hPadLaw : IdentDistrib (fun ω => (Wread ω,fun t => Z t ω))
      (fun ω => (Wread' ω,fun t => Z' t ω)) P Q :=
    hLaw.comp (u := augment) (measurable_fst.prodMk (Measurable.of_eval fun t =>
      hp.measurable.comp ((measurable_pi_apply t).comp measurable_snd)))
  have hCast :=
    Dcap.supplied_live_pair_joint_identDistrib_of_ae_continuousNoise
      hσC L K hbL scalarLinearYWModulus hNoise hB hBa hind hB' hB'a hind' hNull hNull' driver Wread Wread' hW hW'
      Z Z' (fun t => hp.comp_stronglyMeasurable (hYA t)) (fun t => hp.comp_stronglyMeasurable (hYA' t))
      (hYC.mono fun _ ht => hp.comp ht) (hYC'.mono fun _ ht => hp.comp ht) hPadLaw
      X X' hXA hXA' hXC hXC' hx hx'
      (by
        filter_upwards [hGeo] with ω hg t
        obtain ⟨hs,hy,hx,hL,hU⟩ := hg t
        obtain ⟨hs',hL',hU'⟩ := finiteMixed_padded_geometry _ _ hs hy hx hL hU
        exact ⟨hs',fun _ => mem_univ _,hL',hU'⟩)
      (by
        filter_upwards [hGeo'] with ω hg t
        obtain ⟨hs,hy,hx,hL,hU⟩ := hg t
        obtain ⟨hs',hL',hU'⟩ := finiteMixed_padded_geometry _ _ hs hy hx hL hU
        exact ⟨hs',fun _ => mem_univ _,fun _ => mem_univ _,hL',hU'⟩)
      (fun T => (hUpper T).map fun U => U.toEqualFiniteMixedRightPrefix.toComparisonRank ranked false u
        (hGeo.mono fun _ hg t _ => (hg t).2.2.1) hσEq hbEq)
      (fun T => (hUpper' T).map fun U => U.toEqualFiniteMixedRightPrefix.toComparisonRank ranked false u
        (hGeo'.mono fun _ hg t _ => (hg t).2.2.1) hσEq hbEq)
  let ix := (oneWallComparisonRank (n := n) false).succAbove
  let retain (q : (δ → ℝ) × (ℝ≥0 → Row × (Fin (n+2) → ℝ))) :=
    (q.1,fun t => ((q.2 t).1,fun j => (q.2 t).2 (ix j)))
  have hRetain : Measurable retain :=
    measurable_fst.prodMk (Measurable.of_eval fun t =>
      (measurable_fst.prodMk (Measurable.of_eval fun j =>
        (measurable_pi_apply (ix j)).comp measurable_snd)).comp
          ((measurable_pi_apply t).comp measurable_snd))
  simpa only [Function.comp_def,retain,Z,Z',ix,pad,oneWallComparisonRow_original] using hCast.comp hRetain

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
