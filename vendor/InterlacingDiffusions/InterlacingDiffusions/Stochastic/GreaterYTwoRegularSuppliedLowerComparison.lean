module

public import InterlacingDiffusions.Stochastic.GreaterYRegularSuppliedUpperComparison
public import InterlacingDiffusions.Stochastic.PredeathClosedExit

/-! Supplied greater-Y equations with two reflecting physical lower walls.
The common bounded cutoffs and the live finite death trace only see the
closing lower gaps. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1300000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.GreaterYRegularCompactStage

open TwoRegularJointStage

/-- The actual supplied pair before the first lower collision. The two
regular lower reflectors stay in the live state space. -/
structure SuppliedGreaterYTwoRegular {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (a b d : ℝ → ℝ) (l u : ℝ) (x : Fin n → ℝ) (y : Fin (n+1) → ℝ) where
  upper : ℝ≥0 → Ω → Fin n → ℝ
  lower : ℝ≥0 → Ω → Fin (n+1) → ℝ
  lifetime : Ω → WithTop ℝ≥0
  lifetime_isStoppingTime : IsStoppingTime ℱ lifetime
  upper_initial : ∀ᵐ ω ∂P, ∀ i, upper 0 ω i = x i
  lower_initial : lower 0 =ᵐ[P] fun _ => y
  lower_adapted : StronglyAdapted ℱ lower
  lower_live : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    (∀ i, lower t ω i ∈ Icc l u) ∧ StrictMono (lower t ω) ∧ ContinuousAt (fun s => lower s ω) t
  interlaces : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < lifetime ω →
    greaterYInterlaces (upper t ω) (lower t ω)
  lower_death : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, lifetime ω = (t : WithTop ℝ≥0) → 0 < t ∧
    ∃ i : Fin n, Tendsto (fun s => lower s ω i.succ - lower s ω i.castSucc) (𝓝[<] t) (𝓝 0)
  lower_prefix : ∀ (r : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
    (∃ T : ℝ≥0, ∀ ω, r ω ≤ T) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < lifetime ω) →
    ∃ U : ∀ i, ReflectedPrefixEquation P (B (.inr i)) (hB (.inr i)) ℱ (hBa (.inr i)) (hind (.inr i))
      (fun z => Real.sqrt (2*a z)) d (scalarConstantWall l) (scalarConstantWall u) r,
      ∀ᵐ ω ∂P, ∀ t ≤ r ω, ∀ i, (U i).path t ω = lower t ω i
  upper_prefix : ∀ (r : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) →
    (∃ T : ℝ≥0, ∀ ω, r ω ≤ T) → (∀ᵐ ω ∂P, (r ω : WithTop ℝ≥0) < lifetime ω) →
    Nonempty (SuppliedTwoRegularRankedReflectedPrefix P (fun i => B (.inl i)) (fun i => hB (.inl i))
      ℱ (fun i => hBa (.inl i)) (fun i => hind (.inl i)) (fun z => Real.sqrt (2*a z)) b
      (InterlacingWallIndices.greaterY n) l u upper lower r)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {l u : ℝ} {x : Fin n → ℝ} {y : Fin (n+1) → ℝ}
  (S : SuppliedGreaterYTwoRegular P B hB ℱ hBa hind a b d l u x y)

namespace SuppliedGreaterYTwoRegular

/-- Direct observation of the original supplied pair. -/
def observation (t : ℝ≥0) (ω : Ω) : (Fin n → ℝ) × (Fin (n+1) → ℝ) :=
  (S.upper t ω,S.lower t ω)

theorem ae_lifetime_pos : ∀ᵐ ω ∂P, 0 < S.lifetime ω := by
  filter_upwards [S.lower_death] with ω h
  by_contra! h0
  exact (lt_irrefl (0 : ℝ≥0)) (h 0 (le_antisymm h0 bot_le)).1

end SuppliedGreaterYTwoRegular

variable (G : PhysicalReflectedLowerRow P n (fun i => B (.inr i)) (fun i => hB (.inr i))
    ℱ (fun i => hBa (.inr i)) (fun i => hind (.inr i)) a d l u y)
  (C : StageConstruction (b := b) (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) G x)

local notation "δ" => C.delta
local notation "T" => scalarInteriorHorizon
local notation "κ" => fun j => clock G (δ j) (T j)
local notation "σ" => fun z => Real.sqrt (2*a z)

/-- The supplied reflected lower row has the same bounded gap cutoff as
its autonomous construction, with both original drivers and wall pushes. -/
theorem suppliedGreaterYTwoRegular_lower_stages_agree
    (hlu : l < u) (L K : ℝ≥0) (hd : LipschitzOnWith L d (Icc l u))
    (hNoise : ∀ z ∈ Icc l u, ∀ r ∈ Icc l u, (σ z - σ r)^2 ≤ (K : ℝ)*|z-r|)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N) (j : ℕ) :
    ∀ᵐ ω ∂P, (κ j ω : WithTop ℝ≥0) < S.lifetime ω ∧
      ∀ t ≤ κ j ω, S.lower t ω = G.path t ω := by
  let p := interlacingGapSensor (δ j) S.lower
  let qR := interlacingGapSensor (δ j) G.path
  let φ (z : Fin (n+1) → ℝ) := 1-adjacentGapControl (δ j) z
  have hφ : Continuous φ := continuous_const.sub (adjacentGapControl_continuous _)
  have hpa : StronglyAdapted ℱ p := fun t => hφ.comp_stronglyMeasurable (S.lower_adapted t)
  have hpc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < S.lifetime ω →
      ContinuousAt (p · ω) t := S.lower_live.mono fun _ h t ht => hφ.continuousAt.comp (h t ht).2.2
  have hEscape : ∀ᵐ ω ∂P, ∀ r : ℝ≥0, S.lifetime ω = (r : WithTop ℝ≥0) →
      ∃ v < r, ∀ t ∈ Ioo v r, p t ω ≤ 0 := by
    filter_upwards [S.lower_death] with ω h r hr
    obtain ⟨hpos,i,hLim⟩ := h r hr
    have hδ := C.delta_pos j
    obtain ⟨v,hv,hOutside⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hpos).mp
      (hLim.eventually (Iio_mem_nhds hδ))
    refine ⟨v,hv,fun t ht => ?_⟩
    change 1-adjacentGapControl (δ j) (S.lower t ω) ≤ 0
    exact sub_nonpos.mpr ((adjacentGapControl_properties (δ j) hδ _).2.2.1 i (hOutside ht).le)
  obtain ⟨Q,hQa,hQeq,hQL⟩ := exists_repaired_predeathClosedExitSensor ℱ hNull
    S.lifetime S.lifetime_isStoppingTime p hpa hpc hEscape (T j)
  let q (t : ℝ≥0) (ω : Ω) := Q ω t
  let r := boundedClosedExitTime q (T j)
  have hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)) :=
    boundedClosedExitTime_isStoppingTime_of_continuous ℱ q hQa (fun ω => (Q ω).continuous) (T j)
  obtain ⟨V,hV⟩ := S.lower_prefix r hr ⟨T j,boundedClosedExitTime_le q _⟩ hQL
  let z (t : ℝ≥0) (ω : Ω) := min (qR t ω) (q t ω)
  let η := boundedClosedExitTime z (T j)
  have hη (ω : Ω) : η ω = min (κ j ω) (r ω) := by
    simpa only [η,z,r,clock,interlacingGapExit,qR,min_self] using
      boundedClosedExitTime_min_sensor_horizon qR q (T j) (T j) ω
  have hηr (ω : Ω) : η ω ≤ r ω := (hη ω).trans_le (min_le_right _ _)
  have hηT (ω : Ω) : η ω ≤ T j := boundedClosedExitTime_le z _ ω
  have hqR := interlacingGapControl_process ℱ (δ j) G.path G.adapted G.continuous
  have hzAdapt : StronglyAdapted ℱ z := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable ((hqR.2.2.1 t).prodMk (hQa t))
  have hzCont : ∀ᵐ ω ∂P, Continuous (z · ω) := Eventually.of_forall fun ω =>
    (hqR.2.2.2 ω).min (Q ω).continuous
  have hEach (i : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ t ≤ η ω, G.path t ω i = (V i).path t ω := by
    let M := (G.equation (T j) i).restrictPrefix η (Eventually.of_forall hηT)
      (scalarConstantWall l) (scalarConstantWall u)
      (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
    let N := (V i).restrictPrefix η (Eventually.of_forall hηr)
      (scalarConstantWall l) (scalarConstantWall u)
      (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
    have hM : M.path = fun t ω => G.path t ω i := G.equation_path _ i
    have hMD : ∀ᵐ ω ∂P, ∀ t, t ≤ η ω → M.path t ω ∈ Icc l u := by
      rw [hM]
      exact Eventually.of_forall fun ω t _ => G.domain ω t i
    have hND : ∀ᵐ ω ∂P, ∀ t, t ≤ η ω → N.path t ω ∈ Icc l u := by
      filter_upwards [hV,S.lower_live,hQL] with ω hv hLive hl t ht
      have htr := ht.trans (hηr ω)
      change (V i).path t ω ∈ Icc l u
      rw [hv t htr i]
      exact (hLive t ((WithTop.coe_le_coe.mpr htr).trans_lt hl)).1 i
    have h0 : M.path 0 =ᵐ[P] N.path 0 := by
      filter_upwards [hV,S.lower_initial] with ω hv hInit
      change M.path 0 ω = (V i).path 0 ω
      rw [hM]
      change G.path 0 ω i = (V i).path 0 ω
      rw [G.initial,hv 0 bot_le i,hInit]
    have hComp := M.path_push_unique_of_contact N hzAdapt hzCont scalarLinearYWModulus K
      (fun x hx y hy _ => hNoise x hx y hy) hMD hND L hd h0 (Eventually.of_forall fun _ _ _ => hlu)
    rw [hM] at hComp
    exact hComp.mono fun _ h t ht => (h t ht).1
  filter_upwards [ae_all_iff.mpr hEach,hV,hQL,hQeq] with ω h hv hl hQ
  have hRow (t : ℝ≥0) (ht : t ≤ min (κ j ω) (r ω)) : G.path t ω = S.lower t ω := by
    have htη : t ≤ η ω := ht.trans_eq (hη ω).symm
    exact funext fun i => (h i t htη).trans (hv t (htη.trans (hηr ω)) i)
  have hSigns (t : ℝ≥0) (ht : t ≤ min (κ j ω) (r ω)) : qR t ω ≤ 0 ↔ q t ω ≤ 0 := by
    have hAlive : (t : WithTop ℝ≥0) < S.lifetime ω :=
      (WithTop.coe_le_coe.mpr (ht.trans (min_le_right _ _))).trans_lt hl
    rw [show q t ω = predeathClippedSensor S.lifetime p t ω from hQ t]
    simp only [predeathClippedSensor,ite_eq_left hAlive,max_le_iff,le_rfl,true_and]
    change φ (G.path t ω) ≤ 0 ↔ φ (S.lower t ω) ≤ 0
    rw [hRow t ht]
  have he : κ j ω = r ω := boundedClosedExitTime_eq_of_nonpos_overlap qR q (T j) ω
    (hqR.2.2.2 ω) (Q ω).continuous hSigns
  exact ⟨(WithTop.coe_eq_coe.mpr he).trans_lt hl,fun t ht => (hRow t (le_min ht (ht.trans_eq he))).symm⟩

end InterlacingDiffusions.Stochastic.GreaterYRegularCompactStage
