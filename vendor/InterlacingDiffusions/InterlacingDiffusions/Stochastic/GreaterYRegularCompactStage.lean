module

public import InterlacingDiffusions.Stochastic.GreaterYRegularLowerRow
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYSourceRanks
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointStages
public import InterlacingDiffusions.Stochastic.RegulatorAdaptedCompactPrefix

/-! Actual greater-Y compact equations with an autonomous reflected lower
row. There are no physical spatial exit clocks: the only lower cutoff is
the positive-gap clock, capped at a deterministic horizon. Every upper
coordinate retains its given Brownian driver and both moving pushes. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYRegularCompactStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {l u : ℝ} {y : Fin (n+1) → ℝ}
  (G : PhysicalReflectedLowerRow P n YB hYB ℱ hYBa hindY a d l u y)

/-- A common lower clock, with no killing at a physical reflecting wall. -/
def clock (δ : ℝ) (T : ℝ≥0) : Ω → ℝ≥0 := interlacingGapExit δ G.path T

theorem clock_le_horizon (δ : ℝ) (T : ℝ≥0) (ω : Ω) : clock G δ T ω ≤ T :=
  boundedClosedExitTime_le _ _ _

theorem clock_isStoppingTime (δ : ℝ) (T : ℝ≥0) :
    IsStoppingTime ℱ (fun ω => (clock G δ T ω : WithTop ℝ≥0)) :=
  interlacingGapExit_isStoppingTime ℱ δ G.path G.adapted G.continuous T

/-- The genuine lower paths frozen at their common positive-gap stop. -/
def walls (δ : ℝ) (T : ℝ≥0) : ℝ≥0 → Ω → Fin (n+1) → ℝ :=
  stoppedInterlacingWalls δ G.path T

theorem walls_initial (δ : ℝ) (T : ℝ≥0) (ω : Ω) : walls G δ T 0 ω = y := by
  simp [walls,stoppedInterlacingWalls,G.initial]

theorem walls_continuous (δ : ℝ) (T : ℝ≥0) (ω : Ω) :
    Continuous (fun t => walls G δ T t ω) :=
  (G.continuous ω).comp (continuous_id.min continuous_const)

theorem walls_adapted (δ : ℝ) (T : ℝ≥0) : StronglyAdapted ℱ (walls G δ T) := by
  have heq : stoppedProcess G.path (fun ω => (clock G δ T ω : WithTop ℝ≥0)) = walls G δ T := by
    funext t ω
    simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
    rfl
  rw [← heq]
  exact G.adapted.stoppedProcess G.continuous (clock_isStoppingTime G δ T)

theorem walls_eq_path (δ : ℝ) (T : ℝ≥0) (ω : Ω) {t : ℝ≥0}
    (ht : t ≤ clock G δ T ω) : walls G δ T t ω = G.path t ω :=
  congrArg (fun s => G.path s ω) (min_eq_left ht)

theorem walls_domain (δ : ℝ) (T : ℝ≥0) (ω : Ω) (t : ℝ≥0) (i : Fin (n+1)) :
    walls G δ T t ω i ∈ Icc l u := G.domain ω _ i

theorem walls_strictMono {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ i : Fin n, 2*δ ≤ y i.succ-y i.castSucc)
    (T : ℝ≥0) (ω : Ω) (t : ℝ≥0) : StrictMono (walls G δ T t ω) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have hg := interlacingGapExit_gaps δ hδ G.path G.continuous
    (fun ω i => by rw [G.initial]; exact hgap i) T ω _ (min_le_right t _) i
  exact sub_pos.mp (hδ.trans_le hg)

theorem clock_pos {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ i : Fin n, 2*δ ≤ y i.succ-y i.castSucc)
    {T : ℝ≥0} (hT : 0 < T) (ω : Ω) : 0 < clock G δ T ω := by
  apply boundedClosedExitTime_pos_of_positive_initial _ _ _
    ((interlacingGapControl_process ℱ δ G.path G.adapted G.continuous).2.2.2 ω) _ hT
  change 0 < 1-adjacentGapControl δ (G.path 0 ω)
  rw [G.initial,(adjacentGapControl_properties δ hδ y).2.1 hgap,sub_zero]
  exact zero_lt_one

/-- Path-valued genuine lower coordinate at the common stop. -/
def wallPath (δ : ℝ) (T : ℝ≥0) (i : Fin (n+1)) (ω : Ω) : C(ℝ≥0,ℝ) :=
  ⟨fun t => walls G δ T t ω i,(continuous_apply i).comp (walls_continuous G δ T ω)⟩

/-- Every upper lower wall is the adjacent autonomous coordinate. -/
def lower (δ : ℝ) (T : ℝ≥0) (i : Fin n) : Ω → C(ℝ≥0,ℝ) := wallPath G δ T i.castSucc

/-- Every upper upper wall is the other adjacent autonomous coordinate. -/
def upper (δ : ℝ) (T : ℝ≥0) (i : Fin n) : Ω → C(ℝ≥0,ℝ) := wallPath G δ T i.succ

variable {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}

/-- Actual compact moving-gap equations, with the lower carrier closed at
both physical reflecting endpoints. The original upper drivers are used. -/
theorem exists_prefixes (δ : ℝ) (T : ℝ≥0) (x : Fin n → ℝ)
    (hlu : l < u) (hδ : 0 < δ) (hgap : ∀ i : Fin n, 2*δ ≤ y i.succ-y i.castSucc)
    (hxy : greaterYInterlaces x y)
    (L K : ℝ≥0) (hb : LipschitzOnWith L b (Icc l u))
    (hσ : ContinuousOn (fun z => Real.sqrt (2*a z)) (Icc l u))
    (hN : ∀ z ∈ Icc l u, ∀ v ∈ Icc l u,
      (Real.sqrt (2*a z)-Real.sqrt (2*a v))^2 ≤ (K : ℝ)*|z-v|)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N) :
    Nonempty (CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX
      (fun z => Real.sqrt (2*a z)) b l u T (lower G δ T) (upper G δ T) (fun i _ => x i)) := by
  have hWa (i : Fin (n+1)) : Adapted ℱ (fun t ω => wallPath G δ T i ω t) :=
    fun t => ((continuous_apply i).comp_stronglyMeasurable (walls_adapted G δ T t)).measurable
  exact exists_compact_coordinate_prefix_family XB hXB ℱ hXBa hindX hNull b
    (fun z => Real.sqrt (2*a z)) l u hlu.le L hb hσ scalarLinearYWModulus K
    (fun z hz v hv _ => hN z hz v hv) (fun i _ => x i) (fun _ => stronglyMeasurable_const)
    (lower G δ T) (upper G δ T) (fun i => hWa i.castSucc) (fun i => hWa i.succ) T
    (fun i ω t _ => walls_strictMono G hδ hgap T ω t i.castSucc_lt_succ)
    (fun i ω => by simpa only [lower,wallPath,ContinuousMap.coe_mk,walls_initial] using (hxy i).1)
    (fun i ω => by simpa only [upper,wallPath,ContinuousMap.coe_mk,walls_initial] using (hxy i).2)
    (fun i ω t _ => ⟨(walls_domain G δ T ω t i.castSucc).1,(walls_domain G δ T ω t i.succ).2⟩)

variable {δ : ℝ} {T : ℝ≥0} {x : Fin n → ℝ}
  (S : CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX
    (fun z => Real.sqrt (2*a z)) b l u T (lower G δ T) (upper G δ T) (fun i _ => x i))

/-- Upper equations restricted to the common lower clock retain both
actual Stieltjes regulators and their original Brownian integrals. -/
def upperEquation (i : Fin n) :=
  (S.equation i).restrictPrefix (clock G δ T)
    (Eventually.of_forall (clock_le_horizon G δ T)) (lower G δ T i) (upper G δ T i)
    (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)

/-- Autonomous lower equations on the very same common clock. Both
push measures remain supported at the fixed physical endpoints. -/
def lowerEquation (i : Fin (n+1)) :=
  (G.equation T i).restrictPrefix (clock G δ T)
    (Eventually.of_forall (clock_le_horizon G δ T)) (scalarConstantWall l) (scalarConstantWall u)
    (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)

theorem prefix_interlaces (ω : Ω) (t : ℝ≥0) (ht : t ≤ clock G δ T ω) :
    greaterYInterlaces (fun i => (S.equation i).path t ω) (G.path t ω) := by
  intro i
  have h := S.bounds i ω t
  have htT := ht.trans (clock_le_horizon G δ T ω)
  simpa only [min_eq_left htT,lower,upper,wallPath,ContinuousMap.coe_mk,
    walls_eq_path G δ T ω ht] using h

/-- Both upper pushing measures charge the adjacent moving contacts,
including the closed common stop. No fixed X endpoint is substituted. -/
theorem upper_contacts (i : Fin n) :
    (∀ᵐ ω ∂P, ∀ᵐ t ∂(S.equation i).lowerPush ω |>.measure.restrict (Iic (clock G δ T ω)),
      (S.equation i).path t ω = G.path t ω i.castSucc) ∧
    (∀ᵐ ω ∂P, ∀ᵐ t ∂(S.equation i).upperPush ω |>.measure.restrict (Iic (clock G δ T ω)),
      (S.equation i).path t ω = G.path t ω i.succ) := by
  let Q := upperEquation G S i
  constructor
  · filter_upwards [Q.lower_contact] with ω h
    filter_upwards [h,ae_restrict_mem measurableSet_Iic] with t ht hs
    simpa only [Q,upperEquation,ReflectedPrefixEquation.restrictPrefix,
      ReflectedPrefixEquation.restrictPrefixOfContact,lower,wallPath,ContinuousMap.coe_mk,
      walls_eq_path G δ T ω hs] using ht
  · filter_upwards [Q.upper_contact] with ω h
    filter_upwards [h,ae_restrict_mem measurableSet_Iic] with t ht hs
    simpa only [Q,upperEquation,ReflectedPrefixEquation.restrictPrefix,
      ReflectedPrefixEquation.restrictPrefixOfContact,upper,wallPath,ContinuousMap.coe_mk,
      walls_eq_path G δ T ω hs] using ht

omit S in
theorem lower_physical_contacts (i : Fin (n+1)) :
    (∀ᵐ ω ∂P, ∀ᵐ t ∂(G.equation T i).lowerPush ω |>.measure.restrict (Iic (clock G δ T ω)),
      G.path t ω i = l) ∧
    (∀ᵐ ω ∂P, ∀ᵐ t ∂(G.equation T i).upperPush ω |>.measure.restrict (Iic (clock G δ T ω)),
      G.path t ω i = u) := by
  let Q := lowerEquation G (δ := δ) (T := T) i
  constructor
  · simpa only [Q,lowerEquation,ReflectedPrefixEquation.restrictPrefix,
      ReflectedPrefixEquation.restrictPrefixOfContact,G.equation_path,scalarConstantWall,ContinuousMap.const_apply] using Q.lower_contact
  · simpa only [Q,lowerEquation,ReflectedPrefixEquation.restrictPrefix,
      ReflectedPrefixEquation.restrictPrefixOfContact,G.equation_path,scalarConstantWall,ContinuousMap.const_apply] using Q.upper_contact

end InterlacingDiffusions.Stochastic.GreaterYRegularCompactStage
