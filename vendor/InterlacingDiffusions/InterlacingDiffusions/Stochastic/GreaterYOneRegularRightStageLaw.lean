module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageCutoff

/-! Actual observed and collision-killed laws on the original stage basis. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage.StageConstruction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {I : Set ℝ} {wall : ℝ}
  {y : Fin (n+1) → ℝ} {G : LowerRow ℱ n I wall (fun _ => y)}
  {E : ScalarOneWallExhaustion I false wall} {x : Fin n → ℝ}
  {a b : ℝ → ℝ} {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (C : StageConstruction (a := a) (b := b) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G E x)

local notation "κ" => (fun j => clock G (C.delta j) (E.cutoff j) (scalarInteriorHorizon j))
local notation "X" => path G E C.delta x C.prefixes
local notation "LP" => lowerPush G E C.delta x C.prefixes
local notation "UP" => upperPush G E C.delta x C.prefixes

local notation "Idx" => (Fin n ⊕ Fin (n+1))

theorem rawState_eq_state : ∀ᵐ ω ∂P, ∀ j t, t ≤ κ j ω → rawState C j t ω = state C t ω := by
  filter_upwards [C.patch] with ω hp j t ht
  funext i
  cases i with
  | inl i => exact (hp j t ht i).1
  | inr i => rfl

theorem measurableSet_survives
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N) (T : ℝ≥0) :
    MeasurableSet[ℱ T] {ω | (T : WithTop ℝ≥0) < G.collisionTime ω} := by
  have hs := ScalarStartLaw.reflectedFirstCollisionTime_isStoppingTime G.path G.adapted
    (Eventually.of_forall G.continuous) hNull T
  convert hs.compl using 1
  ext ω
  change (T : WithTop ℝ≥0) < G.collisionTime ω ↔ ¬ G.collisionTime ω ≤ (T : WithTop ℝ≥0)
  exact lt_iff_not_ge

/-- The original observed killed subprobability measure, restricted to an
earlier event. No mass is removed at the reflecting physical endpoint. -/
def killedLawOn (A : Set Ω) (T : ℝ≥0) : Measure (Idx → ℝ) :=
  ((P.restrict A).restrict {ω | (T : WithTop ℝ≥0) < G.collisionTime ω}).map (state C T)

instance killedLawOn_isFinite (A : Set Ω) (T : ℝ≥0) : IsFiniteMeasure (killedLawOn C A T) := by
  unfold killedLawOn
  infer_instance

theorem killedLawOn_apply_univ_le_one (A : Set Ω) (T : ℝ≥0) : killedLawOn C A T univ ≤ 1 := by
  have hm := ((state_adapted C T).mono (ℱ.le T)).measurable
  rw [killedLawOn,Measure.map_apply hm MeasurableSet.univ,preimage_univ]
  exact (Measure.restrict_le_self _).trans ((Measure.restrict_le_self _).trans (measure_univ : P univ=1).le)

theorem killedLawOn_univ_zero : killedLawOn C univ 0 = Measure.dirac (Sum.elim x y) := by
  have hz (ω : Ω) : (0 : WithTop ℝ≥0) < G.collisionTime ω :=
    bot_le.trans_lt (C.clock_strict_before_collision 0 ω)
  have hs : {ω : Ω | ((0 : ℝ≥0) : WithTop ℝ≥0) < G.collisionTime ω} = univ := by
    apply eq_univ_of_forall
    intro ω
    simpa only [mem_ofPred_eq,WithTop.coe_zero] using hz ω
  have he : state C 0 = fun _ => Sum.elim x y := funext (state_initial C)
  simp only [killedLawOn,hs,Measure.restrict_univ,he,Measure.map_const,measure_univ,one_smul]

theorem integral_killedLawOn
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    (A : Set Ω) (T : ℝ≥0) (f : (Idx → ℝ) → ℝ) (hf : StronglyMeasurable f) :
    (∫ z, f z ∂killedLawOn C A T) = ∫ ω in A, killedTest C (fun _ => f) T ω ∂P := by
  have hm : MeasurableSet {ω | (T : WithTop ℝ≥0) < G.collisionTime ω} :=
    ℱ.le T _ (measurableSet_survives (G := G) hNull T)
  have hM := ((state_adapted C T).mono (ℱ.le T)).measurable
  rw [killedLawOn,integral_map hM.aemeasurable hf.aestronglyMeasurable,← integral_indicator hm]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by
    by_cases h : (T : WithTop ℝ≥0) < G.collisionTime ω
    · rw [indicator_of_mem (show ω ∈ {ω | (T : WithTop ℝ≥0) < G.collisionTime ω} from h)]
      simp only [killedTest,ite_eq_left h]
    · rw [indicator_of_notMem (show ω ∉ {ω | (T : WithTop ℝ≥0) < G.collisionTime ω} from h)]
      simp only [killedTest,ite_eq_right h]

end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage.StageConstruction
