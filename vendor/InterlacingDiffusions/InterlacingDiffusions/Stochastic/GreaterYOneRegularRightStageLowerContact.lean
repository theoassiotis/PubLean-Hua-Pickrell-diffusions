module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageData
public import InterlacingDiffusions.Stochastic.ScalarOneWallAtomlessness

/-! Fixed positive-time interior support of the actual autonomous lower
row. Physical right reflection is retained and no wall atom is introduced. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a d : ℝ → ℝ} {I : Set ℝ} {wall : ℝ}
  {E : ScalarOneWallExhaustion I false wall} {y : Ω → Fin (n+1) → ℝ}
  (F : ∀ i, ScalarOneWallFamily P (B i) (hB i) ℱ (hBa i) (hind i)
    (fun z => Real.sqrt (2*a z)) d E (fun ω => y ω i))
  (G : LowerRow ℱ n I wall y)
  (hmatch : ∀ᵐ ω ∂P, ∀ t i, G.path t ω i = (F i).path t ω)
  (R : ScalarDiffusionRegularOn a d I) (D : ScalarRegularEndpointLimits a d I wall)

include hmatch R D in
/-- At a positive deterministic observation, a conservative actual lower
row lies in the physical open interval. The proof uses scalar path
atomlessness and simultaneous path equality, independently of any block law. -/
theorem ae_lower_interior_at_positive
    (hTop : ∀ i, ∀ᵐ ω ∂P, (F i).lifetime ω = ⊤)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, ∀ i, G.path t ω i ∈ I := by
  apply ae_all_iff.mpr
  intro i
  have hAtom := (F i).fixedTime_singleton_zero_before_lifetime_of_bcPlus R D ht wall
  have hMeas : Measurable ((F i).path t) := ((F i).path_adapted t).mono (ℱ.le t) |>.measurable
  rw [Measure.map_apply hMeas (measurableSet_singleton _),
    Measure.restrict_apply (hMeas (measurableSet_singleton _))] at hAtom
  have hNo : ∀ᵐ ω ∂P, ¬ ((F i).path t ω = wall ∧ (t : WithTop ℝ≥0) < (F i).lifetime ω) :=
    ae_iff.mpr (by simpa [Set.preimage,Set.inter_def] using hAtom)
  filter_upwards [hNo,hTop i,hmatch] with ω hNo hLife hm
  have hNe : G.path t ω i ≠ wall := by
    intro he
    apply hNo
    refine ⟨(hm t i).symm.trans he,?_⟩
    rw [hLife]
    exact WithTop.coe_lt_top t
  exact (mem_insert_iff.mp (G.domain ω t i)).resolve_left hNe

end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage
