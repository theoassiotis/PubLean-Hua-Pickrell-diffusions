module

public import HuaPickrell.MultilevelExistenceJointConstruction
public import InterlacingDiffusions.Stochastic.NonregularPhysicalEdgePush

/-! The absent outer walls in (15) have zero original push. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel InterlacingDiffusions.Stochastic
  InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace HuaPickrell.Multilevel

local notation "whole" => (univ : Set ℝ)

section Prefix

variable {Ω ι κ : Type*} [Preorder κ] {mΩ : MeasurableSpace Ω}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration Time mΩ}
  {B : ι → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) μ}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) μ}
  {σ b : ℝ → ℝ} {w : InterlacingWallIndices ι κ}
  {X LP UP : Time → Ω → ι → ℝ} {Y : Time → Ω → κ → ℝ} {q : Ω → Time}

/-- A missing moving wall with no physical endpoint has no Stieltjes mass. -/
theorem originalRowPrefix_push_zero_of_absent_wall
    (S : MultilevelOriginalRowPrefix μ B hB ℱ hBa hind σ b w none none X Y LP UP q)
    (i : ι) (lower : Bool) (hw : (if lower then w.lower i else w.upper i) = none) :
    ∀ᵐ ω ∂μ, ∀ t ≤ q ω, (if lower then LP t ω i else UP t ω i) = 0 := by
  cases lower
  · simp only [Bool.false_eq_true, ite_false] at hw ⊢
    filter_upwards [(S.equation i).upper_zero, S.upper_contact i, S.readout] with ω hz hSupp hRead t ht
    have hVoid : ∀ᵐ _ ∂((S.equation i).upperPush ω).measure.restrict (Iic (q ω)), False :=
      hSupp.mono fun _ he => by simp [MultilevelRowContact, hw] at he
    exact (hRead t ht i).2.2.symm.trans (stieltjes_eq_zero_of_no_contact _ hz ht hVoid)
  · simp only [ite_true] at hw ⊢
    filter_upwards [(S.equation i).lower_zero, S.lower_contact i, S.readout] with ω hz hSupp hRead t ht
    have hVoid : ∀ᵐ _ ∂((S.equation i).lowerPush ω).measure.restrict (Iic (q ω)), False :=
      hSupp.mono fun _ he => by simp [MultilevelRowContact, hw] at he
    exact (hRead t ht i).2.1.symm.trans (stieltjes_eq_zero_of_no_contact _ hz ht hVoid)

end Prefix

section Reference

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration Time mΩ} {B : ∀ n, Fin (n+1) → Time → Ω → ℝ}
  {hB : ∀ n i, IsBrownianReal (B n i) μ} {hBa : ∀ n i, StronglyAdapted ℱ (B n i)}
  {hind : ∀ n i r t, r ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B n i t ω - B n i r ω) inferInstance) (ℱ r) μ}
  {s : ℂ} {N : ℕ} {z : ∀ n, GTInteriorRow whole n}
  {ξ : ∀ n, Ω → GTInteriorRow whole n} {noise : ∀ n, Ω → GTPhysicalPath n}
  {X : GTReferenceFamily μ ℱ}

/-- Every original barrier row of the constructed reference stays live. -/
theorem hp_reference_barrier_clock_eq_top
    (H : GTReferenceThrough (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z isOpen_univ (hpPhysicalTransitions s) (fun n => hpLowerLink s (n+1))
      ξ noise (rowCoefficients s) N N X) :
    ∀ᵐ ω ∂μ, gtFirstBarrierCollisionTime X.raw N ω = ⊤ :=
  ae_gtFirstBarrierCollisionTime_eq_top X.raw N (fun n => (X n.val).continuous)
    (fun n => ((H.row n.val n.property.2.le).barrier n.property.2).mono fun _ h t => (h t).1)

set_option backward.isDefEq.respectTransparency false in
/-- The original constructed array has zero exterior pushes simultaneously
at all times, with the same regulator processes as in its equations. -/
theorem hp_reference_push_zero_of_absent_wall
    (H : GTReferenceThrough (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z isOpen_univ (hpPhysicalTransitions s) (fun n => hpLowerLink s (n+1))
      ξ noise (rowCoefficients s) N N X)
    (n : ℕ) (hn : n < N) (i : Fin (n+2)) (lower : Bool)
    (hw : (if lower then (InterlacingWallIndices.unequal (n+1)).lower i
      else (InterlacingWallIndices.unequal (n+1)).upper i) = none) :
    ∀ᵐ ω ∂μ, ∀ t,
      (if lower then (X (n+1)).lowerPush t ω i else (X (n+1)).upperPush t ω i) = 0 := by
  have hFinite (j : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ (j : Time),
      (if lower then (X (n+1)).lowerPush t ω i else (X (n+1)).upperPush t ω i) = 0 := by
    obtain ⟨S⟩ := H.equation n hn (j : Time)
    exact originalRowPrefix_push_zero_of_absent_wall S i lower hw
  filter_upwards [ae_all_iff.mpr hFinite] with ω hω t
  obtain ⟨j, hj⟩ := exists_nat_ge t
  exact hω j t hj

/-- The bottom scalar row has no original pushes at any time. -/
theorem supplied_bottom_pushes_zero
    {a₀ b₀ : ℝ → ℝ} {C : ℕ → MultilevelUpperCoefficients}
    {Y LP UP : ∀ n, Time → Ω → GTPhysicalRow n}
    (S : GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind) ξ C N a₀ b₀ Y LP UP)
    (hClock : ∀ᵐ ω ∂μ, gtFirstBarrierCollisionTime Y N ω = ⊤) :
    ∀ᵐ ω ∂μ, ∀ t, LP 0 t ω = 0 ∧ UP 0 t ω = 0 := by
  have hFinite (j : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ (j : Time), LP 0 t ω = 0 ∧ UP 0 t ω = 0 := by
    obtain ⟨P⟩ := S.bottom_equation (fun _ => (j : Time)) (isStoppingTime_const ℱ (j : Time))
      ⟨(j : Time), fun _ => le_rfl⟩ (hClock.mono fun _ h => h ▸ WithTop.coe_lt_top (j : Time))
    exact P.zero_pushes
  filter_upwards [ae_all_iff.mpr hFinite] with ω hω t
  obtain ⟨j, hj⟩ := exists_nat_ge t
  exact hω j t hj

end Reference

end HuaPickrell.Multilevel
