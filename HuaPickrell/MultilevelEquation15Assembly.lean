module

public import HuaPickrell.MultilevelEquation15
public import HuaPickrell.MultilevelEquationReadout
public import HuaPickrell.MultilevelExistenceJointComparison
public import HuaPickrell.MultilevelContactTransportOriginal

/-! Identification of the original reflected array with the contact
local times in the paper, and the row and Gibbs conclusions of §6.1. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel InterlacingDiffusions.Stochastic
  InterlacingDiffusions.Stochastic.ScalarStartLaw
open LaguerreGeneral.Internal

namespace HuaPickrell.Multilevel

local notation "whole" => (univ : Set ℝ)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration Time mΩ} {B : ∀ n, Fin (n+1) → Time → Ω → ℝ}
  {hB : ∀ n i, IsBrownianReal (B n i) μ} {hBa : ∀ n i, StronglyAdapted ℱ (B n i)}
  {hind : ∀ n i r t, r ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B n i t ω - B n i r ω) inferInstance) (ℱ r) μ}
  {s : ℂ} {N : ℕ} {z : ∀ n, GTInteriorRow whole n}
  {ξ : ∀ n, Ω → GTInteriorRow whole n} {noise : ∀ n, Ω → GTPhysicalPath n}
  {X : GTReferenceFamily μ ℱ}

/-- The actual constructed array has right and left one-sided local times
on the respective physical faces, keeping the original pushes. -/
theorem hp_reference_contact_localTimes
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A)
    (hξ : ∀ n, Measurable[ℱ 0] (ξ n))
    (H : GTReferenceThrough (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z isOpen_univ (hpPhysicalTransitions s) (fun n => hpLowerLink s (n+1))
      ξ noise (rowCoefficients s) N N X)
    (S : GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      ξ (rowCoefficients s) N a (drift s 1) X.raw X.lowerPush X.upperPush)
    (hPairs : ∀ n < N, HasHPAdjacentReferenceLaw (hB := hB) (hBa := hBa) (hind := hind)
      hNull s n (ξ (n+1)) (X n) (X (n+1))) :
    HasHPContactLocalTimes μ N X.raw X.lowerPush X.upperPush := by
  refine ⟨supplied_bottom_pushes_zero S (hp_reference_barrier_clock_eq_top H),
    fun n hn i lower hw => hp_reference_push_zero_of_absent_wall H n hn i lower hw, ?_⟩
  intro n hn i k lower hw T
  obtain ⟨E, F, G, z₀, ⟨A⟩⟩ := hPairs n hn
  let _ : IsProbabilityMeasure (μ.map (ξ (n+1))) :=
    (Measure.isProbabilityMeasure_map_iff ((hξ (n+1)).mono (ℱ.le 0) le_rfl).aemeasurable).mpr inferInstance
  exact hpAdjacentRightOccupation_tendsto hNull F G A T i k lower hw

/-- Equation (15) on the original Brownian basis. The normalized contact
processes are independently characterized by their literal one-sided
occupation windows, and the displayed factor is one half on each face. -/
def HasHPEquation15 (s : ℂ) (N : ℕ) (Y LP UP : ∀ n, Time → Ω → GTPhysicalRow n) : Prop :=
  HasHPContactLocalTimes μ N Y LP UP ∧
  let K (n : ℕ) (i : Fin (n+1)) (t : Time) (ω : Ω) := sigma (Y n t ω i)
  ∃ (hKa : ∀ n i, StronglyAdapted ℱ (K n i))
    (hKc : ∀ n, n ≤ N → ∀ i, ∀ᵐ ω ∂μ, Continuous (fun t => K n i t ω)),
    ∀ᵐ ω ∂μ, ∀ n (hn : n ≤ N) i t,
      Y n t ω i = Y n 0 ω i +
        continuousLocalIto (hB n i) ℱ (hBa n i) (hind n i) (K n i) (hKa n i) (hKc n hn i) t ω +
        (∫ r in Ioc (0 : ℝ) (t : ℝ), drift s (n+1) (Y n r.toNNReal ω i)) +
        (1/2 : ℝ) * (2 * LP n t ω i) - (1/2 : ℝ) * (2 * UP n t ω i)

/-- Replace the original named pushes with half their actual contact local
 times in the same global equation. -/
theorem hp_equation15_of_contact_localTimes {Y LP UP : ∀ n, Time → Ω → GTPhysicalRow n}
    (S : GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      ξ (rowCoefficients s) N a (drift s 1) Y LP UP)
    (hClock : ∀ᵐ ω ∂μ, gtFirstBarrierCollisionTime Y N ω = ⊤)
    (hContact : HasHPContactLocalTimes μ N Y LP UP) :
    HasHPEquation15 (hB := hB) (hBa := hBa) (hind := hind) s N Y LP UP := by
  obtain ⟨hKa, hKc, hEq⟩ := hp_supplied_original_equations S hClock
  refine ⟨hContact, hKa, hKc, ?_⟩
  filter_upwards [hEq] with ω he n hn i t
  have eq := he.2 n hn i t
  linarith only [eq]

variable (s N z ξ)

include z in
/-- Every supplied Gibbs array has the contact local times of (15) on its
original basis. Same-basis comparison identifies both named pushes. -/
theorem hp_supplied_array_contact_localTimes
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A)
    (hξ : ∀ n, Measurable[ℱ 0] (ξ n))
    (ν : Measure (GTInteriorRow whole N)) [IsProbabilityMeasure ν]
    (hInit : μ.map (fun ω => (ξ N ω, lowerRowsAt (fun n _ => ξ n) 0 N ω)) =
      ν ⊗ₘ lowerRowsLink (fun j => hpLowerLink s (j+1)) N)
    (hDriverInd : iIndepFun (fun (i : HPArrayDriverIndex N) ω t => B i.1.val i.2 t ω) μ)
    (hInitialDrivers : IndepFun (fun ω => (ξ N ω, lowerRowsAt (fun n _ => ξ n) 0 N ω))
      (fun ω (i : HPArrayDriverIndex N) t => B i.1.val i.2 t ω) μ)
    (Y LP UP : ∀ n, Time → Ω → GTPhysicalRow n)
    (S : GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      ξ (rowCoefficients s) N a (drift s 1) Y LP UP) :
    (∀ᵐ ω ∂μ, gtFirstBarrierCollisionTime Y N ω = ⊤) ∧ HasHPContactLocalTimes μ N Y LP UP := by
  obtain ⟨noise, X, H, R, hPairs⟩ := exists_hp_reflected_reference_with_joint
    (hB := hB) (hBa := hBa) (hind := hind) s N z ξ hNull hξ ν hInit hDriverInd hInitialDrivers
  have hEq := hp_supplied_agrees_with_reflected_reference hNull H R S
  exact ⟨hEq.mono fun _ he => he.1, (hp_reference_contact_localTimes hNull hξ H R hPairs).congr
    (hEq.mono fun _ he t n hn => ⟨(he.2 t n hn).1.symm, (he.2 t n hn).2.1.symm, (he.2 t n hn).2.2.symm⟩)⟩

/-- On the supplied original basis, the Gibbs-initialized reflected
system has the contact local times of (15) and the laws of Proposition 6.1. -/
theorem exists_hp_reflected_equation15
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A)
    (hξ : ∀ n, Measurable[ℱ 0] (ξ n))
    (ν : Measure (GTInteriorRow whole N)) [IsProbabilityMeasure ν]
    (hInit : μ.map (fun ω => (ξ N ω, lowerRowsAt (fun n _ => ξ n) 0 N ω)) =
      ν ⊗ₘ lowerRowsLink (fun j => hpLowerLink s (j+1)) N)
    (hDriverInd : iIndepFun (fun (i : HPArrayDriverIndex N) ω t => B i.1.val i.2 t ω) μ)
    (hInitialDrivers : IndepFun (fun ω => (ξ N ω, lowerRowsAt (fun n _ => ξ n) 0 N ω))
      (fun ω (i : HPArrayDriverIndex N) t => B i.1.val i.2 t ω) μ) :
    ∃ Y : GTReferenceFamily μ ℱ,
      GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind)
        ξ (rowCoefficients s) N a (drift s 1) Y.raw Y.lowerPush Y.upperPush ∧
      HasHPEquation15 (hB := hB) (hBa := hBa) (hind := hind) s N Y.raw Y.lowerPush Y.upperPush ∧
      HasHPMultilevelLaws μ s N z ν Y.raw (fun n t => ((Y n).adapted t).mono (ℱ.le t)) := by
  obtain ⟨noise, Y, H, S, hPairs⟩ := exists_hp_reflected_reference_with_joint
    (hB := hB) (hBa := hBa) (hind := hind) s N z ξ hNull hξ ν hInit hDriverInd hInitialDrivers
  exact ⟨Y, S, hp_equation15_of_contact_localTimes S (hp_reference_barrier_clock_eq_top H)
    (hp_reference_contact_localTimes hNull hξ H S hPairs),
    hp_laws_of_reflected_reference s N z ξ ν hInit hDriverInd hInitialDrivers H⟩

/-- From an arbitrary strict top-row law, construct the entire finite
Gibbs array solving (15) and carrying the laws of Proposition 6.1. -/
theorem exists_hp_reflected_equation15_from_top_law (s : ℂ) (N : ℕ)
    (ν : Measure (GTInteriorRow (univ : Set ℝ) N)) [IsProbabilityMeasure ν] :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ)
      (hμ : @IsProbabilityMeasure Ω mΩ μ),
    letI : MeasurableSpace Ω := mΩ
    letI : IsProbabilityMeasure μ := hμ
    ∃ (ℱ : Filtration Time mΩ) (B : ∀ n, Fin (n + 1) → Time → Ω → ℝ)
      (hB : ∀ n i, IsBrownianReal (B n i) μ) (hBa : ∀ n i, StronglyAdapted ℱ (B n i))
      (hind : ∀ n i r t, r ≤ t →
        Indep (MeasurableSpace.comap (fun ω => B n i t ω - B n i r ω) inferInstance) (ℱ r) μ)
      (ξ : ∀ n, Ω → GTInteriorRow (univ : Set ℝ) n) (z : ∀ n, GTInteriorRow (univ : Set ℝ) n) (X : GTReferenceFamily μ ℱ),
      (∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A) ∧
      (∀ n, Measurable[ℱ 0] (ξ n)) ∧
      (μ.map (fun ω => (ξ N ω, lowerRowsAt (fun n _ => ξ n) 0 N ω)) =
        ν ⊗ₘ lowerRowsLink (fun j => hpLowerLink s (j + 1)) N) ∧
      iIndepFun (fun (i : HPArrayDriverIndex N) ω t => B i.1.val i.2 t ω) μ ∧
      IndepFun (fun ω => (ξ N ω, lowerRowsAt (fun n _ => ξ n) 0 N ω))
        (fun ω (i : HPArrayDriverIndex N) t => B i.1.val i.2 t ω) μ ∧
      GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind)
        ξ (rowCoefficients s) N a (drift s 1) X.raw X.lowerPush X.upperPush ∧
      HasHPEquation15 (hB := hB) (hBa := hBa) (hind := hind) s N X.raw X.lowerPush X.upperPush ∧
      HasHPMultilevelLaws μ s N z ν X.raw (fun n t => ((X n).adapted t).mono (ℱ.le t)) := by
  obtain ⟨Ω, mΩ, μ, hμ, ℱ, B, hB, hBa, hind, ξ, z, X, hNull, hξ, hInit, hInd, hInitialInd, S, hLaw⟩ :=
    exists_hp_reflected_array_from_top_law s N ν
  let _ : MeasurableSpace Ω := mΩ
  let _ : IsProbabilityMeasure μ := hμ
  obtain ⟨hClock, hContact⟩ := hp_supplied_array_contact_localTimes
    (hB := hB) (hBa := hBa) (hind := hind) s N z ξ hNull hξ ν hInit hInd hInitialInd
      X.raw X.lowerPush X.upperPush S
  exact ⟨Ω, mΩ, μ, hμ, ℱ, B, hB, hBa, hind, ξ, z, X, hNull, hξ, hInit, hInd, hInitialInd, S,
    hp_equation15_of_contact_localTimes S hClock hContact, hLaw⟩

end HuaPickrell.Multilevel
