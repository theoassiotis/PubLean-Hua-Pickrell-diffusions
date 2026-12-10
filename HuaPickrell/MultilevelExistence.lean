module

public import HuaPickrell.MultilevelExistenceJointConstruction

/-! Gibbs-initialized Hua–Pickrell arrays on the supplied completed basis.
The construction uses the original supported-regulator equations. -/

@[expose] public section

noncomputable section

open Filter Function Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel InterlacingDiffusions.Stochastic
  InterlacingDiffusions.Stochastic.ScalarStartLaw InterlacingDiffusions.Stochastic.ContinuousPathHorizon

namespace HuaPickrell.Multilevel

local notation "whole" => (univ : Set ℝ)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration Time mΩ} {B : ∀ n, Fin (n + 1) → Time → Ω → ℝ}
  {hB : ∀ n i, IsBrownianReal (B n i) μ} {hBa : ∀ n i, StronglyAdapted ℱ (B n i)}
  {hind : ∀ n i r t, r ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B n i t ω - B n i r ω) inferInstance) (ℱ r) μ}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2900000 in
/-- Construct the actual array, including its adjacent posteriors and its
original regulators, on the supplied independent Brownian basis. -/
theorem exists_hp_reflected_reference (s : ℂ) (N : ℕ)
    (z : ∀ n, GTInteriorRow whole n) (ξ : ∀ n, Ω → GTInteriorRow whole n)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A)
    (hξ : ∀ n, Measurable[ℱ 0] (ξ n))
    (ν : Measure (GTInteriorRow whole N)) [IsProbabilityMeasure ν]
    (hInit : μ.map (fun ω => (ξ N ω, lowerRowsAt (fun n _ => ξ n) 0 N ω)) =
      ν ⊗ₘ lowerRowsLink (fun j => hpLowerLink s (j + 1)) N)
    (hDriverInd : iIndepFun (fun (i : Σ j : Fin (N+1), Fin (j.val+1)) ω t => B i.1.val i.2 t ω) μ)
    (hInitialDrivers : IndepFun (fun ω => (ξ N ω, lowerRowsAt (fun n _ => ξ n) 0 N ω))
      (fun ω (i : Σ j : Fin (N+1), Fin (j.val+1)) t => B i.1.val i.2 t ω) μ) :
    ∃ (noise : ∀ n, Ω → GTPhysicalPath n) (X : GTReferenceFamily μ ℱ),
      GTReferenceThrough (B := B) (hB := hB) (hBa := hBa) (hind := hind)
        z isOpen_univ (hpPhysicalTransitions s) (fun n => hpLowerLink s (n + 1))
        ξ noise (rowCoefficients s) N N X ∧
      GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind)
        ξ (rowCoefficients s) N a (drift s 1) X.raw X.lowerPush X.upperPush := by
  obtain ⟨noise, X, hRef, S, _⟩ := exists_hp_reflected_reference_with_joint
    (hB := hB) (hBa := hBa) (hind := hind) s N z ξ hNull hξ ν hInit hDriverInd hInitialDrivers
  exact ⟨noise, X, hRef, S⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Read the already constructed reference directly, including the top row,
without constructing a second array for comparison. -/
theorem hp_laws_of_reflected_reference (s : ℂ) (N : ℕ)
    (z : ∀ n, GTInteriorRow whole n) (ξ : ∀ n, Ω → GTInteriorRow whole n)
    (ν : Measure (GTInteriorRow whole N)) [IsProbabilityMeasure ν]
    (hInit : μ.map (fun ω => (ξ N ω, lowerRowsAt (fun n _ => ξ n) 0 N ω)) =
      ν ⊗ₘ lowerRowsLink (fun j => hpLowerLink s (j + 1)) N)
    (hDriverInd : iIndepFun (fun (i : Σ j : Fin (N+1), Fin (j.val+1)) ω t => B i.1.val i.2 t ω) μ)
    (hInitialDrivers : IndepFun (fun ω => (ξ N ω, lowerRowsAt (fun n _ => ξ n) 0 N ω))
      (fun ω (i : Σ j : Fin (N+1), Fin (j.val+1)) t => B i.1.val i.2 t ω) μ)
    {noise : ∀ n, Ω → GTPhysicalPath n} {X : GTReferenceFamily μ ℱ}
    (H : GTReferenceThrough (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z isOpen_univ (hpPhysicalTransitions s) (fun n => hpLowerLink s (n + 1))
      ξ noise (rowCoefficients s) N N X) :
    HasHPMultilevelLaws μ s N z ν X.raw (fun n t => ((X n).adapted t).mono (ℱ.le t)) := by
  let K := hpPhysicalTransitions s
  let link := fun n => hpLowerLink s (n + 1)
  let hX : ∀ n t, StronglyMeasurable (X.raw n t) := fun n t => ((X n).adapted t).mono (ℱ.le t)
  have hRead (n : ℕ) (hn : n ≤ N) (t : Time) :
      ∀ᵐ ω ∂μ, (gtObserve z X.raw n t ω).val = X.raw n t ω :=
    ((H.row n hn).at_time t).mono fun _ h => observationIn_coe_of_mem (z n) id _ h
  have hGibbs := GTReferenceThrough.fixedTime_law z isOpen_univ K link ξ noise (rowCoefficients s) N
    H ν hInit hDriverInd hInitialDrivers
  have hLaw : GTProposition31Conclusion (μ := μ) z K link N ν X.raw hX := by
    refine ⟨?_, hRead, ?_, hGibbs, ?_⟩
    · exact ae_gtFirstBarrierCollisionTime_eq_top X.raw N (fun n => (X n.val).continuous)
        (fun n => ((H.row n.val n.property.2.le).barrier n.property.2).mono fun _ h t => (h t).1)
    · intro n hn
      exact physical_markov_of_typed_observation μ (X.raw n) (hX n) (observationIn (z n) id)
        (measurable_observationIn (isOpen_interiorStrictChamber isOpen_univ (n+1)).measurableSet
          (z n) measurable_id) Subtype.val measurable_subtype_coe _ (hRead n hn) (K n) (H.row n hn).markov
    · intro t
      exact map_physical_array_eq_of_row_readouts μ N t (gtObserve z X.raw)
        (fun n r => (X.observe_stronglyMeasurable isOpen_univ z n r).measurable)
        X.raw (fun _ => Subtype.val) (fun _ => measurable_subtype_coe) (fun n hn => hRead n hn t) (hGibbs t)
  exact hp_laws_of_source_conclusion μ s N z ν X.raw hX hLaw (fun n _ => (X n).continuous)

/-- For every finite depth, a Gibbs-initialized array of original reflection
equations exists on the supplied basis and has the Hua–Pickrell laws. -/
theorem exists_hp_reflected_array (s : ℂ) (N : ℕ)
    (z : ∀ n, GTInteriorRow whole n) (ξ : ∀ n, Ω → GTInteriorRow whole n)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A)
    (hξ : ∀ n, Measurable[ℱ 0] (ξ n))
    (ν : Measure (GTInteriorRow whole N)) [IsProbabilityMeasure ν]
    (hInit : μ.map (fun ω => (ξ N ω, lowerRowsAt (fun n _ => ξ n) 0 N ω)) =
      ν ⊗ₘ lowerRowsLink (fun j => hpLowerLink s (j + 1)) N)
    (hDriverInd : iIndepFun (fun (i : Σ j : Fin (N+1), Fin (j.val+1)) ω t => B i.1.val i.2 t ω) μ)
    (hInitialDrivers : IndepFun (fun ω => (ξ N ω, lowerRowsAt (fun n _ => ξ n) 0 N ω))
      (fun ω (i : Σ j : Fin (N+1), Fin (j.val+1)) t => B i.1.val i.2 t ω) μ) :
    ∃ X : GTReferenceFamily μ ℱ,
      GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind)
        ξ (rowCoefficients s) N a (drift s 1) X.raw X.lowerPush X.upperPush ∧
      HasHPMultilevelLaws μ s N z ν X.raw (fun n t => ((X n).adapted t).mono (ℱ.le t)) := by
  obtain ⟨_, X, H, S⟩ := exists_hp_reflected_reference (hB := hB) (hBa := hBa) (hind := hind)
    s N z ξ hNull hξ ν hInit hDriverInd hInitialDrivers
  exact ⟨X, S, hp_laws_of_reflected_reference s N z ξ ν hInit hDriverInd hInitialDrivers H⟩

end HuaPickrell.Multilevel
