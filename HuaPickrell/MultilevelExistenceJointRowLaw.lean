module

public import HuaPickrell.MultilevelExistenceJointComparison

/-! Read the precise initial row law and the interacting Hua–Pickrell
continuous-path law of each original reflected-array projection. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel InterlacingDiffusions.Stochastic
  InterlacingDiffusions.Stochastic.ScalarStartLaw InterlacingDiffusions.Stochastic.ContinuousPathHorizon

namespace HuaPickrell.Multilevel

section Projections

variable {A : ℕ → Type*} [∀ n, MeasurableSpace (A n)]

/-- The product of successive links from row `N` down to row `n`.
At `n = N` this is the identity kernel. -/
def composedAdjacentLink (K : ∀ n, Kernel (A (n+1)) (A n)) (n : ℕ) :
    ∀ N, n ≤ N → Kernel (A N) (A n)
  | 0, hn => by
    obtain rfl := Nat.eq_zero_of_le_zero hn
    exact Kernel.id
  | m+1, hn => if hm : n ≤ m then composedAdjacentLink K n m hm ∘ₖ K m else by
    obtain rfl : n = m+1 := Nat.le_antisymm hn (Nat.succ_le_of_lt (lt_of_not_ge hm))
    exact Kernel.id

/-- Under the full ordered Gibbs product, every row has the initial
marginal obtained by applying the composed adjacent link to the top law. -/
theorem gibbs_marginal_eq_compose {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ∀ n, Time → Ω → A n) (hX : ∀ n t, Measurable (X n t))
    (K : ∀ n, Kernel (A (n+1)) (A n)) [∀ n, IsMarkovKernel (K n)]
    (N : ℕ) (ν : Measure (A N)) [IsProbabilityMeasure ν] (t : Time)
    (hGibbs : μ.map (fun ω => (X N t ω, lowerRowsAt X t N ω)) = ν ⊗ₘ lowerRowsLink K N)
    (n : ℕ) (hn : n ≤ N) :
    μ.map (X n t) = composedAdjacentLink K n N hn ∘ₘ ν := by
  have hTop (j : ℕ) (ρ : Measure (A j)) [IsProbabilityMeasure ρ]
      (h : μ.map (fun ω => (X j t ω, lowerRowsAt X t j ω)) = ρ ⊗ₘ lowerRowsLink K j) :
      μ.map (X j t) = ρ := by
    have hm := congrArg (Measure.map (Prod.fst : A j × LowerRows A j → A j)) h
    rw [Measure.map_map measurable_fst ((hX j t).prodMk (measurable_lowerRowsAt X hX t j))] at hm
    exact hm.trans (Measure.fst_compProd ρ _)
  induction N with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hn
    rw [composedAdjacentLink, Measure.id_comp]
    exact hTop 0 ν hGibbs
  | succ m ih =>
    by_cases hm : n ≤ m
    · let νm := K m ∘ₘ ν
      have hDrop := congrArg (Measure.map (Prod.snd : A (m+1) × LowerRows A (m+1) → _)) hGibbs
      rw [Measure.map_map measurable_snd ((hX (m+1) t).prodMk (measurable_lowerRowsAt X hX t (m+1))),
        map_initial_lowerRows] at hDrop
      rw [composedAdjacentLink, dite_eq_left hm, ← Measure.comp_assoc]
      exact ih νm hDrop hm
    · obtain rfl : n = m+1 := Nat.le_antisymm hn (Nat.succ_le_of_lt (lt_of_not_ge hm))
      rw [composedAdjacentLink, dite_eq_right (Nat.not_succ_le_self m), Measure.id_comp]
      exact hTop (m+1) ν hGibbs

end Projections

section HuaPickrellRows

local notation "whole" => (univ : Set ℝ)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration Time mΩ} {B : ∀ n, Fin (n+1) → Time → Ω → ℝ}
  {hB : ∀ n i, IsBrownianReal (B n i) μ} {hBa : ∀ n i, StronglyAdapted ℱ (B n i)}
  {hind : ∀ n i r t, r ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B n i t ω - B n i r ω) inferInstance) (ℱ r) μ}
  {s : ℂ} {N : ℕ} {z : ∀ n, GTInteriorRow whole n}
  {ξ : ∀ n, Ω → GTInteriorRow whole n} {ν : Measure (GTInteriorRow whole N)} [IsProbabilityMeasure ν]
  {X LP UP : ∀ n, Time → Ω → GTPhysicalRow n}

set_option backward.isDefEq.respectTransparency false in
/-- The original row starts from the top initial law followed by the
composed spectral links, on the actual closed Hua–Pickrell chamber. -/
theorem hp_supplied_rowInitialLaw
    (S : GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      ξ (rowCoefficients s) N a (drift s 1) X LP UP)
    (hξ : ∀ j, Measurable[ℱ 0] (ξ j))
    (hInit : μ.map (fun ω => (ξ N ω, lowerRowsAt (fun n _ => ξ n) 0 N ω)) =
      ν ⊗ₘ lowerRowsLink (fun j => hpLowerLink s (j+1)) N)
    (n : ℕ) (hn : n ≤ N) :
    μ.map (closedObservedRow (z n) (X n) 0) =
      composedAdjacentLink (A := fun j => Chamber (j+1)) OrbitalBoundary.orbitalAdjacent n N hn ∘ₘ
        ν.map (closedRowReadout (N+1)) := by
  let close (j : ℕ) := closedRowReadout (j+1)
  let Y (j : ℕ) (_ : Time) (ω : Ω) := close j (ξ j ω)
  have hξm (j : ℕ) := (hξ j).mono (ℱ.le 0) le_rfl
  have hm (j : ℕ) := measurable_closedRowReadout (j+1)
  have hYm (j : ℕ) (t : Time) : Measurable (Y j t) := (hm j).comp (hξm j)
  let K := OrbitalBoundary.orbitalAdjacent
  let link := fun j => hpLowerLink s (j+1)
  let : ∀ j, IsMarkovKernel (K j) := fun j => (OrbitalBoundary.orbitalAdjacent_isSpectralLink j).1
  have hClosed := map_physical_array_eq_of_row_readouts μ N 0 (fun j _ => ξ j) (fun j _ => hξm j)
    Y close hm (fun _ _ => EventuallyEq.rfl) hInit
  rw [map_gibbs_readouts link K close hm (fun j x => hpLowerLink_toChamber s (j+1) (K j)
      (OrbitalBoundary.orbitalAdjacent_isSpectralLink j) x)] at hClosed
  have hYlaw := gibbs_marginal_eq_compose μ Y hYm K N (ν.map (close N)) 0 hClosed n hn
  have hObs : closedObservedRow (z n) (X n) 0 =ᵐ[μ] Y n 0 := by
    filter_upwards [S.initial n hn] with ω hw
    exact chamberObservation_of_strict_read _ (ξ n ω) hw.symm
  exact (Measure.map_congr hObs).trans hYlaw

/-- Forget the chamber subtype while retaining the whole continuous row. -/
def physicalHPRowPath {n : ℕ} (f : C(Time, Chamber n)) : C(Time, Fin n → ℝ) :=
  (ContinuousMap.mk Subtype.val continuous_subtype_val).comp f

theorem measurable_physicalHPRowPath (n : ℕ) : Measurable (physicalHPRowPath (n := n)) :=
  (ContinuousMap.continuous_postcomp _).measurable

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The entire original continuous row has the mixture of the actual HP
SDE path laws, with the prescribed composed spectral initial marginal. -/
theorem hp_supplied_row_continuousPath_law
    (S : GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      ξ (rowCoefficients s) N a (drift s 1) X LP UP)
    (hξ : ∀ j, Measurable[ℱ 0] (ξ j))
    (hInit : μ.map (fun ω => (ξ N ω, lowerRowsAt (fun n _ => ξ n) 0 N ω)) =
      ν ⊗ₘ lowerRowsLink (fun j => hpLowerLink s (j+1)) N)
    (hLaws : HasHPMultilevelLaws μ s N z ν X (fun j t => (S.adapted j t).mono (ℱ.le t)))
    (n : ℕ) (hn : n ≤ N) :
    ∃ F : Ω → C(Time, GTPhysicalRow n), Measurable F ∧
      (∀ᵐ ω ∂μ, ∀ t, F ω t = X n t ω) ∧
      ∃ Q : Kernel (Chamber (n+1)) C(Time, Chamber (n+1)), IsMarkovKernel Q ∧
        (∀ x, HasMarkovFiniteDimensionalLaws (Q x) (fun t f => f t) (Measure.dirac x)
          (canonicalFiniteFamily s n).transitionFamily) ∧
        μ.map F = (Q ∘ₘ (composedAdjacentLink (A := fun j => Chamber (j+1))
          OrbitalBoundary.orbitalAdjacent n N hn ∘ₘ ν.map (closedRowReadout (N+1)))).map physicalHPRowPath := by
  let P := canonicalFiniteFamily s n
  let W := closedObservedRow (z n) (X n)
  have hW (t : Time) : StronglyMeasurable (W t) :=
    closedObservedRow_stronglyMeasurable (z n) (X n) (fun t => (S.adapted n t).mono (ℱ.le t)) t
  have hP : IsFiniteHPSemigroup.{0} s (n+1) P := canonicalFiniteFamily_isFinite.{0} s n
  obtain ⟨Q, hQ, hQFDD, _⟩ := exists_hp_continuousPath_kernel hP.choose_spec.choose_spec.2.2
  let _ := hQ
  let ρ := μ.map (W 0)
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (hW 0).aemeasurable).mpr inferInstance
  let Qρ := Q ∘ₘ ρ
  let V (t : Time) (f : C(Time, Chamber (n+1))) := f t
  have hV (t : Time) : StronglyMeasurable (V t) := (ContinuousMap.measurable_eval t).stronglyMeasurable
  have hFDD : HasMarkovFiniteDimensionalLaws Qρ V ρ P.transitionFamily := by
    have h := hasMarkovFiniteDimensionalLaws_initialMixture ρ Q Kernel.id V
      ContinuousMap.measurable_eval P.transitionFamily
      (Eventually.of_forall fun x => by simpa only [Kernel.id_apply] using hQFDD x)
    simpa only [Measure.id_comp] using h
  have hQρ := hasNaturalMarkovProperty_of_markovFDD Qρ ρ P.transitionFamily V hV hFDD
  obtain ⟨F, hF, hRead⟩ := exists_measurable_continuousPath μ (z n).val (X n)
    (fun t => ((S.adapted n t).mono (ℱ.le t)).measurable) (S.continuous n hn)
  have hEq (t : Time) : (fun ω => (W t ω).val) =ᵐ[μ] (fun ω => F ω t) := by
    filter_upwards [hLaws.all_rows_strict, hRead] with ω hStrict hr
    rw [hr t]
    exact observationIn_coe_of_mem (closedRowReadout (n+1) (z n)) id _ (hStrict n hn t).monotone
  refine ⟨F, hF, hRead, Q, hQ, hQFDD, ?_⟩
  have hPath := map_continuousPath_eq_of_common_natural_markov (Function.Embedding.refl Time)
    μ Qρ F physicalHPRowPath hF (measurable_physicalHPRowPath (n+1)) W hW V hV Subtype.val
    measurable_subtype_coe hEq (fun _ => EventuallyEq.rfl) hFDD.initial.symm P.transitionFamily
    (hLaws.natural_markov n hn) hQρ
  change μ.map F = (Q ∘ₘ ρ).map physicalHPRowPath at hPath
  rw [← hp_supplied_rowInitialLaw (z := z) S hξ hInit n hn]
  exact hPath

end HuaPickrellRows

end HuaPickrell.Multilevel
