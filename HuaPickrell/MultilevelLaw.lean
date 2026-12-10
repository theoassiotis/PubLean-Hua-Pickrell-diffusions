module

public import HuaPickrell.CheckpointTheorems
public import HuaPickrell.MultilevelGibbsLawSource
public import HuaPickrell.MultilevelSourceData
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSingleRowNonregular
import Mathlib.Tactic

                                                                                
                                                                         
                                                                                

@[expose] public section

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel InterlacingDiffusions.Stochastic
  InterlacingDiffusions.Stochastic.ScalarStartLaw InterlacingDiffusions.Stochastic.ContinuousPathHorizon

namespace HuaPickrell.Multilevel

local notation "whole" => (univ : Set ℝ)

/-- The fixed-time law and natural-filtration law of an actual supplied array.
`N` is the top index, so the source depth is `N+1`. -/
structure HasHPMultilevelLaws {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : ℂ) (N : ℕ)
    (z : ∀ n, GTInteriorRow whole n) (ν : Measure (GTInteriorRow whole N))
    (X : ∀ n, Time → Ω → GTPhysicalRow n) (hX : ∀ n t, StronglyMeasurable (X n t)) : Prop where
  all_rows_strict : ∀ᵐ ω ∂μ, ∀ n ≤ N, ∀ t, StrictMono (X n t ω)
  natural_markov : ∀ n ≤ N,
    HasNaturalMarkovProperty μ (closedObservedRow (z n) (X n))
      (closedObservedRow_stronglyMeasurable (z n) (X n) (hX n))
      (canonicalFiniteFamily s n).transitionFamily
  physical_gibbs : ∀ t,
    μ.map (fun ω => (X N t ω, lowerRowsAt X t N ω)) =
      ((((canonicalFiniteFamily s N).kernel t) ∘ₘ (ν.map (closedRowReadout (N + 1)))) ⊗ₘ
        lowerRowsLink (Row := fun n => Chamber (n + 1)) OrbitalBoundary.orbitalAdjacent N).map
          (mapRowArray (Row := fun n => Chamber (n + 1)) (Physical := GTPhysicalRow)
            (fun _ => Subtype.val) N)

set_option backward.isDefEq.respectTransparency false in
/-- Read a source conclusion as the actual finite Hua–Pickrell row and Gibbs laws. -/
theorem hp_laws_of_source_conclusion {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : ℂ) (N : ℕ)
    (z : ∀ n, GTInteriorRow whole n) (ν : Measure (GTInteriorRow whole N)) [IsProbabilityMeasure ν]
    (X : ∀ n, Time → Ω → GTPhysicalRow n) (hX : ∀ n t, StronglyMeasurable (X n t))
    (h : GTProposition31Conclusion (μ := μ) z (hpPhysicalTransitions s)
      (fun n => hpLowerLink s (n + 1)) N ν X hX)
    (hCont : ∀ n ≤ N, ∀ᵐ ω ∂μ, Continuous (fun t => X n t ω)) :
    HasHPMultilevelLaws μ s N z ν X hX := by
  let K := hpPhysicalTransitions s
  let link := fun n => hpLowerLink s (n + 1)
  refine ⟨sourceConclusion_simultaneous_strict μ z K link N ν X hX h s (canonicalFiniteFamily s)
    (fun n _ => canonicalFiniteFamily_isFinite.{0} s n) (fun n _ r t _ x =>
      hpPhysicalTransitions_toChamber s n r t x) hCont,
    fun n hn => sourceConclusion_row_naturalMarkov μ z K link N ν X hX h (canonicalFiniteFamily s)
      n hn (fun r t _ x => hpPhysicalTransitions_toChamber s n r t x), ?_⟩
  intro t
  exact sourceConclusion_physical_gibbs μ z K link N ν X hX h (canonicalFiniteFamily s)
    OrbitalBoundary.orbitalAdjacent OrbitalBoundary.orbitalAdjacent_isSpectralLink
    (fun n x => hpLowerLink_toChamber s (n + 1) (OrbitalBoundary.orbitalAdjacent n)
      (OrbitalBoundary.orbitalAdjacent_isSpectralLink n) x)
    (fun t x => by
      simpa only [K, canonicalFiniteFamily, tsub_zero] using hpPhysicalTransitions_toChamber s N 0 t x) t


variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration Time mΩ} {B : ∀ n, Fin (n + 1) → Time → Ω → ℝ}
  {hB : ∀ n i, IsBrownianReal (B n i) μ} {hBa : ∀ n i, StronglyAdapted ℱ (B n i)}
  {hind : ∀ n i r t, r ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B n i t ω - B n i r ω) inferInstance) (ℱ r) μ}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Apply the general theorem to the literal scalar and link inputs.
The actual supplied paths and each original regulator are retained. -/
theorem hp_supplied_array_laws (s : ℂ) (N : ℕ) (hN : 0 < N)
    (z : ∀ n, GTInteriorRow whole n) (ξ : ∀ n, Ω → GTInteriorRow whole n)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A)
    (hξ : ∀ n, Measurable[ℱ 0] (ξ n))
    (ν : Measure (GTInteriorRow whole N)) [IsProbabilityMeasure ν]
    (hInit : μ.map (fun ω => (ξ N ω, lowerRowsAt (fun n _ => ξ n) 0 N ω)) =
      ν ⊗ₘ lowerRowsLink (fun j => hpLowerLink s (j + 1)) N)
    (hDriverInd : iIndepFun (fun (i : Σ j : Fin (N+1), Fin (j.val+1)) ω t => B i.1.val i.2 t ω) μ)
    (hInitialDrivers : IndepFun (fun ω => (ξ N ω, lowerRowsAt (fun n _ => ξ n) 0 N ω))
      (fun ω (i : Σ j : Fin (N+1), Fin (j.val+1)) t => B i.1.val i.2 t ω) μ)
    (X LP UP : ∀ n, Time → Ω → GTPhysicalRow n)
    (S : GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      ξ (rowCoefficients s) N a (drift s 1) X LP UP) :
    HasHPMultilevelLaws μ s N z ν X (fun n t => (S.adapted n t).mono (ℱ.le t)) := by
  let hX : ∀ n t, StronglyMeasurable (X n t) := fun n t => (S.adapted n t).mono (ℱ.le t)
  let K := hpPhysicalTransitions s
  let link := fun n => hpLowerLink s (n + 1)
  let base := hpPhysicalBottomSource_of_basis (hB := hB 0 0) (hBa := hBa 0 0)
    (hind := hind 0 0) hNull s (z 0)
  have rows (n : ℕ) (_ : n < N) : GTLiteralSourceAdjacent (hB₀ := hB 0 0)
      (hBa₀ := hBa 0 0) (hind₀ := hind 0 0) K link (rowCoefficients s) n (rowRegularity s n) :=
    hpLiteralSourceAdjacent (hB := hB 0 0) (hBa := hBa 0 0) (hind := hind 0 0) hNull s n
  have h : GTProposition31Conclusion (μ := μ) z K link N ν X hX :=
    proposition31_of_source z K link ξ (rowCoefficients s) N hN (hp_fibre_regular s 1)
      hNull base (fun n _ => rowRegularity s n) rows hξ ν hInit hDriverInd hInitialDrivers X LP UP S
  exact hp_laws_of_source_conclusion μ s N z ν X hX h S.continuous

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 550000 in
/-- At source depth one the initial Gibbs condition is just the bottom row law. -/
theorem hp_supplied_single_row_laws (s : ℂ)
    (z : ∀ n, GTInteriorRow whole n) (ξ : ∀ n, Ω → GTInteriorRow whole n)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A)
    (hξ : Measurable[ℱ 0] (ξ 0))
    (ν : Measure (GTInteriorRow whole 0)) [IsProbabilityMeasure ν]
    (hInit : μ.map (ξ 0) = ν)
    (X LP UP : ∀ n, Time → Ω → GTPhysicalRow n)
    (S : GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      ξ (rowCoefficients s) 0 a (drift s 1) X LP UP) :
    HasHPMultilevelLaws μ s 0 z ν X (fun n t => (S.adapted n t).mono (ℱ.le t)) := by
  let hX : ∀ n t, StronglyMeasurable (X n t) := fun n t => (S.adapted n t).mono (ℱ.le t)
  let R := hp_fibre_regular s 1
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected (mem_univ (0 : ℝ))
  let F := (exists_lifetimeScalarKernelFamily_of_regular (hB 0 0) ℱ (hBa 0 0) (hind 0 0)
    (fun A _ => hNull A) R (mem_univ 0) E).some
  let e := (scalarBottomRowEquiv whole).symm
  have hClock (ω : Ω) : gtFirstBarrierCollisionTime X 0 ω = ⊤ := by
    let : IsEmpty (BarrierRow 0) := ⟨fun n => (Nat.not_lt_zero _ n.property.2).elim⟩
    simp [gtFirstBarrierCollisionTime]
  have hStart : μ.map (gtObserve z X 0 0) = ν := by
    rw [← hInit]
    apply Measure.map_congr
    filter_upwards [S.initial 0 le_rfl] with ω hω
    apply Subtype.ext
    change (observationIn (z 0) id (X 0 0 ω)).val = (ξ 0 ω).val
    rw [observationIn_coe_of_mem]
    · exact hω
    · rw [hω]
      exact (ξ 0 ω).property
  have hEq (T : Time) : ∃ U : UnreflectedPrefixEquation μ (B 0 0) (hB 0 0) ℱ (hBa 0 0)
      (hind 0 0) sigma (drift s 1) (fun _ => T), ∀ᵐ ω ∂μ, ∀ t ≤ T, U.path t ω = X 0 t ω 0 := by
    obtain ⟨U⟩ := S.bottom_equation (fun _ => T) (isStoppingTime_const ℱ T) ⟨T, fun _ => le_rfl⟩
      (Eventually.of_forall fun ω => hClock ω ▸ WithTop.coe_lt_top T)
    exact ⟨U.equation, U.path_eq⟩
  have hEnds := affine_feller_endpoints (ScalarGauge.primalSlope s 1) (ScalarGauge.primalIntercept s)
  have h : GTProposition31Conclusion (μ := μ) z (hpPhysicalTransitions s)
      (fun n => hpLowerLink s (n + 1)) 0 ν X hX :=
    proposition31_single_row_nonregular F R (mem_univ 0) one_pos (mem_univ 0)
      hEnds.1 hEnds.2 (fun A _ => hNull A) z (hpPhysicalTransitions s)
      (fun r t _ => hp_rankOne_kernel hNull s F r t) (fun n => hpLowerLink s (n + 1))
      ν X hX (S.adapted 0) (e ∘ ξ 0) (e.measurable.comp hξ)
      ((S.initial 0 le_rfl).mono fun _ hx => congrArg (fun y => y 0) hx) hStart hEq
  exact hp_laws_of_source_conclusion μ s 0 z ν X hX h S.continuous

end HuaPickrell.Multilevel
