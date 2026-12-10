module

public import HuaPickrell.MultilevelExistencePrefix
public import HuaPickrell.MultilevelExistenceJoint
public import HuaPickrell.MultilevelExistenceJointInduction

/-! Construct the original Gibbs-initialized array with all its actual
canonical adjacent-pair laws on the same completed Brownian basis. -/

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

/-- An adjacent pair of the original reference has the actual block Doob
law using scalar lifetime families on the supplied analytic bottom driver. -/
def HasHPAdjacentReferenceLaw
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A)
    (s : ℂ) (n : ℕ) (ξ : Ω → GTInteriorRow whole (n+1))
    (L : GTLiveReferenceRow μ ℱ n) (U : GTLiveReferenceRow μ ℱ (n+1)) : Prop :=
  ∃ (E : ScalarInteriorExhaustion whole 0)
    (F : LifetimeScalarKernelFamily a (drift s (n+2)) E (hB 0 0) ℱ (hBa 0 0) (hind 0 0))
    (G : LifetimeScalarKernelFamily a (fun x => deriv a x - drift s (n+2) x)
      E (hB 0 0) ℱ (hBa 0 0) (hind 0 0))
    (z₀ : UnequalInitialLive whole (n+1)),
    Nonempty (HPAdjacentCanonicalLaw μ s n (B (n+1)) U.path L.path U.lowerPush U.upperPush
      (μ.map ξ) z₀ (hpJointTransitions hNull s n F G))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- Construct the actual array, including its adjacent posteriors and its
original regulators, on the supplied independent Brownian basis. Every
actual adjacent pair retains its whole canonical joint Markov law. -/
theorem exists_hp_reflected_reference_with_joint (s : ℂ) (N : ℕ)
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
        ξ (rowCoefficients s) N a (drift s 1) X.raw X.lowerPush X.upperPush ∧
      ∀ n < N, HasHPAdjacentReferenceLaw (B := B) (hB := hB) (hBa := hBa) (hind := hind)
        hNull s n (ξ (n+1)) (X n) (X (n+1)) := by
  classical
  let K := hpPhysicalTransitions s
  let link := fun n => hpLowerLink s (n + 1)
  let C := rowCoefficients s
  let R₀ := hp_fibre_regular s 1
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion R₀.isOpen R₀.ordConnected (mem_univ (0 : ℝ))
  let F := (exists_lifetimeScalarKernelFamily_of_regular (hB 0 0) ℱ (hBa 0 0) (hind 0 0)
    (fun A _ => hNull A) R₀ (mem_univ 0) E).some
  have hEnds := affine_feller_endpoints (ScalarGauge.primalSlope s 1) (ScalarGauge.primalIntercept s)
  have hOne : ∀ t x, F.interiorTransition R₀ t x univ = 1 :=
    bottomInteriorTransition_mass_one_of_both_inaccessible F R₀ (mem_univ 0) one_pos (mem_univ 0)
      hEnds.1 hEnds.2
  let primal (n : ℕ) := (exists_lifetimeScalarKernelFamily_of_regular
    (hB 0 0) ℱ (hBa 0 0) (hind 0 0) (fun A _ => hNull A)
    (hp_fibre_regular s (n+2)) (mem_univ 0) E).some
  let dual (n : ℕ) := (exists_lifetimeScalarKernelFamily_of_regular
    (hB 0 0) ℱ (hBa 0 0) (hind 0 0) (fun A _ => hNull A)
    (hp_fibre_regular s (n+2)).dual (mem_univ 0) E).some
  have hRow (n : ℕ) (hn : n < N) :=
    (hpNonregularSourceData hNull s n E (primal n) (dual n)).adjacentIdentification_and_compatibleBarrier_of_gibbs
      (B := B) (hB := hB) (hBa := hBa) (hind := hind) z isOpen_univ ξ
      (fun j => (hξ j).mono (ℱ.le 0) le_rfl) N hn ν hInit
  let initial (ω : Ω) := (ξ N ω, lowerRowsAt (fun n _ => ξ n) 0 N ω)
  have hMeasB (n : ℕ) (i : Fin (n + 1)) (t : Time) : Measurable (B n i t) :=
    (((hBa n i) t).mono (ℱ.le t)).measurable
  choose β hβ hβEq using fun n i => exists_measurable_continuous_path_of_eval μ (B n i)
    (hMeasB n i) (hB n i).cont
  let noise (n : ℕ) (ω : Ω) : GTPhysicalPath n := ContinuousMap.pi (fun i => β n i ω)
  obtain ⟨hNoiseM, hNoiseInd, hInitInd, hNoiseMatch, _⟩ :=
    rowContinuousVectorDrivers_contract μ initial N B β
      (fun i j => hMeasB i.val j) (fun i j => hβEq i.val j) hDriverInd hInitialDrivers
  have hNoise (n : ℕ) (hn : n ≤ N) : ∀ᵐ ω ∂μ, ∀ t i, noise n ω t i = B n i t ω := by
    filter_upwards [hNoiseMatch ⟨n, Nat.lt_succ_of_le hn⟩] with ω h t i
    exact congrFun (h t) i
  obtain ⟨base⟩ := exists_gtReferenceBottom (B := B) (hB := hB) (hBa := hBa) (hind := hind)
    F R₀ (fun A _ => hNull A) hOne z K (fun r t _ => hp_rankOne_kernel hNull s F r t)
    ξ (hξ 0) noise (hNoise 0 (Nat.zero_le _)) N
  let pair (n : ℕ) := HasHPAdjacentReferenceLaw (B := B) (hB := hB) (hBa := hBa)
    (hind := hind) hNull s n (ξ (n+1))
  have hStep (n : ℕ) (hn : n < N) (L : GTLiveReferenceRow μ ℱ n)
      (hL : GTReferenceRowContract z isOpen_univ K ξ N n L) (hFactor : GTInitialPathFactor ξ noise L) :
      ∃ V : GTReferenceUpperStep (B := B) (hB := hB) (hBa := hBa) (hind := hind)
        z isOpen_univ K link ξ noise C N n L, pair n L V.upper := by
    have hAdj := gtAdjacentInput_of_gibbs (μ := μ) isOpen_univ z ξ K link noise N ν
      (fun j => (hξ j).mono (ℱ.le 0) le_rfl) hInit hNoiseM hNoiseInd hInitInd hn L hL hFactor
    have hLower := hL.barrier hn
    have hInitRow := GTAdjacentInput.ae_initial_interlaces isOpen_univ z ξ K link noise hAdj hL
      (hRow n hn).1.link_support
    obtain ⟨U⟩ := exists_gtConstructedUpper (B := B (n+1)) (hB := hB (n+1)) (hBa := hBa (n+1))
      (hind := hind (n+1)) (C n) (rowRegularity s n) (ξ (n+1)) (hξ (n+1)) L hLower hInitRow
      (fun A _ => hNull A)
    let pick (i : Fin (n+2)) : Σ j : Fin (N+1), Fin (j.val+1) := ⟨⟨n+1, Nat.succ_lt_succ hn⟩, i⟩
    have hpick : Injective pick := fun _ _ h => Sigma.mk.inj_iff.mp h |>.2.eq
    have hIndRow : iIndepFun (fun i ω t => B (n+1) i t ω) μ := iIndepFun.precomp hpick hDriverInd
    have hNoiseRow := hNoise (n+1) (Nat.succ_le_of_lt hn)
    have hIdent := (hRow n hn).1.identify noise L U hLower hAdj hNoiseRow hIndRow
    let zPair : UnequalInitialLive whole (n+1) :=
      StrictUnequalInitialFibre.pair ordConnected_univ (StrictUnequalInitialFibre.midpoint (z (n+1)))
    have hJoint := hp_constructed_upper_canonical_joint (hB := hB (n+1)) (hBa := hBa (n+1))
      (hind := hind (n+1)) hNull s (primal n) (dual n) z ξ noise L hAdj U hLower hIndRow hNoiseRow zPair
    obtain ⟨ρ, hρ, hMod⟩ := (rowRegularity s n).exists_normalized_YW_modulus
    have hReads := U.original_reflected_row_readouts (rowRegularity s n) (hξ (n+1)) hLower hρ hMod
    refine ⟨⟨U.ref, ⟨U.initial, hIdent.markov, hIdent.at_time, ?_⟩, U.domain,
      fun t => U.equation (fun _ => t), hIdent.posterior, ?_, ?_⟩,
      ⟨E, primal n, dual n, zPair, hJoint⟩⟩
    · intro hb
      obtain ⟨Q⟩ := (hRow (n+1) hb).2
      exact Q.ae_interior isOpen_univ (z (n+1)) (K (n+1)) (ξ (n+1)) U.ref U.initial
        hIdent.markov hIdent.at_time
    · exact typed_prefix_readouts_of_original isOpen_univ (z n) (z (n+1)) (ξ (n+1)) (B (n+1))
        U.ref.path U.ref.lowerPush U.ref.upperPush L.path U.initial hLower hReads
    · exact continuous_path_factor_of_original_readouts (ξ (n+1)) (B (n+1)) U.ref.path U.ref.lowerPush
        U.ref.upperPush L.path U.ref.continuous hReads (noise (n+1)) L.continuousPath U.ref.continuousPath
        (hNoiseRow.mono fun _ h t => funext (h t)) L.continuousPath_eq U.ref.continuousPath_eq
  obtain ⟨X, hBase, hRef, hPairs⟩ := exists_gtReference_with_pair_of_step
    (B := B) (hB := hB) (hBa := hBa) (hind := hind)
    z isOpen_univ K link ξ noise C N pair base.bottom base.row base.factor base.causal hStep
  exact ⟨noise, X, hRef, supplied_array_of_reference base hBase hRef, hPairs⟩

end HuaPickrell.Multilevel
