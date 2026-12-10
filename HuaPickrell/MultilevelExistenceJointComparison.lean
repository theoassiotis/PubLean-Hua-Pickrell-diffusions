module

public import HuaPickrell.MultilevelExistenceJointEdges
public import InterlacingDiffusions.Stochastic.YamadaWatanabeOneWallCorollaries

/-! On the same completed basis, the constructed reference and any supplied
array have indistinguishable physical paths and both original pushes. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel InterlacingDiffusions.Stochastic
  InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace HuaPickrell.Multilevel

local notation "whole" => (univ : Set ℝ)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration Time mΩ} {B : ∀ n, Fin (n+1) → Time → Ω → ℝ}
  {hB : ∀ n i, IsBrownianReal (B n i) μ} {hBa : ∀ n i, StronglyAdapted ℱ (B n i)}
  {hind : ∀ n i r t, r ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B n i t ω - B n i r ω) inferInstance) (ℱ r) μ}
  {s : ℂ} {N : ℕ} {z : ∀ n, GTInteriorRow whole n}
  {ξ : ∀ n, Ω → GTInteriorRow whole n} {noise : ∀ n, Ω → GTPhysicalPath n}
  {X : GTReferenceFamily μ ℱ} {Y LP UP : ∀ n, Time → Ω → GTPhysicalRow n}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Every given original array on the same basis agrees with the constructed
one, including the two named original pushes on one event for all times. -/
theorem hp_supplied_agrees_with_reflected_reference
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A)
    (H : GTReferenceThrough (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z isOpen_univ (hpPhysicalTransitions s) (fun n => hpLowerLink s (n+1))
      ξ noise (rowCoefficients s) N N X)
    (R : GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      ξ (rowCoefficients s) N a (drift s 1) X.raw X.lowerPush X.upperPush)
    (S : GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      ξ (rowCoefficients s) N a (drift s 1) Y LP UP) :
    ∀ᵐ ω ∂μ, gtFirstBarrierCollisionTime Y N ω = ⊤ ∧
      ∀ t n, n ≤ N →
        Y n t ω = (X n).path t ω ∧ LP n t ω = (X n).lowerPush t ω ∧ UP n t ω = (X n).upperPush t ω := by
  have hInitial (n : ℕ) (hn : n ≤ N) : Y n 0 =ᵐ[μ] X.raw n 0 := by
    filter_upwards [S.initial n hn, R.initial n hn] with ω hY hX
    exact hY.trans hX.symm
  have hRank₀ (n : BarrierRow N) : ∀ᵐ ω ∂μ, StrictMono (Y n.val 0 ω) :=
    (S.initial n.val n.property.2.le).mono fun ω h => h ▸ (ξ n.val ω).property.1
  have hStrict (n : ℕ) (hn : n < N) : ∀ᵐ ω ∂μ, ∀ t, StrictMono (X.raw n t ω) :=
    ((H.row n hn.le).barrier hn).mono fun _ h t => (h t).1
  have hClock := hp_reference_barrier_clock_eq_top H
  obtain ⟨hStop, hBound, hCoal⟩ := gtBarrierPrefixStop_contract ℱ Y N (fun n => S.adapted n.val)
    (fun n => S.continuous n.val n.property.2.le) hRank₀ hNull
  have hBottom (j : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ gtBarrierPrefixStop Y N j ω,
      Y 0 t ω = X.raw 0 t ω ∧ LP 0 t ω = X.lowerPush 0 t ω ∧ UP 0 t ω = X.upperPush 0 t ω := by
    let T : Time := j+1
    let q (t : Time) (ω : Ω) := gtBarrierCollisionSensor Y N t ω - 1/(j+1 : ℝ)
    let r := gtBarrierPrefixStop Y N j
    obtain ⟨A⟩ := S.bottom_equation r (hStop j) ⟨T, hBound j⟩ (hCoal.mono fun _ h => h.2.2.1 j)
    obtain ⟨V⟩ := R.bottom_equation (fun _ => T) (isStoppingTime_const ℱ T) ⟨T, fun _ => le_rfl⟩
      (hClock.mono fun _ h => h ▸ WithTop.coe_lt_top T)
    let V' := V.equation.scalarRestrict r (Eventually.of_forall (hBound j))
    have hqA : StronglyAdapted ℱ q := fun t =>
      (gtBarrierCollisionSensor_adapted ℱ Y N (fun n => S.adapted n.val) t).sub stronglyMeasurable_const
    have hqC : ∀ᵐ ω ∂μ, Continuous (fun t => q t ω) := by
      filter_upwards [ae_all_iff.mpr (fun n : BarrierRow N => S.continuous n.val n.property.2.le)]
        with ω hc
      exact (gtBarrierCollisionSensor_continuous Y N ω hc).sub continuous_const
    have h0 : A.equation.path 0 =ᵐ[μ] V'.path 0 := by
      filter_upwards [A.path_eq, V.path_eq, hInitial 0 (Nat.zero_le N)] with ω hA hV hI
      exact (hA 0 bot_le).trans ((congrFun hI 0).trans (hV 0 bot_le).symm)
    have hNoise := (rowCoefficients s 0).noise_le
    have hBdr : LipschitzOnWith ‖ScalarGauge.primalSlope s 1‖₊ (drift s 1) whole :=
      (lipschitz_affine (ScalarGauge.primalSlope s 1) (ScalarGauge.primalIntercept s)).lipschitzOnWith
    have hEq := A.equation.pathwise_unique_of_cutoff_eq V' q T (by rfl) hqA hqC
      (D₀ := whole) quadraticYW 4 hNoise
      (Eventually.of_forall fun _ _ _ => mem_univ _) (Eventually.of_forall fun _ _ _ => mem_univ _)
      _ hBdr h0
    filter_upwards [A.path_eq, V.path_eq, A.zero_pushes, V.zero_pushes, hEq] with ω hA hV hAZ hVZ he t ht
    have htT := ht.trans (hBound j ω)
    refine ⟨funext fun i => ?_, (hAZ t ht).1.trans (hVZ t htT).1.symm,
      (hAZ t ht).2.trans (hVZ t htT).2.symm⟩
    have hi : i = 0 := Fin.eq_zero i
    rw [hi]
    exact (hA t ht).symm.trans ((he t ht).trans (hV t htT))
  exact ae_gtArray_agreement_of_original_prefixes (B := B) (hB := hB) (hBa := hBa) (hind := hind)
    N (rowCoefficients s) Y X.raw LP UP X.lowerPush X.upperPush
    (fun n => S.adapted n.val) S.continuous R.continuous hInitial hRank₀ hStrict
    (fun n _ e he => by simp [rowCoefficients] at he)
    (fun n _ e he => by simp [rowCoefficients] at he)
    S.domain H.domain hNull hBottom S.upper_equation H.equation

end HuaPickrell.Multilevel
