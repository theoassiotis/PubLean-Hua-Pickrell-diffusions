module

public import InterlacingDiffusions.Stochastic.LinearTraceOccupation
public import InterlacingDiffusions.Stochastic.CompleteFiltrationContinuousVersion
public import InterlacingDiffusions.Stochastic.CompactScalarOneWallData

/-! Remove the auxiliary numerical variation cap from stopped trace
occupation, using an adapted continuous pathwise variation bound. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.LinearTraceOccupation

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Localize at deterministic numerical variation caps and remove them
pathwise by continuity on the fixed time horizon. -/
theorem Data.ae_trace_ne_zero_of_finiteVariation (S : Data (ι := ι) m P)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[S.filtration 0] N)
    (c : ι → ℝ) (d : ℝ) (q : Ω → ℝ≥0)
    (hq : IsStoppingTime S.filtration (fun ω => (q ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ ω, q ω ≤ T) (K : ι → ℝ≥0) (R D : ℝ≥0)
    (hK : ∀ᵐ ω ∂P, ∀ t ≤ q ω, ∀ i, ‖S.K t ω i‖ ≤ (K i : ℝ))
    (hR : ∀ᵐ ω ∂P, ∀ t ≤ q ω, |trace c d (S.X t ω)| ≤ (R : ℝ))
    (hD : ∀ᵐ ω ∂P, ∀ t ≤ q ω,
      (∑ i, ∫ r in Ioc (0 : ℝ) (t : ℝ), |c i*S.a r.toNNReal ω i|) ≤ (D : ℝ))
    (V : ℝ≥0 → Ω → ℝ) (hVa : StronglyAdapted S.filtration V)
    (hVc : ∀ᵐ ω ∂P, Continuous (fun t => V t ω)) (hV₀ : ∀ᵐ ω ∂P, V 0 ω ≤ 0)
    (hV : ∀ᵐ ω ∂P, ∀ t ≤ q ω, (∑ i, |c i| * ((S.kL i ω t-S.kL i ω 0)+
      (S.kU i ω t-S.kU i ω 0))) ≤ V t ω)
    (hpos : ∀ᵐ ω ∂P, ∀ t ≤ q ω, trace c d (S.X t ω) = 0 → 0 < quadratic c (S.K t ω)) :
    ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (q ω : ℝ)),
      trace c d (S.X r.toNNReal ω) ≠ 0 := by
  obtain ⟨V',hVa',hVc',hEq⟩ := exists_everywhereContinuous_adapted_version hNull hVa hVc 0
  let ρ (j : ℕ) (ω : Ω) := min (q ω) (halfLineExitClock false (j : ℝ) V' T ω)
  have hρq (j : ℕ) (ω : Ω) : ρ j ω ≤ q ω := min_le_left _ _
  have hρ (j : ℕ) : IsStoppingTime S.filtration (fun ω => (ρ j ω : WithTop ℝ≥0)) := by
    have hs := boundedClosedExitTime_isStoppingTime_of_continuous S.filtration _
      (halfLineSensor_stronglyAdapted hVa' false (j : ℝ))
      (fun ω => halfLineSensor_continuous false (j : ℝ) V' ω (hVc' ω)) T
    simpa only [ρ,halfLineExitClock,WithTop.coe_min] using hq.min hs
  have hC (j : ℕ) : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (ρ j ω : ℝ)),
      trace c d (S.X r.toNNReal ω) ≠ 0 := by
    apply ae_trace_ne_zero S c d (ρ j) (hρ j) T
      (fun ω => (hρq j ω).trans (hT ω)) K R D (j : ℝ≥0)
    · exact hK.mono fun ω H t ht => H t (ht.trans (hρq j ω))
    · exact hR.mono fun ω H t ht => H t (ht.trans (hρq j ω))
    · exact hD.mono fun ω H => H (ρ j ω) (hρq j ω)
    · filter_upwards [hV,hV₀,hEq] with ω hv h0 he
      apply (hv _ (hρq j ω)).trans
      change V (ρ j ω) ω ≤ (j : ℝ)
      rw [← he]
      apply halfLineExitClock_prefix_mem false (j : ℝ) V' ω T (hVc' ω)
      · change V' 0 ω ≤ (j : ℝ)
        rw [he]
        exact h0.trans (Nat.cast_nonneg j)
      · exact min_le_right _ _
    · exact hpos.mono fun ω H t ht => H t (ht.trans (hρq j ω))
  filter_upwards [ae_all_iff.mpr hC] with ω hCω
  obtain ⟨H,hH⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn
    (hVc' ω).continuousOn
  obtain ⟨j,hj⟩ := exists_nat_gt H
  have hExit : halfLineExitClock false (j : ℝ) V' T ω = T := by
    apply le_antisymm (boundedClosedExitTime_le _ _ _)
    by_contra! ht
    have hz := boundedClosedExitTime_touch _ _ _
      (halfLineSensor_continuous false (j : ℝ) V' ω (hVc' ω)) ht
    change (j : ℝ)-V' (halfLineExitClock false (j : ℝ) V' T ω) ω ≤ 0 at hz
    have hVb' : V' (halfLineExitClock false (j : ℝ) V' T ω) ω < (j : ℝ) :=
      (le_abs_self _).trans_lt ((hH _ ⟨bot_le,ht.le⟩).trans_lt hj)
    exact (sub_pos.mpr hVb').not_ge hz
  have he : ρ j ω = q ω := by simp only [ρ,hExit,min_eq_left (hT ω)]
  rw [← he]
  exact hCω j

end InterlacingDiffusions.Stochastic.LinearTraceOccupation
