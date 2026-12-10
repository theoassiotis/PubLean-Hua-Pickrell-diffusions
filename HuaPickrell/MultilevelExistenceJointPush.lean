module

public import HuaPickrell.MultilevelExistenceJointEdges

/-! The original pushes are normalized continuous nondecreasing processes
throughout the whole lifetime, as read from their actual bounded prefixes. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel InterlacingDiffusions.Stochastic
  InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace HuaPickrell.Multilevel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration Time mΩ} {B : ∀ n, Fin (n+1) → Time → Ω → ℝ}
  {hB : ∀ n i, IsBrownianReal (B n i) μ} {hBa : ∀ n i, StronglyAdapted ℱ (B n i)}
  {hind : ∀ n i r t, r ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B n i t ω - B n i r ω) inferInstance) (ℱ r) μ}
  {I : Set ℝ} {N : ℕ} {ξ : ∀ n, Ω → GTInteriorRow I n}
  {a₀ b₀ : ℝ → ℝ} {C : ℕ → MultilevelUpperCoefficients}
  {X LP UP : ∀ n, Time → Ω → GTPhysicalRow n}

/-- Each actual individual supplied push is continuous and increasing and
starts at zero. The conclusion holds on one event for its entire path. -/
theorem supplied_upper_push_path_properties
    (S : GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind) ξ C N a₀ b₀ X LP UP)
    (hClock : ∀ᵐ ω ∂μ, gtFirstBarrierCollisionTime X N ω = ⊤)
    (n : ℕ) (hn : n < N) (i : Fin (n+2)) (lower : Bool) :
    ∀ᵐ ω ∂μ,
      let f (t : Time) := if lower then LP (n+1) t ω i else UP (n+1) t ω i
      Continuous f ∧ Monotone f ∧ f 0 = 0 := by
  classical
  let push (t : Time) (ω : Ω) := if lower then LP (n+1) t ω i else UP (n+1) t ω i
  have hFinite (j : ℕ) : ∀ᵐ ω ∂μ, ∃ f : StieltjesFunction Time,
      Continuous f ∧ f 0 = 0 ∧ ∀ t ≤ (j : Time), f t = push t ω := by
    obtain ⟨P⟩ := S.upper_equation n hn (fun _ => (j : Time)) (isStoppingTime_const ℱ (j : Time))
      ⟨(j : Time), fun _ => le_rfl⟩ (hClock.mono fun _ h => h ▸ WithTop.coe_lt_top (j : Time))
    cases lower
    · filter_upwards [(P.equation i).continuous_upper, (P.equation i).upper_zero, P.readout]
        with ω hc hz hr
      exact ⟨(P.equation i).upperPush ω, hc, hz, fun t ht => (hr t ht i).2.2⟩
    · filter_upwards [(P.equation i).continuous_lower, (P.equation i).lower_zero, P.readout]
        with ω hc hz hr
      exact ⟨(P.equation i).lowerPush ω, hc, hz, fun t ht => (hr t ht i).2.1⟩
  filter_upwards [ae_all_iff.mpr hFinite] with ω hω
  choose f hc hz hr using hω
  change Continuous (fun t => push t ω) ∧ Monotone (fun t => push t ω) ∧ push 0 ω = 0
  refine ⟨continuous_iff_continuousAt.2 ?_, ?_, ?_⟩
  · intro t
    obtain ⟨j, hj⟩ := exists_nat_gt t
    apply (hc j).continuousAt.congr
    filter_upwards [Iic_mem_nhds hj] with u hu
    exact hr j u hu
  · intro t u htu
    obtain ⟨j, hj⟩ := exists_nat_ge u
    change push t ω ≤ push u ω
    rw [← hr j t (htu.trans hj), ← hr j u hj]
    exact (f j).mono htu
  · exact (hr 0 0 (by simp)).symm.trans (hz 0)

end HuaPickrell.Multilevel
