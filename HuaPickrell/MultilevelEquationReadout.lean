module

public import HuaPickrell.MultilevelLaw
import InterlacingDiffusions.Stochastic.C12CompactJoinedPrefix
import InterlacingDiffusions.Stochastic.ReflectedYWLifetimeConsistency

/-! Read the original Hua–Pickrell stochastic integrals and the named
individual pushes on one common event for every time and every finite row. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ProbabilityTheory
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.ScalarStartLaw
open LaguerreGeneral.Internal

namespace HuaPickrell.Multilevel

section Prefix

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration Time m} {B : Time → Ω → ℝ}
  {hB : IsBrownianReal B μ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ r t, r ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B r ω) inferInstance) (ℱ r) μ}
  {σ b : ℝ → ℝ} {l u : Ω → C(Time, ℝ)} {q : Ω → Time}
  {X L U : Time → Ω → ℝ}

set_option backward.isDefEq.respectTransparency false in
private theorem originalEquation_of_prefix_readout
    (Q : ReflectedPrefixEquation μ B hB ℱ hBa hind σ b l u q)
    (hRead : ∀ᵐ ω ∂μ, ∀ t ≤ q ω,
      Q.path t ω = X t ω ∧ Q.lowerPush ω t = L t ω ∧ Q.upperPush ω t = U t ω)
    (hKa : StronglyAdapted ℱ (fun t ω => σ (X t ω)))
    (hKc : ∀ᵐ ω ∂μ, Continuous (fun t => σ (X t ω))) :
    ∀ᵐ ω ∂μ, ∀ t ≤ q ω,
      X t ω = X 0 ω +
        continuousLocalIto hB ℱ hBa hind (fun t ω => σ (X t ω)) hKa hKc t ω +
        (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω)) + L t ω - U t ω := by
  have hN : ∀ᵐ ω ∂μ, ∀ t ≤ q ω, Q.noise t ω = σ (X t ω) := by
    filter_upwards [Q.noise_prefix, hRead] with ω hn hr t ht
    exact (hn t ht).trans (congrArg σ (hr t ht).1)
  have hIto := continuousLocalIto_congr_on_prefix (B := B) (hB := hB) (hBa := hBa) (hind := hind)
    Q.noise (fun t ω => σ (X t ω)) Q.noise_adapted hKa Q.noise_continuous hKc q hN
  filter_upwards [Q.integral_equation, Q.drift_prefix, hRead, hIto] with ω he hd hr hi t ht
  have hD : (∫ r in Ioc (0 : ℝ) (t : ℝ), Q.drift r.toNNReal ω) =
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω)) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hrt
    have hrq : r.toNNReal ≤ q ω := (Real.toNNReal_le_iff_le_coe.mpr hrt.2).trans ht
    exact (hd r.toNNReal hrq).trans (congrArg b (hr r.toNNReal hrq).1)
  have hEq := he t ht
  rw [(hr t ht).1, (hr 0 bot_le).1, hD, (hr t ht).2.1, (hr t ht).2.2, hi t ht] at hEq
  linarith only [hEq]

end Prefix

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration Time m} {B : ∀ n, Fin (n+1) → Time → Ω → ℝ}
  {hB : ∀ n i, IsBrownianReal (B n i) μ}
  {hBa : ∀ n i, StronglyAdapted ℱ (B n i)}
  {hind : ∀ n i r t, r ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B n i t ω - B n i r ω) inferInstance) (ℱ r) μ}
  {s : ℂ} {N : ℕ} {ξ : ∀ n, Ω → GTInteriorRow (univ : Set ℝ) n}
  {X LP UP : ∀ n, Time → Ω → GTPhysicalRow n}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The actual integral equation on the original Brownian basis, written
with the named continuous local Itô integral of the full physical noise
and with the original upper and lower pushes. The scalar bottom has both
pushes zero. All assertions use one common full-measure event. -/
theorem hp_supplied_original_equations
    (S : GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      ξ (rowCoefficients s) N a (drift s 1) X LP UP)
    (hClock : ∀ᵐ ω ∂μ, gtFirstBarrierCollisionTime X N ω = ⊤) :
    let K (n : ℕ) (i : Fin (n+1)) (t : Time) (ω : Ω) : ℝ := sigma (X n t ω i)
    ∃ (hKa : ∀ n i, StronglyAdapted ℱ (K n i))
      (hKc : ∀ n, n ≤ N → ∀ i, ∀ᵐ ω ∂μ, Continuous (fun t => K n i t ω)),
      ∀ᵐ ω ∂μ,
        (∀ t, LP 0 t ω = 0 ∧ UP 0 t ω = 0) ∧
        ∀ n (hn : n ≤ N) i t,
          X n t ω i = X n 0 ω i +
            continuousLocalIto (hB n i) ℱ (hBa n i) (hind n i) (K n i) (hKa n i) (hKc n hn i) t ω +
            (∫ r in Ioc (0 : ℝ) (t : ℝ), drift s (n+1) (X n r.toNNReal ω i)) +
            LP n t ω i - UP n t ω i := by
  intro K
  have hσ : Continuous sigma := by unfold sigma a; fun_prop
  have hKa (n : ℕ) (i : Fin (n+1)) : StronglyAdapted ℱ (K n i) := by
    intro t
    change StronglyMeasurable[ℱ t] (fun ω => sigma (X n t ω i))
    have h : Continuous (fun x : GTPhysicalRow n => sigma (x i)) := hσ.comp (continuous_apply i)
    exact h.comp_stronglyMeasurable (S.adapted n t)
  have hKc (n : ℕ) (hn : n ≤ N) (i : Fin (n+1)) :
      ∀ᵐ ω ∂μ, Continuous (fun t => K n i t ω) :=
    (S.continuous n hn).mono fun _ h => hσ.comp ((continuous_apply i).comp h)
  refine ⟨hKa, hKc, ?_⟩
  let equation (n : ℕ) (hn : n ≤ N) (i : Fin (n+1)) (t : Time) (ω : Ω) : Prop :=
    X n t ω i = X n 0 ω i +
      continuousLocalIto (hB n i) ℱ (hBa n i) (hind n i) (K n i) (hKa n i) (hKc n hn i) t ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), drift s (n+1) (X n r.toNNReal ω i)) +
      LP n t ω i - UP n t ω i
  let q (j : ℕ) : Ω → Time := fun _ => j
  have hStop (j : ℕ) : IsStoppingTime ℱ (fun ω => (q j ω : WithTop Time)) :=
    isStoppingTime_const ℱ (j : Time)
  have hBound (j : ℕ) : ∃ T : Time, ∀ ω, q j ω ≤ T := ⟨j, fun _ => le_rfl⟩
  have hAlive (j : ℕ) : ∀ᵐ ω ∂μ, (q j ω : WithTop Time) < gtFirstBarrierCollisionTime X N ω :=
    hClock.mono fun _ he => he ▸ WithTop.coe_lt_top _
  let bottom (j : ℕ) := (S.bottom_equation (q j) (hStop j) (hBound j) (hAlive j)).some
  have step (j n : ℕ) (hn : n ≤ N) (i : Fin (n+1)) :
      ∀ᵐ ω ∂μ, ∀ t ≤ q j ω, equation n hn i t ω := by
    cases n with
    | zero =>
      have hi : i = 0 := Fin.eq_zero i
      subst i
      let U := bottom j
      have hr : ∀ᵐ ω ∂μ, ∀ t ≤ q j ω,
          U.equation.toReflectedSelf.path t ω = X 0 t ω 0 ∧
          U.equation.toReflectedSelf.lowerPush ω t = LP 0 t ω 0 ∧
          U.equation.toReflectedSelf.upperPush ω t = UP 0 t ω 0 := by
        filter_upwards [U.path_eq, U.zero_pushes] with ω hp hz t ht
        refine ⟨hp t ht, ?_, ?_⟩
        · simp only [UnreflectedPrefixEquation.toReflectedSelf_lowerPush,
            StieltjesFunction.zero_apply, Pi.zero_apply, (hz t ht).1]
        · simp only [UnreflectedPrefixEquation.toReflectedSelf_upperPush,
            StieltjesFunction.zero_apply, Pi.zero_apply, (hz t ht).2]
      exact originalEquation_of_prefix_readout U.equation.toReflectedSelf hr (hKa 0 0) (hKc 0 hn 0)
    | succ n =>
      obtain ⟨U⟩ := S.upper_equation n (Nat.lt_of_succ_le hn) (q j) (hStop j) (hBound j) (hAlive j)
      have hr := U.readout.mono fun ω h t ht => h t ht i
      exact originalEquation_of_prefix_readout (U.equation i) hr (hKa (n+1) i) (hKc (n+1) hn i)
  have hBottom : ∀ᵐ ω ∂μ, ∀ j t, t ≤ q j ω → LP 0 t ω = 0 ∧ UP 0 t ω = 0 :=
    ae_all_iff.mpr fun j => (bottom j).zero_pushes
  have hEq : ∀ᵐ ω ∂μ, ∀ j : ℕ, ∀ k : Fin (N+1), ∀ i t,
      t ≤ q j ω → equation k.val (Nat.le_of_lt_succ k.isLt) i t ω :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => ae_all_iff.mpr fun i =>
      step j k.val (Nat.le_of_lt_succ k.isLt) i
  filter_upwards [hBottom, hEq] with ω hbot heq
  constructor
  · intro t
    obtain ⟨j, hj⟩ := exists_nat_ge t
    exact hbot j t hj
  · intro n hn i t
    obtain ⟨j, hj⟩ := exists_nat_ge t
    exact heq j ⟨n, Nat.lt_succ_of_le hn⟩ i t hj

/-- The Lebesgue drift in the physical equation is integrable on every
bounded time interval along the same continuous sample paths. -/
theorem hp_supplied_original_drift_integrable
    (S : GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      ξ (rowCoefficients s) N a (drift s 1) X LP UP) :
    ∀ᵐ ω ∂μ, ∀ n ≤ N, ∀ (i : Fin (n+1)) (r t : ℝ),
      IntervalIntegrable (fun v => drift s (n+1) (X n v.toNNReal ω i)) volume r t := by
  have hCont : ∀ᵐ ω ∂μ, ∀ n : Fin (N+1), Continuous (fun t => X n.val t ω) :=
    ae_all_iff.mpr fun n => S.continuous n.val (Nat.le_of_lt_succ n.isLt)
  filter_upwards [hCont] with ω hx n hn i r t
  have hb : Continuous (drift s (n+1)) := by unfold drift; fun_prop
  exact (hb.comp ((continuous_apply i).comp ((hx ⟨n, Nat.lt_succ_of_le hn⟩).comp
    continuous_real_toNNReal))).intervalIntegrable r t

end HuaPickrell.Multilevel
