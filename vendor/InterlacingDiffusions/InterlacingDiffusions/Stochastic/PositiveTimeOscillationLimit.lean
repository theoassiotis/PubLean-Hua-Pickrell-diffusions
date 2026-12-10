module

public import InterlacingDiffusions.Stochastic.PositiveTimeZeroLimit
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Summable positive-time shell oscillations give a pathwise limit at zero
with a random initial value. The criterion allows a local chart that the
path visits throughout sufficiently late shells. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ContinuousMap
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

variable {E A : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetricSpace A]

/-- Exit by a strict distance from the position at the start of an elapsed window. -/
def anchoredElapsedExit (read : C(E,A)) (ε : ℝ) (T : ℝ≥0) : Set C(ℝ≥0,E) :=
  {p | ∃ r ≤ T, ε < dist (read (p r)) (read (p 0))}

omit [MeasurableSpace E] [BorelSpace E] in
@[measurability] theorem measurableSet_anchoredElapsedExit (read : C(E,A))
    (ε : ℝ) (T : ℝ≥0) : MeasurableSet (anchoredElapsedExit read ε T) := by
  have he : anchoredElapsedExit read ε T =
      ⋃ r : Iic T, {p : C(ℝ≥0,E) | ε < dist (read (p r.val)) (read (p 0))} := by
    ext p
    simp only [anchoredElapsedExit, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨r,hr,h⟩
      exact ⟨⟨r,hr⟩,h⟩
    · rintro ⟨⟨r,hr⟩,h⟩
      exact ⟨r,hr,h⟩
  rw [he]
  exact (isOpen_iUnion fun r : Iic T => isOpen_lt continuous_const
    (read.continuous.comp (continuous_eval_const r.val) |>.dist
      (read.continuous.comp (continuous_eval_const 0)))).measurableSet

variable [CompleteSpace A]

/-- Every sufficiently small positive time lies in a consecutive shell
of any decreasing sequence of positive times tending to zero. -/
theorem exists_shell_of_le {a : ℕ → ℝ≥0} (hAnti : Antitone a)
    (hLim : Tendsto a atTop (𝓝 0)) {t : PositiveTime} {N : ℕ} (ht : t.val ≤ a N) :
    ∃ n ≥ N, a (n+1) ≤ t.val ∧ t.val ≤ a n := by
  have hSome := ((tendsto_order.mp hLim).2 _ t.property).exists
  let k := Nat.find hSome
  have hk : a k < t.val := Nat.find_spec hSome
  have hkN : N < k := by
    by_contra! hkN
    exact (lt_irrefl (a k)) (hk.trans_le (ht.trans (hAnti hkN)))
  obtain ⟨n,hkn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_le N |>.trans_lt hkN))
  rw [hkn] at hk hkN
  refine ⟨n,by omega,hk.le,?_⟩
  exact le_of_not_gt (Nat.find_min hSome (show n < k by omega))

omit [MeasurableSpace E] [BorelSpace E] in
/-- A summable bound on the oscillation of each sufficiently late shell
gives the limit of the complete observation. -/
theorem exists_tendsto_zero_of_summable_shellOscillation
    (read : C(E,A)) (p : C(PositiveTime,E))
    (a : ℕ → ℝ≥0) (hAnti : Antitone a) (ha : ∀ n, 0 < a n)
    (hLim : Tendsto a atTop (𝓝 0)) (ε : ℕ → ℝ) (hε : Summable ε)
    (hOsc : ∀ᶠ n in atTop, ∀ t : PositiveTime, a (n+1) ≤ t.val → t.val ≤ a n →
      dist (read (p t)) (read (p ⟨a (n+1),ha (n+1)⟩)) ≤ ε n) :
    ∃ z, Tendsto (read ∘ p) zeroGerm (𝓝 z) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hOsc
  let q (n : ℕ) := read (p ⟨a n,ha n⟩)
  have hStep (n : ℕ) : dist (q (n+N)) (q (n+1+N)) ≤ ε (n+N) := by
    have h := hN (n+N) (Nat.le_add_left N n) ⟨a (n+N),ha (n+N)⟩
      (hAnti (Nat.le_succ _)) le_rfl
    simpa only [q,Nat.add_right_comm n 1 N] using h
  have hεN : Summable (fun n => ε (n+N)) := (summable_nat_add_iff N).2 hε
  have hC : CauchySeq (fun n => q (n+N)) := cauchySeq_of_dist_le_of_summable _ hStep hεN
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hC
  have hQ : Tendsto q atTop (𝓝 z) := (tendsto_add_atTop_iff_nat N).mp hz
  refine ⟨z,Metric.tendsto_nhds.mpr fun r hr => ?_⟩
  have hr₂ : 0 < r/2 := half_pos hr
  have hNear : ∀ᶠ n in atTop, dist (q n) z < r/2 := (Metric.tendsto_nhds.mp hQ) _ hr₂
  have hSmall : ∀ᶠ n in atTop, ε n < r/2 := hε.tendsto_atTop_zero.eventually (Iio_mem_nhds hr₂)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hNear.and hSmall)
  let K := max N M
  change {t : PositiveTime | dist (read (p t)) z < r} ∈ zeroGerm
  refine ⟨Iic (a K),Iic_mem_nhds (ha K),?_⟩
  intro t ht
  obtain ⟨n,hn,htL,htU⟩ := exists_shell_of_le hAnti hLim
    (show t.val ≤ a K from ht)
  have h₁ := hN n ((le_max_left _ _).trans hn) t htL htU
  have hm : M ≤ n := (le_max_right _ _).trans hn
  have h₂ := (hM (n+1) (hm.trans (Nat.le_succ _))).1
  have h₃ := (hM n hm).2
  change dist (read (p t)) z < r
  calc
    _ ≤ dist (read (p t)) (q (n+1)) + dist (q (n+1)) z := dist_triangle _ _ _
    _ ≤ ε n + dist (q (n+1)) z := add_le_add h₁ le_rfl
    _ < r/2 + r/2 := add_lt_add h₃ h₂
    _ = r := add_halves r

/-- The first Borel–Cantelli lemma turns a summable family of local
restart exit probabilities into a limit of the observation at zero. -/
theorem ae_exists_tendsto_zero_of_summable_restartOscillation
    [SecondCountableTopology E]
    (P : Measure C(PositiveTime,E)) (read : C(E,A))
    (a : ℕ → ℝ≥0) (hAnti : Antitone a) (ha : ∀ n, 0 < a n)
    (hLim : Tendsto a atTop (𝓝 0)) (ε : ℕ → ℝ) (hε : Summable ε)
    (G : ℕ → Set C(PositiveTime,E)) (hG : ∀ᵐ p ∂P, ∀ᶠ n in atTop, p ∈ G n)
    (hProb : (∑' n, (P.restrict (G n)).map (restrict (E := E) ⟨a (n+1),ha (n+1)⟩)
      (anchoredElapsedExit read (ε n) (a n-a (n+1)))) ≠ ∞) :
    ∀ᵐ (p : C(PositiveTime,E)) ∂P, ∃ z, Tendsto (read ∘ p) zeroGerm (𝓝 z) := by
  let bad (n : ℕ) := G n ∩ restrict (E := E) ⟨a (n+1),ha (n+1)⟩ ⁻¹'
    anchoredElapsedExit read (ε n) (a n-a (n+1))
  have hBad (n : ℕ) : P (bad n) =
      (P.restrict (G n)).map (restrict (E := E) ⟨a (n+1),ha (n+1)⟩)
      (anchoredElapsedExit read (ε n) (a n-a (n+1))) := by
    rw [Measure.map_apply (measurable_restrict _) (measurableSet_anchoredElapsedExit _ _ _),
      Measure.restrict_apply ((measurable_restrict _) (measurableSet_anchoredElapsedExit _ _ _)),
      inter_comm]
  have hSum : (∑' n, P (bad n)) ≠ ∞ := by
    simpa only [hBad] using hProb
  filter_upwards [hG,ae_eventually_notMem hSum] with p hg hb
  apply exists_tendsto_zero_of_summable_shellOscillation read p a hAnti ha hLim ε hε
  filter_upwards [hg,hb] with n hn hnb t htL htU
  apply le_of_not_gt
  intro hExit
  apply hnb
  refine ⟨hn,?_⟩
  refine ⟨t.val-a (n+1),tsub_le_tsub_right htU _,?_⟩
  have h₁ : restrict ⟨a (n+1),ha (n+1)⟩ p (t.val-a (n+1)) = p t :=
    congrArg p (Subtype.ext (add_tsub_cancel_of_le htL))
  have h₀ : restrict ⟨a (n+1),ha (n+1)⟩ p 0 = p ⟨a (n+1),ha (n+1)⟩ :=
    congrArg p (Subtype.ext (add_zero _))
  rwa [h₁,h₀]

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
