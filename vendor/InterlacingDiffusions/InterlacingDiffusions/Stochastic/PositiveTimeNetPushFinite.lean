module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic

/-! Separate push finiteness from a true absolute net-increment moment.
On each countable event where the opposite antitone sequence is constant,
the net increments control the individual accumulated push. No finite
measure, initial-value moment, or individual expected-push bound is used. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem ae_bddBelow_of_opposite_constant_after
    (P : Measure Ω) (L U : ℕ → Ω → ℝ)
    (hL : ∀ n, Measurable (L n)) (hU : ∀ n, Measurable (U n))
    (hAnti : ∀ᵐ ω ∂P, Antitone (fun n => L n ω))
    (C : ℝ≥0∞) (hC : C < ∞)
    (hNet : ∀ m n, m ≤ n →
      (∫⁻ ω, ENNReal.ofReal |(L m ω-L n ω)-(U m ω-U n ω)| ∂P) ≤ C)
    (m : ℕ) :
    ∀ᵐ ω ∂P, (∀ n, m ≤ n → U n ω = U m ω) →
      BddBelow (range (fun n => L n ω)) := by
  let A : Set Ω := {ω | ∀ n, U (m+n) ω = U m ω}
  have hA : MeasurableSet A := by
    rw [show A = {ω | ∀ n, U (m+n) ω = U m ω} from rfl,Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_eq_fun (hU (m+n)) (hU m)
  let f (n : ℕ) : Ω → ℝ≥0∞ := A.indicator (fun ω => ENNReal.ofReal (L m ω-L (m+n) ω))
  have hf (n : ℕ) : Measurable (f n) := ((hL m).sub (hL (m+n))).ennreal_ofReal.indicator hA
  have hMono (n : ℕ) : ∀ᵐ ω ∂P, f n ω ≤ f (n+1) ω := hAnti.mono fun ω hω => by
    by_cases h : ω ∈ A
    · simp only [f,indicator_of_mem h]
      exact ENNReal.ofReal_le_ofReal
        (sub_le_sub_left (hω (Nat.add_le_add_left (Nat.le_succ n) m)) _)
    · simp only [f,indicator_of_notMem h,le_refl]
  have hDom (n : ℕ) (ω : Ω) :
      f n ω ≤ ENNReal.ofReal |(L m ω-L (m+n) ω)-(U m ω-U (m+n) ω)| := by
    by_cases h : ω ∈ A
    · have hUω := h n
      simp only [f,indicator_of_mem h,hUω,sub_self,sub_zero]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    · simp only [f,indicator_of_notMem h]
      exact bot_le
  have hBound (n : ℕ) : (∫⁻ ω, f n ω ∂P) ≤ C :=
    (lintegral_mono (hDom n)).trans (hNet m (m+n) (Nat.le_add_right m n))
  have hSup : (∫⁻ ω, ⨆ n, f n ω ∂P) ≤ C := by
    rw [lintegral_iSup_ae hf hMono]
    exact iSup_le hBound
  have hFinite : ∀ᵐ ω ∂P, (⨆ n, f n ω) < ∞ :=
    ae_lt_top (Measurable.iSup hf) (hSup.trans_lt hC).ne
  filter_upwards [hAnti,hFinite] with ω hω hFin hConst
  have hωA : ω ∈ A := fun n => hConst (m+n) (Nat.le_add_right m n)
  refine ⟨L m ω-(⨆ n, f n ω).toReal,?_⟩
  rintro _ ⟨n,rfl⟩
  have hGap : L m ω-L (m+n) ω ≤ (⨆ j, f j ω).toReal := by
    have hNonneg : 0 ≤ L m ω-L (m+n) ω := sub_nonneg.mpr (hω (Nat.le_add_right m n))
    have hENN : ENNReal.ofReal (L m ω-L (m+n) ω) ≤ ⨆ j, f j ω := by
      calc
        _ = f n ω := by simp only [f,indicator_of_mem hωA]
        _ ≤ _ := le_iSup (fun j => f j ω) n
    have hReal := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hFin.ne).mpr hENN
    simpa only [ENNReal.toReal_ofReal hNonneg] using hReal
  have hCompare : L (m+n) ω ≤ L n ω := hω (Nat.le_add_left n m)
  linarith

/-- A finite uniform absolute net-increment moment bounds the whole
antitone sequence below on every actual eventually constant opposite tail.
The finite lower bound and the tail anchor may both depend on the sample. -/
theorem ae_bddBelow_of_opposite_constant_tail_of_net_moment
    (P : Measure Ω) (L U : ℕ → Ω → ℝ)
    (hL : ∀ n, Measurable (L n)) (hU : ∀ n, Measurable (U n))
    (hAnti : ∀ᵐ ω ∂P, Antitone (fun n => L n ω))
    (C : ℝ≥0∞) (hC : C < ∞)
    (hNet : ∀ m n, m ≤ n →
      (∫⁻ ω, ENNReal.ofReal |(L m ω-L n ω)-(U m ω-U n ω)| ∂P) ≤ C) :
    ∀ᵐ ω ∂P, (∃ m, ∀ n, m ≤ n → U n ω = U m ω) →
      BddBelow (range (fun n => L n ω)) := by
  have hEach := fun m => ae_bddBelow_of_opposite_constant_after P L U hL hU hAnti C hC hNet m
  filter_upwards [ae_all_iff.mpr hEach] with ω hω hConst
  obtain ⟨m,hm⟩ := hConst
  exact hω m hm

/-- Both separate conclusions hold on one common full-measure event.
Net control alone is used only where the opposite individual tail is
actually constant; no synchronous divergent pushes are discarded. -/
theorem ae_bddBelow_both_of_opposite_constant_tail_of_net_moment
    (P : Measure Ω) (L U : ℕ → Ω → ℝ)
    (hL : ∀ n, Measurable (L n)) (hU : ∀ n, Measurable (U n))
    (hAntiL : ∀ᵐ ω ∂P, Antitone (fun n => L n ω))
    (hAntiU : ∀ᵐ ω ∂P, Antitone (fun n => U n ω))
    (C : ℝ≥0∞) (hC : C < ∞)
    (hNet : ∀ m n, m ≤ n →
      (∫⁻ ω, ENNReal.ofReal |(L m ω-L n ω)-(U m ω-U n ω)| ∂P) ≤ C) :
    ∀ᵐ ω ∂P,
      ((∃ m, ∀ n, m ≤ n → U n ω = U m ω) → BddBelow (range (fun n => L n ω))) ∧
      ((∃ m, ∀ n, m ≤ n → L n ω = L m ω) → BddBelow (range (fun n => U n ω))) := by
  have hSwap : ∀ m n, m ≤ n →
      (∫⁻ ω, ENNReal.ofReal |(U m ω-U n ω)-(L m ω-L n ω)| ∂P) ≤ C := by
    intro m n hmn
    have he : (fun ω => ENNReal.ofReal |(U m ω-U n ω)-(L m ω-L n ω)|) =
        (fun ω => ENNReal.ofReal |(L m ω-L n ω)-(U m ω-U n ω)|) :=
      funext fun ω => congrArg ENNReal.ofReal (abs_sub_comm _ _)
    rw [he]
    exact hNet m n hmn
  exact (ae_bddBelow_of_opposite_constant_tail_of_net_moment P L U hL hU hAntiL C hC hNet).and
    (ae_bddBelow_of_opposite_constant_tail_of_net_moment P U L hU hL hAntiU C hC hSwap)

/-- Equivalent formulation using ordinary eventual equality to a real
constant, without a prescribed or deterministic anchor index. -/
theorem ae_bddBelow_both_of_opposite_eventually_constant_of_net_moment
    (P : Measure Ω) (L U : ℕ → Ω → ℝ)
    (hL : ∀ n, Measurable (L n)) (hU : ∀ n, Measurable (U n))
    (hAntiL : ∀ᵐ ω ∂P, Antitone (fun n => L n ω))
    (hAntiU : ∀ᵐ ω ∂P, Antitone (fun n => U n ω))
    (C : ℝ≥0∞) (hC : C < ∞)
    (hNet : ∀ m n, m ≤ n →
      (∫⁻ ω, ENNReal.ofReal |(L m ω-L n ω)-(U m ω-U n ω)| ∂P) ≤ C) :
    ∀ᵐ ω ∂P,
      ((∃ c : ℝ, ∀ᶠ n in atTop, U n ω = c) → BddBelow (range (fun n => L n ω))) ∧
      ((∃ c : ℝ, ∀ᶠ n in atTop, L n ω = c) → BddBelow (range (fun n => U n ω))) := by
  have hConvert (V : ℕ → ℝ) : (∃ c : ℝ, ∀ᶠ n in atTop, V n = c) →
      ∃ m, ∀ n, m ≤ n → V n = V m := by
    rintro ⟨c,hc⟩
    obtain ⟨m,hm⟩ := eventually_atTop.1 hc
    exact ⟨m,fun n hn => (hm n hn).trans (hm m le_rfl).symm⟩
  filter_upwards [ae_bddBelow_both_of_opposite_constant_tail_of_net_moment
    P L U hL hU hAntiL hAntiU C hC hNet] with ω hω
  exact ⟨fun h => hω.1 (hConvert _ h),fun h => hω.2 (hConvert _ h)⟩

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
