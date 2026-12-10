module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelReferenceInduction

/-! Finite reference induction retaining a certificate for every actual adjacent pair. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal
open InterlacingDiffusions InterlacingDiffusions.Stochastic
  InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace HuaPickrell.Multilevel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {I : Set ℝ}
  {B : ∀ n, Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ n i, IsBrownianReal (B n i) μ}
  {hBa : ∀ n i, StronglyAdapted ℱ (B n i)}
  {hind : ∀ n i r t, r ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B n i t ω - B n i r ω) inferInstance) (ℱ r) μ}

set_option backward.isDefEq.respectTransparency false in
/-- In addition to the original source reference, preserve a certificate of
both actual rows at every completed adjacent step. -/
theorem exists_gtReference_with_pair_of_step
    (z : ∀ n, GTInteriorRow I n) (hI : IsOpen I)
    (K : ∀ n, MarkovTransitionFamily (GTInteriorRow I n))
    (link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n))
    (ξ : ∀ n, Ω → GTInteriorRow I n) (noise : ∀ n, Ω → GTPhysicalPath n)
    (C : ℕ → MultilevelUpperCoefficients) (N : ℕ)
    (pair : ∀ n, GTLiveReferenceRow μ ℱ n → GTLiveReferenceRow μ ℱ (n+1) → Prop)
    (base : GTLiveReferenceRow μ ℱ 0) (hBase : GTReferenceRowContract z hI K ξ N 0 base)
    (hFactor : GTInitialPathFactor ξ noise base) (hCausal : GTReferenceBottomCausal (z 0) base B)
    (step : ∀ n < N, ∀ L : GTLiveReferenceRow μ ℱ n,
      GTReferenceRowContract z hI K ξ N n L → GTInitialPathFactor ξ noise L →
      ∃ U : GTReferenceUpperStep (B := B) (hB := hB) (hBa := hBa) (hind := hind)
        z hI K link ξ noise C N n L, pair n L U.upper) :
    ∃ X : GTReferenceFamily μ ℱ,
      X 0 = base ∧
      GTReferenceThrough (B := B) (hB := hB) (hBa := hBa) (hind := hind)
        z hI K link ξ noise C N N X ∧
      ∀ n < N, pair n (X n) (X (n+1)) := by
  classical
  have hInd (k : ℕ) (hk : k ≤ N) : ∃ X : GTReferenceFamily μ ℱ,
      X 0 = base ∧
      GTReferenceThrough (B := B) (hB := hB) (hBa := hBa) (hind := hind)
        z hI K link ξ noise C N k X ∧
      ∀ n < k, pair n (X n) (X (n+1)) := by
    induction k with
    | zero =>
      let X : GTReferenceFamily μ ℱ := Function.update
        (fun n => GTLiveReferenceRow.const (P := μ) (ℱ := ℱ) (z n).val) 0 base
      have h₀ : X 0 = base := Function.update_self _ _ _
      have hVac {q : ℕ → Prop} (n : ℕ) (h : n < 0) : q n := (Nat.not_lt_zero n h).elim
      refine ⟨X, h₀, ⟨?_, ?_, h₀.symm ▸ hCausal, hVac, hVac, hVac, hVac⟩, hVac⟩
      · intro n hn
        obtain rfl := Nat.eq_zero_of_le_zero hn
        exact h₀.symm ▸ hBase
      · intro n hn
        obtain rfl := Nat.eq_zero_of_le_zero hn
        exact h₀.symm ▸ hFactor
    | succ k ih =>
      obtain ⟨X, h₀, H, hPair⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨U, hU⟩ := step k (Nat.lt_of_succ_le hk) (X k) (H.row k le_rfl) (H.factor k le_rfl)
      let Y := Function.update X (k+1) U.upper
      have hOld (n : ℕ) (hn : n ≤ k) : Y n = X n :=
        Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le hn)) _ _
      have hNew : Y (k+1) = U.upper := Function.update_self _ _ _
      refine ⟨Y, (hOld 0 (Nat.zero_le k)).trans h₀,
        append_gtReference z hI K link ξ noise C N k X H U, ?_⟩
      intro n hn
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with he | h
      · subst n
        rwa [hOld k le_rfl, hNew]
      · rw [hOld n h.le, hOld (n+1) (Nat.succ_le_of_lt h)]
        exact hPair n h
  exact hInd N le_rfl

end HuaPickrell.Multilevel
