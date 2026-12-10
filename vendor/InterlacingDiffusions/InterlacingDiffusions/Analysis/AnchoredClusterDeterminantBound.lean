module

public import InterlacingDiffusions.Analysis.ConfluentWronskianLimit

/-! A single detached evaluation row with the remaining coordinates
approaching an interior cluster. Cofactor expansion puts the detached
row outside the local divided-difference estimates. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Matrix
open scoped BigOperators Topology

namespace InterlacingDiffusions

/-- The first row is supplied freely, and the remaining rows evaluate
the same functions at coordinates in the cluster. -/
def anchoredEvaluationDeterminant {n : ℕ}
    (g : Fin (n+1) → ℝ → ℝ) (v : Fin (n+1) → ℝ) (x : Fin n → ℝ) : ℝ :=
  (of (fun i j => Fin.cases (v j) (fun k => g j (x k)) i)).det

/-- The Wronskian with the freely supplied first row and the successive
cluster derivatives in its remaining rows. -/
def anchoredDerivativeDeterminant {n : ℕ}
    (g : Fin (n+1) → ℝ → ℝ) (v : Fin (n+1) → ℝ) (x₀ : ℝ) : ℝ :=
  (of (fun i j => Fin.cases (v j) (fun k : Fin n => iteratedDeriv k.val (g j) x₀) i)).det

private theorem anchoredEvaluationDeterminant_eq_cofactor_sum {n : ℕ}
    (g : Fin (n+1) → ℝ → ℝ) (v : Fin (n+1) → ℝ) (x : Fin n → ℝ) :
    anchoredEvaluationDeterminant g v x = ∑ j : Fin (n+1), (-1 : ℝ) ^ j.val * v j *
      evaluationDeterminant (fun k => g (j.succAbove k)) x := by
  rw [anchoredEvaluationDeterminant, Matrix.det_succ_row_zero]
  rfl

private theorem anchoredDerivativeDeterminant_eq_cofactor_sum {n : ℕ}
    (g : Fin (n+1) → ℝ → ℝ) (v : Fin (n+1) → ℝ) (x₀ : ℝ) :
    anchoredDerivativeDeterminant g v x₀ = ∑ j : Fin (n+1), (-1 : ℝ) ^ j.val * v j *
      derivativeDeterminant (fun k => g (j.succAbove k)) x₀ := by
  rw [anchoredDerivativeDeterminant, Matrix.det_succ_row_zero]
  rfl

/-- Normalizing the clustered rows by their own Vandermonde gives the
anchored Wronskian. The detached row may also vary and approach any
finite vector. -/
theorem tendsto_anchoredEvaluationDeterminant_div_vandermonde {n : ℕ}
    {g : Fin (n+1) → ℝ → ℝ} {v₀ : Fin (n+1) → ℝ} {x₀ : ℝ}
    (hg : ∀ j, ContDiffAt ℝ (n-1 : ℕ) (g j) x₀) :
    Tendsto (fun p : (Fin (n+1) → ℝ) × (Fin n → ℝ) =>
      anchoredEvaluationDeterminant g p.1 p.2 / vandermonde p.2)
      (𝓝 v₀ ×ˢ coalescingStarts n x₀)
      (𝓝 (anchoredDerivativeDeterminant g v₀ x₀ / coalescenceFactorials n)) := by
  simp only [anchoredEvaluationDeterminant_eq_cofactor_sum,
    anchoredDerivativeDeterminant_eq_cofactor_sum, Finset.sum_div, mul_div_assoc]
  apply tendsto_finsetSum
  intro j _
  have hv : Tendsto (fun p : (Fin (n+1) → ℝ) × (Fin n → ℝ) => p.1 j)
      (𝓝 v₀ ×ˢ coalescingStarts n x₀) (𝓝 (v₀ j)) :=
    ((continuous_apply j).continuousAt (x := v₀)).tendsto.comp tendsto_fst
  have hx := (tendsto_evaluationDeterminant_div_vandermonde
    (g := fun k : Fin n => g (j.succAbove k)) (x := x₀) (fun k => hg _)).comp (tendsto_snd (f := 𝓝 v₀))
  exact ((tendsto_const_nhds (x := (-1 : ℝ) ^ j.val)).mul hv).mul hx

/-- Near the cluster, the sole contribution of the detached row to the
absolute determinant bound is the sum of its absolute entries. The
constant and neighborhood are uniform over the detached row. -/
theorem exists_anchoredEvaluationDeterminant_le_vandermonde {n : ℕ}
    {g : Fin (n+1) → ℝ → ℝ} {x₀ : ℝ}
    (hg : ∀ j, ContDiffAt ℝ (n-1 : ℕ) (g j) x₀) :
    ∃ C > 0, ∃ ε > 0, ∀ x : Fin n → ℝ, StrictMono x → (∀ j, |x j-x₀| ≤ ε) →
      ∀ v : Fin (n+1) → ℝ,
        |anchoredEvaluationDeterminant g v x| ≤ C * (∑ j, |v j|) * vandermonde x := by
  let A (j : Fin (n+1)) := derivativeDeterminant (fun k : Fin n => g (j.succAbove k)) x₀ /
    coalescenceFactorials n
  let C := (∑ j, |A j|) + 1
  have hC₀ : 0 ≤ ∑ j, |A j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC : 0 < C := by dsimp [C]; linarith
  have hMinor (j : Fin (n+1)) :
      ∀ᶠ x in coalescingStarts n x₀,
        |evaluationDeterminant (fun k : Fin n => g (j.succAbove k)) x / vandermonde x| ≤ C := by
    have ht := tendsto_evaluationDeterminant_div_vandermonde
      (g := fun k : Fin n => g (j.succAbove k)) (x := x₀) (fun k => hg _)
    have ha : |A j| ≤ ∑ k, |A k| :=
      Finset.single_le_sum (fun k _ => abs_nonneg (A k)) (Finset.mem_univ j)
    have hlt : |A j| < C := ha.trans_lt (lt_add_one _)
    exact ((continuous_abs.continuousAt (x := A j)).tendsto.comp ht).eventually_le_const hlt
  have hAll : ∀ᶠ x in coalescingStarts n x₀, ∀ j : Fin (n+1),
      |evaluationDeterminant (fun k : Fin n => g (j.succAbove k)) x / vandermonde x| ≤ C :=
    eventually_all.mpr hMinor
  obtain ⟨U,hU,hGood⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hAll
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨C,hC,r/2,by positivity,?_⟩
  intro x hx hNear v
  have hxBall : x ∈ Metric.ball (fun _ : Fin n => x₀) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖x - (fun _ : Fin n => x₀)‖ ≤ r/2 :=
      (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ r/2)).2 (fun j => by
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using hNear j)
    exact hnorm.trans_lt (by linarith)
  have hBounds := hGood ⟨hBall hxBall,hx⟩
  have hV := vandermonde_pos hx
  have hEach (j : Fin (n+1)) :
      |evaluationDeterminant (fun k : Fin n => g (j.succAbove k)) x| ≤ C * vandermonde x := by
    have h := hBounds j
    rw [abs_div, abs_of_pos hV] at h
    exact (div_le_iff₀ hV).mp h
  rw [anchoredEvaluationDeterminant_eq_cofactor_sum]
  calc
    _ ≤ ∑ j : Fin (n+1), |(-1 : ℝ)^j.val * v j *
        evaluationDeterminant (fun k => g (j.succAbove k)) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (n+1), |v j| * (C * vandermonde x) := by
      apply Finset.sum_le_sum
      intro j _
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact mul_le_mul_of_nonneg_left (hEach j) (abs_nonneg _)
    _ = C * (∑ j, |v j|) * vandermonde x := by
      rw [← Finset.sum_mul]
      ring

/-- The detached row of an ordinary evaluation determinant can stay
outside the chart used to bound the clustered rows. -/
theorem exists_evaluationDeterminant_le_firstRow_mul_clusterVandermonde {n : ℕ}
    {g : Fin (n+1) → ℝ → ℝ} {x₀ : ℝ}
    (hg : ∀ j, ContDiffAt ℝ (n-1 : ℕ) (g j) x₀) :
    ∃ C > 0, ∃ ε > 0, ∀ y : Fin (n+1) → ℝ, StrictMono (fun i : Fin n => y i.succ) →
      (∀ i : Fin n, |y i.succ-x₀| ≤ ε) →
      |evaluationDeterminant g y| ≤ C * (∑ j, |g j (y 0)|) *
        vandermonde (fun i : Fin n => y i.succ) := by
  obtain ⟨C,hC,ε,hε,h⟩ := exists_anchoredEvaluationDeterminant_le_vandermonde hg
  refine ⟨C,hC,ε,hε,fun y hy hy₀ => ?_⟩
  have he : evaluationDeterminant g y =
      anchoredEvaluationDeterminant g (fun j => g j (y 0)) (fun i : Fin n => y i.succ) := by
    unfold evaluationDeterminant anchoredEvaluationDeterminant
    congr 1
    ext i j
    refine Fin.cases ?_ (fun k => ?_) i <;> rfl
  rw [he]
  exact h _ hy hy₀ _

/-- A positive evaluation determinant with nonzero Wronskian bounds the
full starting Vandermonde below near the strict coincidence limit. -/
theorem eventually_mul_vandermonde_le_evaluationDeterminant {n : ℕ}
    {g : Fin n → ℝ → ℝ} {x₀ : ℝ}
    (hg : ∀ j, ContDiffAt ℝ (n-1 : ℕ) (g j) x₀) (hW : derivativeDeterminant g x₀ ≠ 0)
    (hPos : ∀ᶠ x in coalescingStarts n x₀, 0 < evaluationDeterminant g x) :
    ∃ C > 0, ∀ᶠ x in coalescingStarts n x₀, C * vandermonde x ≤ evaluationDeterminant g x := by
  let L := derivativeDeterminant g x₀ / coalescenceFactorials n
  letI := coalescingStarts_neBot n x₀
  have hT : Tendsto (fun x => evaluationDeterminant g x / vandermonde x)
      (coalescingStarts n x₀) (𝓝 L) := tendsto_evaluationDeterminant_div_vandermonde hg
  have hNonneg : 0 ≤ L := by
    apply ge_of_tendsto hT
    filter_upwards [hPos,eventually_coalescingStarts_strictMono (n := n) x₀] with x hDet hStrip
    exact div_nonneg hDet.le (vandermonde_pos hStrip).le
  have hL : 0 < L := lt_of_le_of_ne hNonneg
    (div_ne_zero hW (coalescenceFactorials_pos n).ne').symm
  refine ⟨L/2,by positivity,?_⟩
  have hNear := hT.eventually_const_le (show L/2 < L by linarith)
  filter_upwards [hNear,eventually_coalescingStarts_strictMono (n := n) x₀] with x hDet hx
  exact (le_div_iff₀ (vandermonde_pos hx)).mp hDet

end InterlacingDiffusions
