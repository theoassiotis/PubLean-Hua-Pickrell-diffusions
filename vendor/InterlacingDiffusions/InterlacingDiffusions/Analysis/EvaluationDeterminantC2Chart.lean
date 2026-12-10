module

public import InterlacingDiffusions.Analysis.ConfluentWronskianLimit
public import InterlacingDiffusions.Analysis.ScalarDiffusionC2Extension

/-! Exact C² representatives of the physical determinant on compact
interior scalar charts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Matrix
open scoped Topology BigOperators

namespace InterlacingDiffusions

theorem contDiff_evaluationDeterminant {n : ℕ} {g : Fin n → ℝ → ℝ}
    (hg : ∀ j, ContDiff ℝ 2 (g j)) : ContDiff ℝ 2 (evaluationDeterminant g) := by
  have he : evaluationDeterminant g = fun z =>
      ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, g i (z (σ i)) := by
    funext z
    exact Matrix.det_apply _
  rw [he]
  apply ContDiff.sum
  intro σ _
  apply ContDiff.const_smul
  apply contDiff_prod
  intro i _
  exact (hg i).comp (contDiff_apply ℝ (fun _ => ℝ) (σ i))

/-- There is one globally C² function with the same local jets as the
original determinant at every vector in the chosen compact chart. -/
theorem exists_evaluationDeterminant_C2_chart_extension {n : ℕ}
    (g : Fin n → ℝ → ℝ) {U : Set ℝ} (hU : IsOpen U)
    (hg : ∀ j, ContDiffOn ℝ 2 (g j) U)
    {l u : ℝ} (hlu : l ≤ u) (hseg : Icc l u ⊆ U) :
    ∃ H : (Fin n → ℝ) → ℝ, ContDiff ℝ 2 H ∧
      ∀ z : Fin n → ℝ, (∀ i, z i ∈ Icc l u) → H =ᶠ[𝓝 z] evaluationDeterminant g := by
  have hExtend (j : Fin n) := exists_scalar_C2_segment_extension hU (hg j) hlu hseg
  choose G hG _ _ hEq using hExtend
  refine ⟨evaluationDeterminant G,contDiff_evaluationDeterminant hG,?_⟩
  intro z hz
  have he (i j : Fin n) : ∀ᶠ v : Fin n → ℝ in 𝓝 z, G j (v i) = g j (v i) :=
    (continuous_apply i).continuousAt.eventually (hEq j (z i) (hz i))
  have hAll : ∀ᶠ v : Fin n → ℝ in 𝓝 z, ∀ i j, G j (v i) = g j (v i) :=
    eventually_all.mpr fun i => eventually_all.mpr (he i)
  filter_upwards [hAll] with v hv
  apply congrArg Matrix.det
  ext i j
  exact hv i j

/-- In rank at least three the actual Appendix starting jets already
provide a common open interval of C² determinant columns. -/
theorem exists_open_C2_chart_of_evaluationDeterminant_jets {n : ℕ} (hn : 3 ≤ n)
    (g : Fin n → ℝ → ℝ) {x : ℝ}
    (hg : ∀ j, ContDiffAt ℝ (n-1 : ℕ) (g j) x) :
    ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ ∀ j, ContDiffOn ℝ 2 (g j) U := by
  have h₂ (j : Fin n) : ContDiffAt ℝ 2 (g j) x := by
    apply (hg j).of_le
    exact_mod_cast (show 2 ≤ n-1 by omega)
  have hA (j : Fin n) : ∀ᶠ r in 𝓝 x, ContDiffAt ℝ 2 (g j) r :=
    (h₂ j).eventually (by norm_num)
  have hAll : ∀ᶠ r in 𝓝 x, ∀ j, ContDiffAt ℝ 2 (g j) r := eventually_all.mpr hA
  obtain ⟨U,hSub,hU,hx⟩ := mem_nhds_iff.mp hAll
  exact ⟨U,hU,hx,fun j r hr => (hSub hr j).contDiffWithinAt⟩

end InterlacingDiffusions
