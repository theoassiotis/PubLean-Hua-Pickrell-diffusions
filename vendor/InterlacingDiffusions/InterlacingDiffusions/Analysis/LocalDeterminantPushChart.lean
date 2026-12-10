module

public import InterlacingDiffusions.Analysis.EvaluationDeterminantC2Chart

/-! Nested physical charts around the confluent anchor. The outer
closed box fixes the jets, leaving an actual margin for the stopped
density at every point of the inner chart. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Metric
open scoped Topology

namespace InterlacingDiffusions

/-- Local (C^2) of the determinant columns gives one (C^2) representative
on nested closed intervals contained in any prescribed open neighborhood. -/
theorem exists_evaluationDeterminant_C2_nestedChart
    {n : ℕ} (g : Fin n → ℝ → ℝ) {x : ℝ}
    (hJet : ∀ j, ContDiffAt ℝ 2 (g j) x) {V : Set ℝ} (hV : IsOpen V) (hx : x ∈ V) :
    ∃ L l u U : ℝ, L < l ∧ l < x ∧ x < u ∧ u < U ∧ Icc L U ⊆ V ∧
      ∃ H : (Fin n → ℝ) → ℝ, ContDiff ℝ 2 H ∧
        ∀ y : Fin n → ℝ, (∀ i, y i ∈ Icc L U) → H =ᶠ[𝓝 y] evaluationDeterminant g := by
  have hA (j : Fin n) : ∀ᶠ r in 𝓝 x, ContDiffAt ℝ 2 (g j) r :=
    (hJet j).eventually (by norm_num)
  have hAll : {r : ℝ | ∀ j, ContDiffAt ℝ 2 (g j) r} ∈ 𝓝 x := eventually_all.mpr hA
  obtain ⟨O,hO',hO,hxO⟩ := _root_.mem_nhds_iff.mp hAll
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp ((hO.inter hV).mem_nhds ⟨hxO,hx⟩)
  let L := x-r/2
  let l := x-r/4
  let u := x+r/4
  let U := x+r/2
  have hSeg : Icc L U ⊆ O ∩ V := by
    intro z hz
    apply hBall
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    have hl : x-r/2 ≤ z := hz.1
    have hu : z ≤ x+r/2 := hz.2
    constructor <;> linarith
  have hLU : L ≤ U := by dsimp [L,U]; linarith
  have hC (j : Fin n) : ContDiffOn ℝ 2 (g j) O := fun z hz => (hO' hz j).contDiffWithinAt
  obtain ⟨H,hH,hRep⟩ := exists_evaluationDeterminant_C2_chart_extension g hO hC hLU
    (hSeg.trans inter_subset_left)
  refine ⟨L,l,u,U,?_,?_,?_,?_,hSeg.trans inter_subset_right,H,hH,hRep⟩ <;>
    dsimp [L,l,u,U] <;> linarith

end InterlacingDiffusions
