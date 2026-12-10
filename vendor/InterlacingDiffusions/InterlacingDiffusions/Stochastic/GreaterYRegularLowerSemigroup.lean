module

public import InterlacingDiffusions.Stochastic.GreaterYRegularLowerKernel

/-! Borel sub-Markov and Chapman--Kolmogorov properties of the physical
greater-Y lower collision-killed transition. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.PhysicalReflectedLowerRow
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a d : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a d l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
  (hlu : l < u) (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hd : LipschitzOnWith L d (Ioo l u))
  (R : ScalarDiffusionRegularOn a d (Ioo l u)) {n : ℕ}

local notation "Row" => (Fin (n+1) → ℝ)
local notation "Physical" => interiorStrictChamber (Icc l u) (n+1)
local notation "Interior" => interiorStrictChamber (Ioo l u) (n+1)
local notation "K" => killedKernel (n := n) F hlu hNull L hd R
local notation "Kc" => F.actualTwoRegularUpperKernel (m := n+1) hlu hNull L hd R

theorem killedKernel_eq_map_closedKernel (t : ℝ≥0) (x : Physical) :
    K t x.val = Measure.map Subtype.val (Kc t x) := by
  classical
  rcases eq_zero_or_pos t with rfl | ht
  · simp only [killedKernel_zero,F.actualTwoRegularUpperKernel_zero hlu hNull L hd R,
      Kernel.id_apply,Measure.map_dirac]
  · rw [killedKernel,ite_eq_left ht,Kernel.coe_mk,Set.piecewise_eq_of_mem _ _ _ x.property]
    exact (F.map_actualTwoRegularUpperKernel_eq_ambient hlu hNull L hd R ht x).symm

/-- The literal reflected lower determinant is nonnegative at every
strict interior terminal, including starts on either reflecting wall. -/
theorem density_nonneg {t : ℝ≥0} (ht : 0 < t) (x : Physical) (z : Interior) :
    0 ≤ determinantKernel (F.reflectedLebesgueDensity hlu hNull L hd R t) x.val z.val :=
  F.actualTwoRegularUpperDensity_nonneg hlu hNull L hd R ht x z

theorem killedKernel_apply_univ_le_one (t : ℝ≥0) (x : Row) : K t x univ ≤ 1 := by
  classical
  rcases eq_zero_or_pos t with rfl | ht
  · simp only [killedKernel_zero,Kernel.id_apply,Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ,Pi.one_apply,le_rfl]
  by_cases hx : x ∈ Physical
  · rw [killedKernel_eq_map_closedKernel F hlu hNull L hd R t ⟨x,hx⟩,
      Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ]
    exact F.actualTwoRegularUpperKernel_apply_univ_le_one hlu hNull L hd R t ⟨x,hx⟩
  · simp only [killedKernel,ite_eq_left ht,Kernel.coe_mk,Set.piecewise_eq_of_notMem _ _ _ hx,
      Measure.coe_zero,Pi.zero_apply,zero_le]

theorem killedKernel_isFinite (t : ℝ≥0) : IsFiniteKernel (K t) :=
  ⟨⟨1, ENNReal.one_lt_top,killedKernel_apply_univ_le_one F hlu hNull L hd R t⟩⟩

/-- The same physical lower transition composes at all times, including
zero. The ambient zero extension uses only strict physical starts. -/
theorem killedKernel_add (s t : ℝ≥0) : K (s+t) = K t ∘ₖ K s := by
  classical
  rcases eq_zero_or_pos s with rfl | hs
  · rw [zero_add,killedKernel_zero,Kernel.comp_id]
  rcases eq_zero_or_pos t with rfl | ht
  · rw [add_zero,killedKernel_zero,Kernel.id_comp]
  ext1 x
  by_cases hx : x ∈ Physical
  · let z : Physical := ⟨x,hx⟩
    have hMap (r : ℝ≥0) (w : Physical) : (Kc r w).map Subtype.val = K r w.val :=
      (killedKernel_eq_map_closedKernel F hlu hNull L hd R r w).symm
    rw [← hMap (s+t) z,F.actualTwoRegularUpperKernel_add hlu hNull L hd R s t,
      Kernel.comp_apply,Measure.map_bind (Kc t).measurable.aemeasurable measurable_subtype_coe.aemeasurable,
      Kernel.comp_apply,← hMap s z,
      Measure.bind_map measurable_subtype_coe.aemeasurable (K t).measurable.aemeasurable]
    exact Measure.bind_congr_right (Eventually.of_forall fun w => hMap t w)
  · have hZero (r : ℝ≥0) (hr : 0 < r) : K r x = 0 := by
      simp only [killedKernel,ite_eq_left hr,Kernel.coe_mk,Set.piecewise_eq_of_notMem _ _ _ hx]
    rw [hZero (s+t) (add_pos hs ht),Kernel.comp_apply,hZero s hs,Measure.bind_zero_left]

end InterlacingDiffusions.Stochastic.PhysicalReflectedLowerRow
