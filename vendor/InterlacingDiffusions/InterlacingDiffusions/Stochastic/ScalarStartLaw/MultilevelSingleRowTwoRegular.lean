module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSingleRowAssembly
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomPhysicalTwoRegular

/-! The single-row case when both physical endpoints reflect. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ScalarTwoRegularSiegmundFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) μ}
  {a b : ℝ → ℝ} {l u : ℝ} {D : ScalarTwoRegularExtension a b l u}

/-- Proposition 3.1 when the only row reflects at both finite regular
endpoints. Natural-scale restart applies to the supplied physical
equation with the original coefficients and both fixed walls. -/
theorem proposition31_single_row_twoRegular
    (F : ScalarTwoRegularSiegmundFamily μ B hB ℱ hBa hind D) (hlu : l < u)
    (hNull : ∀ A : Set Ω, μ A = 0 → MeasurableSet[ℱ 0] A)
    (z : ∀ n, GTInteriorRow (Ioo l u) n)
    (K : ∀ n, MarkovTransitionFamily (GTInteriorRow (Ioo l u) n))
    (hK : ∀ s t, s ≤ t → (K 0).kernel s t =
      (F.physicalBottomTransitions hlu hNull ⟨(z 0).val 0,(z 0).property.2 0⟩).kernel s t)
    (link : ∀ n, Kernel (GTInteriorRow (Ioo l u) (n+1)) (GTInteriorRow (Ioo l u) n))
    (ν : Measure (GTInteriorRow (Ioo l u) 0))
    (X : ∀ n, ℝ≥0 → Ω → GTPhysicalRow n) (hX : ∀ n t, StronglyMeasurable (X n t))
    (hXa : StronglyAdapted ℱ (X 0))
    (hXi : ∀ᵐ ω ∂μ, X 0 0 ω 0 ∈ Ioo l u)
    (hStart : μ.map (gtObserve z X 0 0) = ν)
    (hEq : ∀ T : ℝ≥0, ∃ U : FixedWallPrefixEquation μ B hB ℱ hBa hind
      (fun r => Real.sqrt (2*a r)) b l u T,
      ∀ᵐ ω ∂μ, ∀ t ≤ T, U.path t ω = X 0 t ω 0) :
    GTProposition31Conclusion (μ := μ) z K link 0 ν X hX := by
  let S (t : ℝ≥0) (ω : Ω) := projIcc l u hlu.le (X 0 t ω 0)
  have hS t : Measurable[ℱ t] (S t) := continuous_projIcc.measurable.comp
    ((measurable_pi_apply 0).comp (hXa t).measurable)
  have hRead (t : ℝ≥0) : ∀ᵐ ω ∂μ, (S t ω).val = X 0 t ω 0 := by
    obtain ⟨U,hU⟩ := hEq t
    filter_upwards [hU,U.lower_bound,U.upper_bound] with ω hu hl hr
    have h := hu t le_rfl
    have hX : X 0 t ω 0 ∈ Icc l u := h ▸ ⟨hl t le_rfl,hr t le_rfl⟩
    exact congrArg Subtype.val (projIcc_of_mem hlu.le hX)
  have hSInit : ∀ᵐ ω ∂μ, (S 0 ω).val ∈ Ioo l u := by
    filter_upwards [hXi,hRead 0] with ω h hr
    exact hr ▸ h
  apply proposition31_single_row_of_physical_restart z isOpen_Ioo Ioo_subset_Icc_self K link
    ν X hX hStart ℱ hXa S hS hRead hSInit (F.originalTwoRegularScalarTransitions hlu hNull)
    (F.physicalBottomTransitions_interior_support hlu hNull) hK
  intro s t hst A hA
  let d := t-s
  have hd : s+d = t := add_tsub_cancel_of_le hst
  obtain ⟨U,hU⟩ := hEq (s+d)
  have hRest := (F.reflectedTimeLaw_measurable_and_supplied_restart_of_regular hlu hNull d).2 s U A hA
  have hAgree r (hr : r ≤ s+d) : projIcc l u hlu.le ∘ U.path r =ᵐ[μ.restrict A] S r :=
    ae_restrict_of_ae (hU.mono fun _ h => congrArg (projIcc l u hlu.le) (h r hr))
  rw [Measure.map_congr (hAgree s le_self_add),Measure.map_congr (hAgree (s+d) le_rfl)] at hRest
  rw [hd] at hRest
  exact hRest

end InterlacingDiffusions.Stochastic.ScalarStartLaw
