module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSingleRowAssembly
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomPhysicalNonregular

/-! The original single row with two inaccessible endpoints. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B μ} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) μ}
  {a b : ℝ → ℝ} {I : Set ℝ} {c k v : ℝ} {D : ScalarInteriorExhaustion I c}

/-- Proposition 3.1 when the only row has two inaccessible endpoints.
The scalar lifetime and the supplied physical equation use (R) and the
actual Feller boundary conditions. -/
theorem proposition31_single_row_nonregular
    (F : LifetimeScalarKernelFamily a b D hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) (hk : 0 < k) (hv : v ∈ I)
    (hL : scalarFellerLowerSigma a b I c k v = ⊤)
    (hU : scalarFellerUpperSigma a b I c k v = ⊤)
    (hNull : ∀ A : Set Ω, MeasurableSet A → μ A = 0 → MeasurableSet[ℱ 0] A)
    (z : ∀ n, GTInteriorRow I n)
    (K : ∀ n, MarkovTransitionFamily (GTInteriorRow I n))
    (hK : ∀ s t, s ≤ t → (K 0).kernel s t = scalarBottomRowKernel (F.interiorTransition R (t-s)))
    (link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n))
    (ν : Measure (GTInteriorRow I 0))
    (X : ∀ n, ℝ≥0 → Ω → GTPhysicalRow n) (hX : ∀ n t, StronglyMeasurable (X n t))
    (hXa : StronglyAdapted ℱ (X 0))
    (ξ : Ω → I) (hξ : Measurable[ℱ 0] ξ)
    (hInit : ∀ᵐ ω ∂μ, X 0 0 ω 0 = (ξ ω).val)
    (hStart : μ.map (gtObserve z X 0 0) = ν)
    (hEq : ∀ T : ℝ≥0, ∃ U : UnreflectedPrefixEquation μ B hB ℱ hBa hind
      (fun r => Real.sqrt (2*a r)) b (fun _ => T),
      ∀ᵐ ω ∂μ, ∀ t ≤ T, U.path t ω = X 0 t ω 0) :
    GTProposition31Conclusion (μ := μ) z K link 0 ν X hX := by
  let hOne := bottomInteriorTransition_mass_one_of_both_inaccessible F R hc hk hv hL hU
  let S := (exists_randomInitialBottomLifetime F R hNull ξ hξ).some
  let p₀ : I := ⟨(z 0).val 0,(z 0).property.2 0⟩
  let M := interiorScalarTransitionFamily F R hNull hOne
  have hAgree (T : ℝ≥0) : ∀ᵐ ω ∂μ, ∀ t ≤ T, S.path t ω = X 0 t ω 0 := by
    obtain ⟨U,hU⟩ := hEq T
    let q := fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ)
    have hq (ω : Ω) : boundedClosedExitTime q T ω = T := by
      apply le_antisymm (boundedClosedExitTime_le q T ω)
      by_contra! h
      exact not_le_of_gt zero_lt_one (boundedClosedExitTime_touch _ _ _ continuous_const h)
    let V := U.scalarRestrict (boundedClosedExitTime q T)
      (Eventually.of_forall fun ω => boundedClosedExitTime_le q T ω)
    have hV₀ : V.path 0 =ᵐ[μ] fun ω => (ξ ω).val := by
      filter_upwards [hU,hInit] with ω hu h0
      exact (hu 0 bot_le).trans h0
    have he := S.supplied_agreement q T (fun _ => stronglyMeasurable_const)
      (Eventually.of_forall fun _ => continuous_const) V hV₀
    filter_upwards [he,hU,S.ae_lifetime_eq_top hOne] with ω he hU hl t ht
    exact (he t (ht.trans_eq (hq ω).symm) (hl ▸ WithTop.coe_lt_top t)).symm.trans (hU t ht)
  refine proposition31_single_row_of_physical_restart z R.isOpen (Subset.rfl (s := I)) K link
    ν X hX hStart ℱ hXa (S.observation p₀)
    (fun t => (S.observation_adapted p₀ t).measurable) ?_
    (Eventually.of_forall fun ω => (S.observation p₀ 0 ω).property) M
    (fun _ _ _ _ => Eventually.of_forall fun y => y.property) ?_ ?_
  · intro t
    filter_upwards [S.ae_observation_coe p₀ hOne,hAgree t] with ω hS hX
    exact (hS t).trans (hX t le_rfl)
  · intro s t hst
    let e := scalarBottomRowEquiv I
    have he : physicalBottomInclude (Subset.rfl (s := I)) = e.symm := rfl
    have hObs : physicalBottomObserve (J := I) p₀ = e := by
      funext y
      apply Subtype.ext
      funext i
      exact physicalBottomObserve_val_of_mem p₀ y y.property i
    rw [hK s t hst]
    change scalarBottomRowKernel (F.interiorTransition R (t-s)) =
      ((F.interiorTransition R (t-s)).comap _ _).map (physicalBottomObserve (J := I) p₀)
    ext1 x
    simp only [hObs,scalarBottomRowKernel,Kernel.map_apply _ e.measurable,Kernel.comap_apply,he,e]
  · intro s t hst A hA
    have h := S.observation_restart p₀ hOne s (t-s) hA
    rw [add_tsub_cancel_of_le hst] at h
    exact h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
