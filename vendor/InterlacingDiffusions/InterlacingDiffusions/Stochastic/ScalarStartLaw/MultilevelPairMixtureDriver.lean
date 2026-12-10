module

public import InterlacingDiffusions.Kernel.MarkovInitialMixtureInput
public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltBasis
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixtureIto

/-! The same raw product space and filtration carry the mixed law and
every conditional upper start. The complete lower input is independent
of the upper drivers and can be revealed at time zero on this basis. -/

@[expose] public section
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- Retain the initial upper state, sample the conditional lower input,
and attach the same independent law of the upper drivers. -/
def initialLowerDriverKernel {X L D : Type*}
    [MeasurableSpace X] [MeasurableSpace L] [MeasurableSpace D]
    (lower : Kernel X L) (drivers : Measure D) : Kernel X ((X × L) × D) :=
  (Kernel.id ×ₖ lower) ×ₖ Kernel.const X drivers

instance initialLowerDriverKernel_isMarkov {X L D : Type*}
    [MeasurableSpace X] [MeasurableSpace L] [MeasurableSpace D]
    (lower : Kernel X L) [IsMarkovKernel lower] (drivers : Measure D)
    [IsProbabilityMeasure drivers] : IsMarkovKernel (initialLowerDriverKernel lower drivers) := by
  unfold initialLowerDriverKernel
  infer_instance

/-- Exact conditional product at a fixed initial upper row. -/
theorem initialLowerDriverKernel_apply {X L D : Type*}
    [MeasurableSpace X] [MeasurableSpace L] [MeasurableSpace D]
    (lower : Kernel X L) [IsMarkovKernel lower] (drivers : Measure D)
    [IsProbabilityMeasure drivers] (x : X) :
    initialLowerDriverKernel lower drivers x = ((Measure.dirac x).prod (lower x)).prod drivers := by
  simp only [initialLowerDriverKernel,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply]

/-- Mixing independent-driver fibres leaves the driver law independent
of the entire initial and lower record. -/
theorem initialLowerDriverKernel_mixture {X L D : Type*}
    [MeasurableSpace X] [MeasurableSpace L] [MeasurableSpace D]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (lower : Kernel X L) [IsMarkovKernel lower] (drivers : Measure D)
    [IsProbabilityMeasure drivers] :
    initialLowerDriverKernel lower drivers ∘ₘ ν = (ν ⊗ₘ lower).prod drivers := by
  rw [Measure.compProd_eq_comp_prod]
  apply Measure.ext_prod
  intro U V hU hV
  rw [Measure.bind_apply (hU.prod hV) (Kernel.aemeasurable _),
    Measure.prod_prod,Measure.bind_apply hU (Kernel.aemeasurable _)]
  simp only [initialLowerDriverKernel,Kernel.prod_apply_prod,Kernel.const_apply]
  exact lintegral_mul_const _ ((Kernel.id ×ₖ lower).measurable_coe hU)

/-- On a raw product, enlarging the given driver filtration by the
entire independent input preserves the finite-vector driver data. This
filtration is the same for the mixed law and for each fixed fibre. -/
theorem initialProduct_driverVector_contract
    {L D ι : Type*} [MeasurableSpace L] {mD : MeasurableSpace D} [Fintype ι]
    (μ : Measure L) [IsProbabilityMeasure μ] (W : Measure D) [IsProbabilityMeasure W]
    (ℱ : Filtration ℝ≥0 mD) (B : ι → ℝ≥0 → D → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) W) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hV : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω i => B i t ω-B i s ω) inferInstance) (ℱ s) W)
    (hI : iIndepFun (fun i ω t => B i t ω) W) :
    let Dp (i : ι) (t : ℝ≥0) (p : L × D) := B i t p.2
    let 𝒢 := initialProductFiltration (A := L) ℱ
    (∀ i, IsBrownianReal (Dp i) (μ.prod W)) ∧
    (∀ i, StronglyAdapted 𝒢 (Dp i)) ∧
    (∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun p i => Dp i t p-Dp i s p) inferInstance) (𝒢 s) (μ.prod W)) ∧
    (∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun p => Dp i t p-Dp i s p) inferInstance) (𝒢 s) (μ.prod W)) ∧
    (∀ i j, i ≠ j → ∀ s t : ℝ≥0, s ≤ t →
      IndepFun (fun p => Dp i t p-Dp i s p) (fun p => Dp j t p-Dp j s p) (μ.prod W)) ∧
    (∀ i j, i ≠ j → ∀ s t : ℝ≥0, s ≤ t → Indep
      (MeasurableSpace.comap (fun p => (Dp i t p-Dp i s p,Dp j t p-Dp j s p)) inferInstance)
      (𝒢 s) (μ.prod W)) ∧
    iIndepFun (fun i p t => Dp i t p) (μ.prod W) ∧
    IndepFun (Prod.fst : L × D → L) (fun p i t => Dp i t p) (μ.prod W) := by
  intro Dp 𝒢
  have hBm (i : ι) (t : ℝ≥0) : Measurable (B i t) := ((hBa i t).mono (ℱ.le t)).measurable
  let pr := measurePreserving_snd (μ := μ) (ν := W)
  have hBrownian (i : ι) : IsBrownianReal (Dp i) (μ.prod W) := by
    refine ⟨⟨fun T => ?_⟩,pr.quasiMeasurePreserving.ae (hB i).cont⟩
    exact ((hB i).hasLaw T).comp pr.hasLaw
  have hAdapt (i : ι) : StronglyAdapted 𝒢 (Dp i) := fun t =>
    (hBa i t).comp_measurable (@measurable_snd L D _ (ℱ t))
  have hVec (s t : ℝ≥0) (hst : s ≤ t) : Indep
      (MeasurableSpace.comap (fun p i => Dp i t p-Dp i s p) inferInstance) (𝒢 s) (μ.prod W) :=
    indep_initialProduct μ W (ℱ s) (ℱ.le s) _ (Measurable.of_eval fun i => (hBm i t).sub (hBm i s))
      (hV s t hst)
  let V (ω : D) (i : ι) (t : ℝ≥0) := B i t ω
  have hVi (i : ι) : Measurable (fun ω : D => V ω i) := Measurable.of_eval (hBm i)
  have hVm : Measurable V := Measurable.of_eval hVi
  have hWhole : iIndepFun (fun i p t => Dp i t p) (μ.prod W) := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hVi i).comp pr.measurable).aemeasurable)).2
    calc
      _ = W.map V := by
        change (μ.prod W).map (V ∘ (Prod.snd : L × D → D)) = _
        rw [← Measure.map_map hVm pr.measurable,pr.map_eq]
      _ = Measure.pi (fun i => W.map (fun ω => V ω i)) :=
        hI.map_fun_eq_pi_map (fun i => (hVi i).aemeasurable)
      _ = _ := by
        congr 1
        funext i
        rw [← Measure.map_map (hVi i) pr.measurable,pr.map_eq]
  refine ⟨hBrownian,hAdapt,hVec,?_,?_,?_,hWhole,?_⟩
  · intro i s t hst
    apply indep_of_indep_of_le_left (hVec s t hst)
    exact MeasurableSpace.comap_le_comap_of_eq_comp (fun v : ι → ℝ => v i)
      (measurable_pi_apply i) rfl
  · intro i j hij s t _
    have hInc : Measurable (fun f : ℝ≥0 → ℝ => f t-f s) :=
      (measurable_pi_apply t).sub (measurable_pi_apply s)
    exact (hWhole.indepFun hij).comp hInc hInc
  · intro i j _ s t hst
    apply indep_of_indep_of_le_left (hVec s t hst)
    exact MeasurableSpace.comap_le_comap_of_eq_comp (fun v : ι → ℝ => (v i,v j))
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) rfl
  · exact indepFun_prod measurable_id hVm

/-- The lower path may be sampled from any measurable Markov kernel.
No time-zero or lower path observables depend on the upper drivers. -/
theorem hasCondDistrib_initialLowerDriver_input
    {X L D : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace L] [MeasurableSpace D]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (lower : Kernel X L) [IsMarkovKernel lower] (drivers : Measure D)
    [IsProbabilityMeasure drivers] :
    HasCondDistrib id (fun p : (X × L) × D => p.1.1) (initialLowerDriverKernel lower drivers)
      ((ν ⊗ₘ lower).prod drivers) := by
  apply hasCondDistrib_of_pathMixture ((ν ⊗ₘ lower).prod drivers)
    (fun p : (X × L) × D => p.1.1) id measurable_id.aemeasurable
    (initialLowerDriverKernel lower drivers) (fun p : (X × L) × D => p.1.1)
    (measurable_fst.comp measurable_fst) EventuallyEq.rfl
  · intro x
    rw [initialLowerDriverKernel_apply]
    have hm := (measurePreserving_fst (μ := (Measure.dirac x).prod (lower x)) (ν := drivers))
    have hm' := (measurePreserving_fst (μ := Measure.dirac x) (ν := lower x))
    exact (hm'.comp hm).quasiMeasurePreserving.ae (ae_eq_dirac (fun y : X => y))
  · rw [Measure.map_id]
    change (ν ⊗ₘ lower).prod drivers = _ ∘ₘ ((ν ⊗ₘ lower).prod drivers).map (Prod.fst ∘ Prod.fst)
    rw [← Measure.map_map measurable_fst measurable_fst,
      (measurePreserving_fst (μ := ν ⊗ₘ lower) (ν := drivers)).map_eq,
      show (ν ⊗ₘ lower).map Prod.fst = ν from Measure.fst_compProd ν lower]
    exact (initialLowerDriverKernel_mixture ν lower drivers).symm

end InterlacingDiffusions.Stochastic
