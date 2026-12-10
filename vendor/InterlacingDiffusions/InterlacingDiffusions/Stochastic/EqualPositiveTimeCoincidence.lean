module

public import InterlacingDiffusions.Stochastic.PositiveTimeAttachZero
public import InterlacingDiffusions.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.SpecificLimits.Basic

/-! The equal-size coincidence law attaches at zero once the first lower
coordinate has a right-hand limit. The other coordinates are squeezed by
the upper row, and the initial first marginal is its exact weak limit. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

local instance : zeroGerm.IsCountablyGenerated := by
  unfold zeroGerm
  infer_instance

theorem zeroGerm_neBot : zeroGerm.NeBot := by
  let d (j : ℕ) : PositiveTime := ⟨1 / ((j : ℝ≥0) + 1), by
    change 0 < (1 : ℝ≥0) / ((j : ℝ≥0) + 1)
    positivity⟩
  have hd : Tendsto d atTop zeroGerm := tendsto_comap_iff.mpr tendsto_one_div_add_atTop_nhds_zero_nat
  exact hd.neBot

/-- The successor lower coordinates are between consecutive upper
coordinates, with their conventional equal-size indices. -/
theorem tendsto_equalLower_successor_at_coincidence
    {T : Type*} {F : Filter T} {n : ℕ} {x₀ : ℝ}
    {X Y : T → Fin (n+1) → ℝ}
    (hX : Tendsto X F (𝓝 (fun _ => x₀)))
    (hGeom : ∀ᶠ t in F, equalInterlaces (X t) (Y t)) (i : Fin n) :
    Tendsto (fun t => Y t i.succ) F (𝓝 x₀) := by
  apply (tendsto_pi_nhds.mp hX i.castSucc).squeeze' (tendsto_pi_nhds.mp hX i.succ)
  · exact hGeom.mono fun t ht => ht.2 i.castSucc i.succ rfl
  · exact hGeom.mono fun t ht => ht.1 i.succ

/-- The upper coincident limit and the first lower limit give the full
equal-size joint limit, including all lower successors. -/
theorem tendsto_pair_of_equalInterlaces_at_coincidence
    {T : Type*} {F : Filter T} {n : ℕ} {x₀ y₀ : ℝ}
    {X Y : T → Fin (n+1) → ℝ}
    (hX : Tendsto X F (𝓝 (fun _ => x₀)))
    (hFirst : Tendsto (fun t => Y t 0) F (𝓝 y₀))
    (hGeom : ∀ᶠ t in F, equalInterlaces (X t) (Y t)) :
    Tendsto (fun t => (X t,Y t)) F
      (𝓝 ((fun _ : Fin (n+1) => x₀), Fin.cases y₀ (fun _ : Fin n => x₀))) := by
  apply hX.prodMk_nhds
  apply tendsto_pi_nhds.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cases_zero] using hFirst
  · simpa only [Fin.cases_succ] using tendsto_equalLower_successor_at_coincidence hX hGeom j

variable {n : ℕ}

local notation "Row" => (Fin (n+1) → ℝ)
local notation "Pair" => Row × Row
local notation "Tail" => C(PositiveTime,Pair)
local notation "Path" => C(ℝ≥0,Pair)

/-- A continuous extension of the upper marginal gives the upper
coincident limit on the original joint positive-time path space. -/
theorem ae_tendsto_equalUpper_at_coincidence_of_punctureLaw
    (x₀ : ℝ) (ν : Measure Tail) (Q : Measure C(ℝ≥0,Row))
    (hInit : ∀ᵐ p ∂Q, p 0 = (fun _ => x₀))
    (hView : Q.map puncture = ν.map (fun p =>
      (⟨Prod.fst,continuous_fst⟩ : C(Pair,Row)).comp p)) :
    ∀ᵐ p ∂ν, Tendsto (fun t : PositiveTime => (p t).1) zeroGerm (𝓝 (fun _ => x₀)) := by
  let read : Tail → C(PositiveTime,Row) := fun p => (⟨Prod.fst,continuous_fst⟩ : C(Pair,Row)).comp p
  have hRead : Measurable read := (ContinuousMap.continuous_postcomp _).measurable
  have hDense : DenseRange ((↑) : PositiveTime → ℝ≥0) := by
    rw [denseRange_iff_closure_range,Subtype.range_coe,closure_Ioi]
    ext t
    simp only [mem_Ici,mem_univ,iff_true]
    exact bot_le
  have hInj : Function.Injective (puncture (E := Row)) := by
    intro p q he
    apply ContinuousMap.ext
    exact funext_iff.mp (hDense.equalizer p.continuous q.continuous
      (funext fun t => congrArg (fun f : C(PositiveTime,Row) => f t) he))
  have hEmb := (measurable_puncture (E := Row)).measurableEmbedding hInj
  have hLim : ∀ᵐ p ∂Q, Tendsto (puncture p) zeroGerm (𝓝 (fun _ => x₀)) := by
    filter_upwards [hInit] with p hp
    rw [← hp]
    exact (p.continuous.continuousAt (x := 0)).tendsto.comp tendsto_comap
  have hPositive : ∀ᵐ p : C(PositiveTime,Row) ∂ν.map read, Tendsto p zeroGerm (𝓝 (fun _ => x₀)) :=
    hView ▸ hEmb.ae_map_iff.2 hLim
  exact ae_of_ae_map hRead.aemeasurable hPositive

private theorem measurable_first_lower_readout {T : Type*} [TopologicalSpace T]
    [LocallyCompactSpace T] (t : T) : Measurable (fun p : C(T,Pair) => (p t).2 0) :=
  ((measurable_pi_apply 0).comp measurable_snd).comp (ContinuousMap.measurable_eval t)

/-- The almost-surely existing first lower limit admits a measurable
representative. Its support follows from the physical lower boundary
and from the first equal-size interlacing inequality. -/
theorem exists_measurable_first_lower_coincidence_limit
    (l x₀ : ℝ) (ν : Measure Tail)
    (hGeom : ∀ᵐ p ∂ν, ∀ t : PositiveTime, equalInterlaces (p t).1 (p t).2)
    (hLower : ∀ᵐ p ∂ν, ∀ t : PositiveTime, l ≤ (p t).2 0)
    (hUpper : ∀ᵐ p ∂ν, Tendsto (fun t : PositiveTime => (p t).1) zeroGerm (𝓝 (fun _ => x₀)))
    (hFirst : ∀ᵐ p ∂ν, ∃ z : ℝ, Tendsto (fun t : PositiveTime => (p t).2 0) zeroGerm (𝓝 z)) :
    ∃ Z : Tail → ℝ, Measurable Z ∧
      (∀ᵐ p ∂ν, Z p ∈ Icc l x₀) ∧
      ∀ᵐ p ∂ν, Tendsto (fun t : PositiveTime => (p t).2 0) zeroGerm (𝓝 (Z p)) := by
  let : NeBot zeroGerm := zeroGerm_neBot
  obtain ⟨Z,hZ,hLim⟩ := measurable_limit_of_tendsto_metrizable_ae
    (fun t : PositiveTime => (measurable_first_lower_readout (n := n) t).aemeasurable) hFirst
  refine ⟨Z,hZ,?_,hLim⟩
  filter_upwards [hGeom,hLower,hUpper,hLim] with p hG hL hX hY
  exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds hY hL,
    le_of_tendsto_of_tendsto' hY (tendsto_pi_nhds.mp hX 0) (fun t => (hG t).1 0)⟩

/-- Attach the first lower limit and the squeezed successors to the
original equal-size entrance. The actual first lower marginal converges
weakly to evaluation at zero on the attached law. -/
theorem exists_attach_equal_coincidence
    (l x₀ : ℝ) (ν : Measure Tail) [IsProbabilityMeasure ν]
    (hGeom : ∀ᵐ p ∂ν, ∀ t : PositiveTime, equalInterlaces (p t).1 (p t).2)
    (hLower : ∀ᵐ p ∂ν, ∀ t : PositiveTime, l ≤ (p t).2 0)
    (hUpper : ∀ᵐ p ∂ν, Tendsto (fun t : PositiveTime => (p t).1) zeroGerm (𝓝 (fun _ => x₀)))
    (hFirst : ∀ᵐ p ∂ν, ∃ z : ℝ, Tendsto (fun t : PositiveTime => (p t).2 0) zeroGerm (𝓝 z)) :
    ∃ (Z : Tail → ℝ) (Q : Measure Path) (hQ : IsProbabilityMeasure Q),
      letI := hQ
      Measurable Z ∧ (∀ᵐ p ∂ν, Z p ∈ Icc l x₀) ∧
      (∀ᵐ p ∂ν, Tendsto (fun t : PositiveTime => (p t).2 0) zeroGerm (𝓝 (Z p))) ∧
      Q.map puncture = ν ∧
      (∀ᵐ p ∂Q, p 0 = ((fun _ => x₀),Fin.cases ((p 0).2 0) (fun _ => x₀))) ∧
      (∀ᵐ p ∂Q, (p 0).2 0 ∈ Icc l x₀) ∧
      Q.map (fun p : Path => (p 0).2 0) = ν.map Z ∧
      TendstoInDistribution (fun t : PositiveTime => fun p : Tail => (p t).2 0) zeroGerm
        (fun p : Path => (p 0).2 0) (fun _ => ν) Q := by
  obtain ⟨Z,hZm,hZmem,hZ⟩ := exists_measurable_first_lower_coincidence_limit l x₀ ν hGeom hLower hUpper hFirst
  let shape (r : ℝ) : Pair := ((fun _ => x₀), Fin.cases r (fun _ => x₀))
  have hShape : Measurable shape := by
    apply measurable_const.prodMk
    apply Measurable.of_eval
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change Measurable (id : ℝ → ℝ)
      exact measurable_id
    · simpa only [shape,Fin.cases_succ] using (measurable_const : Measurable (fun _ : ℝ => x₀))
  have hLim : ∀ᵐ p : Tail ∂ν, Tendsto p zeroGerm (𝓝 (shape (Z p))) := by
    filter_upwards [hGeom,hUpper,hZ] with p hG hX hY
    exact tendsto_pair_of_equalInterlaces_at_coincidence hX hY (Eventually.of_forall hG)
  obtain ⟨F,hF,hInit,hTail⟩ := exists_measurable_attach_zero ν (shape ∘ Z) (hShape.comp hZm) hLim
  let Q := ν.map F
  have hQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  let := hQ
  let first₀ (p : Path) := (p 0).2 0
  have hFirst₀ : Measurable first₀ := measurable_first_lower_readout 0
  have hFirstEq (p : Tail) : first₀ (F p) = Z p := by
    change (F p 0).2 0 = _
    rw [hInit]
    simp only [Function.comp_apply,shape,Fin.cases_zero]
  have hMarg : Q.map first₀ = ν.map Z := by
    rw [Measure.map_map hFirst₀ hF]
    exact Measure.map_congr (Eventually.of_forall hFirstEq)
  have hView : Q.map puncture = ν := by
    rw [Measure.map_map measurable_puncture hF]
    exact (Measure.map_congr hTail).trans (Measure.map_id (μ := ν))
  have hShapeQ : ∀ᵐ p ∂Q, p 0 = shape (first₀ p) := by
    apply (ae_map_iff hF.aemeasurable (measurableSet_eq_fun (ContinuousMap.measurable_eval 0)
      (hShape.comp hFirst₀))).2
    exact ae_of_all _ fun p => (hInit p).trans (congrArg shape (hFirstEq p).symm)
  have hMemQ : ∀ᵐ p ∂Q, first₀ p ∈ Icc l x₀ :=
    (ae_map_iff hFirst₀.aemeasurable measurableSet_Icc).1
      (hMarg.symm ▸ (ae_map_iff hZm.aemeasurable measurableSet_Icc).2 hZmem)
  refine ⟨Z,Q,hQ,hZm,hZmem,hZ,hView,hShapeQ,hMemQ,hMarg,?_⟩
  have hWeak := tendstoInDistribution_of_ae_tendsto
    (fun t : PositiveTime => (measurable_first_lower_readout (n := n) t).aemeasurable)
    hZm.aemeasurable hZ
  refine ⟨hWeak.forall_aemeasurable,hFirst₀.aemeasurable,?_⟩
  convert hWeak.tendsto using 1
  exact congrArg nhds (Subtype.ext hMarg)

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
