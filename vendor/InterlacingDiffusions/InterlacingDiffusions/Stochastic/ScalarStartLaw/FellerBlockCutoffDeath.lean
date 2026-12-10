module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerBlockCompactCollision

/-! Passage from the actual cutoff means to the tested killed identity.
The live limit comes from the actual interior block continuity. Each
possible death mechanism supplies its own zero limit. -/

@[expose] public section
noncomputable section

open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {A : Type*} [MeasurableSpace A] [MetricSpace A] [CompactSpace A] [BorelSpace A] {nx ny : ℕ}
  (μ : Measure A) [IsFiniteMeasure μ]
  (rank : Matrix (Fin nx) (Fin ny) ℝ)
  (xp : A → Fin nx → I) (yp : A → Fin ny → I)
  (hxp : ∀ j, Continuous (fun z => xp z j)) (hyp : ∀ j, Continuous (fun z => yp z j))
  {v : ℝ} (hv : v ∈ I)
  (hLower : scalarFellerLowerSigma a b I c k v = ⊤ ∨ scalarFellerLowerN a b I c k v = ⊤)
  (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)

set_option quotPrecheck false
local notation "p" => actualLifetimeRegularDensityReal F R hNull hc hk
local notation "phat" => actualLifetimeRegularDensityReal G R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "mhat" => scalarScaleDensity a b c k
local notation "cdf" => (fun (t x y : ℝ) => F.absorbedRealCDF t.toNNReal x y)
local notation "D₀" => (Ioi (0 : ℝ) ×ˢ I)
local notation "xpR" => (fun z j => (xp z j).val)
local notation "ypR" => (fun z j => (yp z j).val)

/-- Vanishing of a single actual dual row kills the tested determinant,
provided the remaining rows are bounded uniformly over the terminal
carrier. This is the physical endpoint counterpart of coalescing rows. -/
theorem tendsto_actualFellerBlockTest_zero_of_uniform_small_dual_row
    (f : A → ℝ) (hf : Continuous f) (θ : ℝ) (i : Fin ny)
    (s : ℕ → ℝ) (w : ℕ → ((Fin nx ⊕ Fin ny) → ℝ)) {C : ℝ} (hC : 1 ≤ C)
    (hBound : ∀ᶠ n in atTop, ∀ z l, l ≠ Sum.inr i → ∀ j,
      |diffusionBlockRows rank p cdf phat mhat (xpR z) (ypR z) l (θ-s n) (w n l) j| ≤ C)
    (hSmall : ∀ δ > 0, ∀ᶠ n in atTop, ∀ z j,
      |actualFellerBlockDualRow F G R hNull hc hk xp yp (θ-s n) (w n (.inr i)) z j| ≤ δ) :
    Tendsto (fun n => actualFellerBlockTest F G R hNull hc hk μ rank xp yp f θ (s n) (w n))
      atTop (𝓝 0) := by
  let M (n : ℕ) (z : A) : Matrix (Fin nx ⊕ Fin ny) (Fin nx ⊕ Fin ny) ℝ :=
    fun l j => diffusionBlockRows rank p cdf phat mhat (xpR z) (ypR z) l (θ-s n) (w n l) j
  have hfi : Integrable f μ := by
    simpa only [integrableOn_univ] using hf.continuousOn.integrableOn_compact (μ := μ) isCompact_univ
  have hClose (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ z j, |M n z (.inr i) j| ≤ δ := by
    filter_upwards [hSmall δ hδ] with n hn z j
    cases j with
    | inl j => exact hn z (.inl j)
    | inr j => exact hn z (.inr j)
  have h := tendsto_weighted_det_zero_of_uniform_small_row μ f hfi M (.inr i) hC hBound hClose
  simpa only [actualFellerBlockTest,C12Block.test_eq_rowKernelDet,rowKernelDet,M] using h

include hxp hyp hv hLower hUpper in
/-- Use the independently established zero limit on killed sample paths
to remove the cutoff from the actual stopped means. -/
theorem actualFellerBlockTest_killed_of_vanishing_dead_cutoffs
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (f : A → ℝ) (hf : Continuous f) (θ : ℝ) (T : ℝ≥0) (hTθ : (T : ℝ) < θ)
    (Z : ℝ≥0 → Ω' → ((Fin nx ⊕ Fin ny) → ℝ)) (z₀ : (Fin nx ⊕ Fin ny) → ℝ)
    (τ : Ω' → WithTop ℝ) (ρ : ℕ → Ω' → ℝ≥0)
    (hStart : ∀ᵐ ω ∂P', Z 0 ω = z₀)
    (hLive : ∀ᵐ ω ∂P', (T : WithTop ℝ) < τ ω →
      Tendsto (fun n => ρ n ω) atTop (𝓝 T) ∧
      Tendsto (fun n => Z (ρ n ω) ω) atTop (𝓝 (Z T ω)) ∧ ∀ i, Z T ω i ∈ I)
    (bound : Ω' → ℝ) (hBoundInt : Integrable bound P') :
    let Q := actualFellerBlockTest F G R hNull hc hk μ rank xp yp f θ
    (∀ᵐ ω ∂P', ¬ (T : WithTop ℝ) < τ ω →
      Tendsto (fun n => Q (ρ n ω) (Z (ρ n ω) ω)) atTop (𝓝 0)) →
    (∀ n, Integrable (fun ω => Q (ρ n ω) (Z (ρ n ω) ω) - Q 0 (Z 0 ω)) P' ∧
      (∫ ω, Q (ρ n ω) (Z (ρ n ω) ω) - Q 0 (Z 0 ω) ∂P') = 0) →
    (∀ n, ∀ᵐ ω ∂P', ‖Q (ρ n ω) (Z (ρ n ω) ω)‖ ≤ bound ω) →
    Integrable (killedTerminalTest τ (fun s ω => Z s.toNNReal ω) (Q T) T) P' ∧
      (∫ ω, killedTerminalTest τ (fun s ω => Z s.toNNReal ω) (Q T) T ω ∂P') = Q 0 z₀ := by
  intro Q hDead hMean hBound
  refine stopped_means_eq_of_dominated_path_limit Z Q z₀ ρ _ hStart hMean ?_ bound hBoundInt hBound
  filter_upwards [hLive,hDead] with ω hlive hdead
  by_cases hτ : (T : WithTop ℝ) < τ ω
  · obtain ⟨hρ,hZ,hI⟩ := hlive hτ
    let U := C12IntegratedBlock.domain (fun _ : Fin nx ⊕ Fin ny => D₀) θ
    have hU : IsOpen U := C12IntegratedBlock.isOpen_domain _ (fun _ => isOpen_Ioi.prod R.isOpen) _
    have hTU : ((T : ℝ),Z T ω) ∈ U := ⟨sub_pos.mpr hTθ,fun i => ⟨sub_pos.mpr hTθ,hI i⟩⟩
    have hPair : Tendsto (fun n => ((ρ n ω : ℝ),Z (ρ n ω) ω)) atTop (𝓝 ((T : ℝ),Z T ω)) :=
      (continuous_subtype_val.tendsto T |>.comp hρ).prodMk_nhds hZ
    have hCont := (continuousOn_actualFellerBlockTest F G R hNull hc hk μ rank xp yp hxp hyp
      hv hLower hUpper f hf θ).continuousAt (hU.mem_nhds hTU)
    simpa only [killedTerminalTest,ite_eq_left hτ,Real.toNNReal_coe,Function.comp_def,Function.uncurry]
      using hCont.tendsto.comp hPair
  · simpa only [killedTerminalTest,ite_eq_right hτ] using hdead hτ

include hxp hyp hv hLower hUpper in
/-- Apply the killed identity when each dead sample path has a coalescing
dual gap in a compact interior trace. Primal starts need only stay inside
the scalar interval along the cutoffs. -/
theorem actualFellerBlockTest_killed_of_compact_dual_collision_cutoffs
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (f : A → ℝ) (hf : Continuous f) (θ : ℝ) (T : ℝ≥0) (hTθ : (T : ℝ) < θ)
    (Z : ℝ≥0 → Ω' → ((Fin nx ⊕ Fin ny) → ℝ)) (z₀ : (Fin nx ⊕ Fin ny) → ℝ)
    (τ : Ω' → WithTop ℝ) (ρ : ℕ → Ω' → ℝ≥0)
    (hStart : ∀ᵐ ω ∂P', Z 0 ω = z₀)
    (hCut : ∀ᵐ ω ∂P', ∀ n, ρ n ω ≤ T)
    (hLive : ∀ᵐ ω ∂P', (T : WithTop ℝ) < τ ω →
      Tendsto (fun n => ρ n ω) atTop (𝓝 T) ∧
      Tendsto (fun n => Z (ρ n ω) ω) atTop (𝓝 (Z T ω)) ∧ ∀ i, Z T ω i ∈ I)
    (hCollision : ∀ᵐ ω ∂P', ¬ (T : WithTop ℝ) < τ ω →
      ∃ J ⊆ I, IsCompact J ∧
        (∀ᶠ n in atTop, (∀ i, Z (ρ n ω) ω (.inl i) ∈ I) ∧ ∀ j, Z (ρ n ω) ω (.inr j) ∈ J) ∧
        ∃ i j : Fin ny, i ≠ j ∧
          Tendsto (fun n => dist (Z (ρ n ω) ω (.inr i)) (Z (ρ n ω) ω (.inr j))) atTop (𝓝 0))
    (bound : Ω' → ℝ) (hBoundInt : Integrable bound P') :
    let Q := actualFellerBlockTest F G R hNull hc hk μ rank xp yp f θ
    (∀ n, Integrable (fun ω => Q (ρ n ω) (Z (ρ n ω) ω) - Q 0 (Z 0 ω)) P' ∧
      (∫ ω, Q (ρ n ω) (Z (ρ n ω) ω) - Q 0 (Z 0 ω) ∂P') = 0) →
    (∀ n, ∀ᵐ ω ∂P', ‖Q (ρ n ω) (Z (ρ n ω) ω)‖ ≤ bound ω) →
    Integrable (killedTerminalTest τ (fun s ω => Z s.toNNReal ω) (Q T) T) P' ∧
      (∫ ω, killedTerminalTest τ (fun s ω => Z s.toNNReal ω) (Q T) T ω ∂P') = Q 0 z₀ := by
  intro Q hMean hBound
  apply actualFellerBlockTest_killed_of_vanishing_dead_cutoffs F G R hNull hc hk μ rank xp yp
    hxp hyp hv hLower hUpper f hf θ T hTθ Z z₀ τ ρ hStart hLive bound hBoundInt _ hMean hBound
  filter_upwards [hCut,hCollision] with ω hcut hcoll hτ
  obtain ⟨J,hJI,hJ,hTrace,i,j,hij,hGap⟩ := hcoll hτ
  have hT : Icc 0 (T : ℝ) ⊆ Iio θ := fun _ ht => ht.2.trans_lt hTθ
  have hs : ∀ᶠ n in atTop, (ρ n ω : ℝ) ∈ Icc 0 (T : ℝ) ∧
      (∀ l, Z (ρ n ω) ω (.inl l) ∈ I) ∧ ∀ l, Z (ρ n ω) ω (.inr l) ∈ J :=
    hTrace.mono (fun n hn => ⟨⟨NNReal.coe_nonneg _,NNReal.coe_le_coe.mpr (hcut n)⟩,hn⟩)
  exact tendsto_actualFellerBlockTest_zero_of_compact_dual_collision_gap F G R hNull hc hk
    rank xp yp hxp hyp μ f hf θ isCompact_Icc hJ hT hJI i j hij
    (fun n => ρ n ω) (fun n => Z (ρ n ω) ω) hs hGap

end InterlacingDiffusions.Stochastic.ScalarStartLaw
