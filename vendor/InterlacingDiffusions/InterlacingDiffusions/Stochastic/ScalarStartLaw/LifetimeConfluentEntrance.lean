module

public import InterlacingDiffusions.Kernel.ConfluentDoobLocalConcentration
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelCompactTestSecondJet

/-! The literal confluent determinant is normalized for the actual killed
scalar model in dimensions whose proof uses at most two derivatives. -/

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk

/-- In ranks at most three, the actual scalar compact-test jets discharge
short-time unit mass under (R). The strict Doob semigroup and the
nonvanishing Wronskian determine the probability entrance. -/
theorem lifetimeConfluentDoob_entranceLaw_of_rank_le_three {n : ℕ} (hn : n ≤ 3)
    (h : Fin n → ℝ → ℝ) (rate : ℝ) {x : ℝ} (hx : x ∈ I)
    (hh : ∀ j, ContDiffOn ℝ 2 (h j) I) (hW : derivativeDeterminant h x ≠ 0) :
    let μ := interiorChamberReferenceMeasure (n := n) (volume : Measure ℝ) I
    letI : SigmaFinite μ := sigmaFinite_interiorChamberReferenceMeasure volume R.isOpen
    let G := fun t => densityKernel μ (strictDoobDeterminantDensity (I := I) p h rate t)
    let ν := confluentDoobDeterminantMeasure μ p h rate x
    (∀ t, Measurable (uncurry (strictDoobDeterminantDensity (I := I) p h rate t))) →
    (∀ t > 0, IsMarkovKernel (G t)) →
    (∀ s t, 0 < s → 0 < t → G t ∘ₖ G s = G (s+t)) →
    ∃ hν : ∀ t > 0, IsProbabilityMeasure (ν t), IsKernelEntranceLaw G ν ∧
      Tendsto (ambientConfluentEntranceProbability ν x hν) (𝓝[Ioi 0] 0)
        (𝓝 (diracProba (fun _ => x))) := by
  intro μ G ν hg hMarkov hCK
  have hRank : n-1 ≤ 2 := by omega
  have hRank' : ((n-1 : ℕ) : ℕ∞) ≤ 2 := by exact_mod_cast hRank
  have hp (t : ℝ≥0) (ht : 0 < t) (y : ℝ) (hy : y ∈ I) :
      ContDiffAt ℝ (n-1 : ℕ) (fun z => p t z y) x := by
    have hR : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
    have h := (actualLifetimeRegularDensityReal_backward F R hNull hc hk ⟨y,hy⟩ hR).1.contDiffAt
      (R.isOpen.mem_nhds hx)
    have hLe : ((n-1 : ℕ) : WithTop ℕ∞) ≤ 2 := WithTop.coe_le_coe.mpr hRank'
    simpa only [actualLifetimeRegularDensityReal,Real.toNNReal_coe] using h.of_le hLe
  apply confluentDoobDeterminant_entranceLaw_of_compact_test_jets volume R.isOpen hx p h rate
    hRank' hh hW hp hg hMarkov hCK
  intro f hf hK hKI i
  have hi : i.val ≤ 2 := by omega
  have hJ := actualLifetimeRegularDensity_compactTest_iteratedDeriv_le_two
    F R hNull hc hk f hf hK hKI hx hi
  have hT : Tendsto (fun t : ℝ≥0 => (t : ℝ)) (𝓝[Ioi 0] 0) (𝓝[Ioi 0] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa only [NNReal.coe_zero] using
      (NNReal.continuous_coe.continuousAt (x := (0 : ℝ≥0))).tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall (fun t ht => NNReal.coe_pos.mpr ht)⟩
  refine ⟨?_,?_⟩
  · filter_upwards [(self_mem_nhdsWithin : Ioi 0 ∈ 𝓝[Ioi (0 : ℝ≥0)] 0)] with t ht
    simpa only [actualLifetimeRegularDensityReal,Real.toNNReal_coe] using
      hJ.1 (t : ℝ) (NNReal.coe_pos.mpr ht)
  · simpa only [Function.comp_def,actualLifetimeRegularDensityReal,Real.toNNReal_coe] using hJ.2.comp hT

end InterlacingDiffusions.Stochastic.ScalarStartLaw
