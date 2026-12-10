module

public import InterlacingDiffusions.Stochastic.ContinuousLocalItoWeightedMesh
public import InterlacingDiffusions.Stochastic.ScalarItoFiniteVariation
public import MatrixBougerol.JointInMeasureConvergence

/-! Weighted left sums on an actual reflected path converge to their
drift, stochastic and two signed Stieltjes terms. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
open MatrixBougerol.InitiallyKnownItoReversal (randomLeftSum)
open MatrixBougerol.CanonicalItoLeftSum (randomLeftSum_measurable)
open MatrixBougerol.JointInMeasureConvergence

namespace InterlacingDiffusions.Stochastic

/-- The terminal weighted finite-variation integral along the two
individual pushes and the actual time drift. -/
def reflectedWeightedVariation {Ω : Type*}
    (A L : ℝ≥0 → Ω → ℝ) (kL kU : Ω → StieltjesFunction ℝ≥0)
    (T : ℝ≥0) (ω : Ω) : ℝ :=
  (∫ r in Ioc (0 : ℝ) (T : ℝ), L r.toNNReal ω * A r.toNNReal ω) +
    ((∫ t in Icc 0 T, L t ω ∂(kL ω).measure) - (∫ t in Icc 0 T, L t ω ∂(kU ω).measure))

/-- A path-measurable weighted left sum against a reflected equation
converges in probability to the actual stochastic and finite-variation terms. -/
theorem reflectedWeightedLeftSum_tendstoInMeasure
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (X A L K : ℝ≥0 → Ω → ℝ)
    (hXa : StronglyAdapted ℱ X)
    (hLa : StronglyAdapted ℱ L) (hKa : StronglyAdapted ℱ K)
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω))
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hA : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => A r.toNNReal ω) volume s t)
    (kL kU : Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ᵐ ω ∂P, Continuous (kL ω)) (hkU : ∀ᵐ ω ∂P, Continuous (kU ω))
    (hEq : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), A r.toNNReal ω) + (kL ω t-kU ω t) +
      continuousLocalIto hB ℱ hBa hind K hKa hKc t ω)
    (T : ℝ≥0) :
    TendstoInMeasure P (randomLeftSum X L T) atTop
      (fun ω => continuousLocalIto hB ℱ hBa hind (fun t ω => L t ω * K t ω)
        (fun t => (hLa t).mul (hKa t)) (hLc.mp (hKc.mono fun _ hK hL => hL.mul hK)) T ω +
        reflectedWeightedVariation A L kL kU T ω) := by
  let M := continuousLocalIto hB ℱ hBa hind K hKa hKc
  let V (t : ℝ≥0) (ω : Ω) :=
    timeIntegralPrimitive (fun r : ℝ => A r.toNNReal ω) t + (kL ω t-kU ω t)
  let D (n : ℕ) (ω : Ω) := randomLeftSum X L T n ω - randomLeftSum M L T n ω
  have hMa := (continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).1
  have hDm (n : ℕ) : Measurable (D n) :=
    (randomLeftSum_measurable ℱ hXa L hLa T n).sub (randomLeftSum_measurable ℱ hMa L hLa T n)
  have hDlim : ∀ᵐ ω ∂P, Tendsto (fun n => D n ω) atTop
      (𝓝 (reflectedWeightedVariation A L kL kU T ω)) := by
    filter_upwards [hEq,hA,hLc,hkL,hkU] with ω he ha hl hkl hku
    have hd := timeIntegralPrimitive_weightedSum_tendsto
      (fun r : ℝ => A r.toNNReal ω) ha (fun t => L t ω) hl T
    have hp := stieltjesNet_uniformIto_weightedSum_tendsto
      (kL ω) (kU ω) hkl hku (fun t => L t ω) T hl.continuousOn
    refine (hd.add hp).congr' (Eventually.of_forall fun n => ?_)
    have hX (t : ℝ≥0) : X t ω = X 0 ω + V t ω + M t ω := by
      dsimp only [V,M,timeIntegralPrimitive]
      linarith only [he t]
    simp only [D,randomLeftSum,simpleItoSum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hX (uniformItoTime T n (i+1)),hX (uniformItoTime T n i)]
    dsimp only [V]
    ring
  have hD := tendstoInMeasure_of_tendsto_ae (fun n => (hDm n).aestronglyMeasurable) hDlim
  have hM := continuousLocalIto_weightedLeftSum_tendstoInMeasure hB ℱ hBa hind L K hLa hKa hLc hKc T
  have hJm (n : ℕ) : AEStronglyMeasurable (randomLeftSum M L T n) P :=
    (randomLeftSum_measurable ℱ hMa L hLa T n).aestronglyMeasurable
  have hProd := prod_tendstoInMeasure _ _ _ _ hJm (fun n => (hDm n).aestronglyMeasurable) hM hD
  have hSum := continuous_comp_tendstoInMeasure _ _ (fun n => (hJm n).prodMk (hDm n).aestronglyMeasurable)
    hProd (fun p : ℝ × ℝ => p.1+p.2) (continuous_fst.add continuous_snd)
  apply TendstoInMeasure.congr_left _ hSum
  intro n
  exact Eventually.of_forall fun ω => by dsimp only [D]; ring

end InterlacingDiffusions.Stochastic
