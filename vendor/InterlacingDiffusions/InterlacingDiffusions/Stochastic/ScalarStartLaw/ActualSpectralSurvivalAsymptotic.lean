module

public import InterlacingDiffusions.Analysis.SpectralSurvivalAsymptotic
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpectralSurvivalLifetime

/-! Finite-speed large-time survival of the actual collision- and
lifetime-killed chamber diffusion from §3.9.1. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory InnerProductSpace
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "ν" => scalarSpeedMeasure a b I c k
local notation "S" => actualLifetimeL2Operator F R (fun N _ hN => hNull N hN) hc hk
local notation "q" => actualLifetimeRegularSpeedDensity F R hNull hc hk

/-- The first determinant gives the normalized survival limit of the
actual killed law, uniformly on compact strict interior starts. -/
theorem tendstoUniformlyOn_actualLifetimeRegularKMMeasure_survival
    {n : ℕ} [IsFiniteMeasure ν]
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 ν)) (φ : ℕ → ℝ → ℝ)
    (lam : ℕ → ℝ) (hLam : StrictMono lam)
    (hφ : ∀ j, ContinuousOn (φ j) I)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[ν] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (t : ℝ≥0), 0 < t →
      S t (e j) = (Real.exp (-lam j*(t : ℝ)) : ℂ) • e j)
    {K : Set (Fin (n+1) → ℝ)} (hK : IsCompact K) (hStrict : K ⊆ interiorStrictChamber I (n+1)) :
    TendstoUniformlyOn
      (fun t x => Real.exp ((∑ i : Fin (n+1), lam i.val)*t) *
        (actualLifetimeRegularKMMeasure F R hNull hc hk t.toNNReal x).real univ)
      (fun x => spectralDeterminant (fun i : Fin (n+1) => φ i.val) x *
        ∫ y, spectralDeterminant (fun i : Fin (n+1) => φ i.val) y ∂orderedSpectralMeasure ν (n+1))
      atTop K := by
  let : NullSingletonClass ν := by unfold scalarSpeedMeasure; infer_instance
  let ψ (j : ℕ) := I.indicator (φ j)
  have hSupport : ∀ᵐ y ∂ν, y ∈ I := ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero R)
  obtain ⟨hMeas,hψ,hψRep⟩ := scalarSpectralRepresentatives_indicator_contract R e φ hφ hRep
  obtain ⟨hLp,hOrth⟩ := memLp_orthonormal_real_spectral_representatives ν e ψ hψRep
  let d (t : ℝ) := q t.toNNReal
  have hSeries (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) :
      HasSum (fun j => Real.exp (-lam j*t)*ψ j x*ψ j y) (d t x y) := by
    simpa only [d,Real.coe_toNNReal t ht.le] using
      actualLifetimeRegularSpeedDensity_spectral_hasSum F R hNull hc hk e ψ lam hψ hψRep hEigen
        (Real.toNNReal_pos.mpr ht) ⟨x,hx⟩ ⟨y,hy⟩
  have hCont : ContinuousOn (uncurry (d (2*1))) (I ×ˢ I) := by
    exact actualLifetimeRegularSpeedDensity_continuousOn_uncurry F R hNull hc hk
      ((2*1 : ℝ).toNNReal) (Real.toNNReal_pos.mpr (by norm_num))
  have hLim := tendstoUniformlyOn_spectral_survival_ground ν I hSupport lam hLam ψ d hSeries
    hMeas hLp hOrth (s := 1) zero_lt_one hCont hK (fun x hx => (hStrict hx).2)
  have hDet (y : Fin (n+1) → ℝ) (hy : ∀ i, y i ∈ I) :
      spectralDeterminant (fun i : Fin (n+1) => ψ i.val) y =
        spectralDeterminant (fun i : Fin (n+1) => φ i.val) y := by
    unfold spectralDeterminant
    congr 1
    ext i j
    exact indicator_of_mem (hy j) _
  have hIntegral :
      (∫ y, spectralDeterminant (fun i : Fin (n+1) => ψ i.val) y ∂orderedSpectralMeasure ν (n+1)) =
        ∫ y, spectralDeterminant (fun i : Fin (n+1) => φ i.val) y ∂orderedSpectralMeasure ν (n+1) := by
    apply integral_congr_ae
    filter_upwards [ae_orderedSpectralMeasure_interior (n := n+1) ν hSupport] with y hy
    exact hDet y hy.2
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),Metric.tendstoUniformlyOn_iff.mp hLim ε hε]
    with t ht hNear x hx
  have hLaw := actualLifetimeRegularKMMeasure_real_univ_eq_integral F R hNull hc hk
    t.toNNReal (Real.toNNReal_pos.mpr ht) x (hStrict hx)
  change (actualLifetimeRegularKMMeasure F R hNull hc hk t.toNNReal x).real univ =
    ∫ y, determinantKernel (d t) x y ∂orderedSpectralMeasure ν (n+1) at hLaw
  simpa only [hDet x (hStrict hx).2,hIntegral,← hLaw] using hNear x hx

end InterlacingDiffusions.Stochastic.ScalarStartLaw
