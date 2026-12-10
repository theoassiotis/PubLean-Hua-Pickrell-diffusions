module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularJointStateRestart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularInteriorEdgePush

/-! The actual strict joint restart at one regular endpoint carries a
uniform physical edge estimate on every fixed interior chart. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1700000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

open ScalarStartLaw ContinuousPathHorizon PositiveTimePathLaw

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω - B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion I isLower wall} {E₀ : ScalarInteriorExhaustion I c}
  (X₀ : OneWallLifetimeKernelFamily a b W hB₀ ℱ₀ hB₀a hind₀)
  (Y₀ : LifetimeScalarKernelFamily a (fun r => deriv a r-b r) E₀ hB₀ ℱ₀ hB₀a hind₀)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
    else scalarFellerLowerSigma a b I c k q₀.val = ⊤)
  {n : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
  (B : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hB : ∀ i, IsBrownianReal (B i) P) (hBm : ∀ i t, Measurable (B i t))
  (hBi : iIndepFun (fun i ω t => B i t ω) P)
  (x : interiorStrictChamber I (n+2)) (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞)

local notation "Y" => interiorStrictChamber I (n+1)
local notation "Xi" => interiorStrictChamber I (n+2)
local notation "Live" => interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I
local notation "hf" => (h ∘ (liveYProjection : Live → Y))
local notation "η" => fellerDoobEigenvalue rate
local notation "Kdual" => actualFellerKMKernel (n := n+1) Y₀ R.dual hNull₀ hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "Qh" => X₀.actualOneWallUnequalYDoobKernel (n := n) Y₀ R D hNull₀ hc hk
  L hb hρ hNoise q₀ u v huv hSigma

include hB hBm hBi q₀ huv hSigma in
/-- The literal strict joint restart law of the regular-wall Doob kernel
has the original SDER, exact starting pair, and uniform bounds on both
outer physical regulators stopped at any fixed interior chart exit. -/
theorem exists_actualOneWallUnequalJointStartFullLaw_withInteriorEdgeBounds
    (y : StrictUnequalInitialFibre x) (z₀ : Live)
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η t * h y) :
    let z := regularStrictFibrePair (wall := wall) x R.ordConnected y
    ∃ (ν : Measure C(ℝ≥0,V)) (hν : IsProbabilityMeasure ν),
      let _ := hν
      let Jobs (t : ℝ≥0) (p : C(ℝ≥0,V)) := observationIn z₀ (fun q : V => q.1) (p t)
      HasCanonicalOneWallReflectedSDER ν a b I w isLower wall ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : C(ℝ≥0,V) =>
          canonicalReflectedDriverVector (f t)-canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) ν) ∧
      iIndepFun (fun i (f : C(ℝ≥0,V)) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : C(ℝ≥0,V) => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ p ∂ν, ∀ t : ℝ≥0, (p t).1 ∈ Live) ∧
      (∀ᵐ p ∂ν, (p 0).1 = z.val) ∧
      (∃ M : MarkovTransitionFamily Live,
        (∀ s t, M.kernel s t = Qh (t-s) (η (t-s)) h) ∧
        HasMarkovFiniteDimensionalLaws ν Jobs (Measure.dirac z) M) ∧
      ∀ {l u : ℝ}, Icc l u ⊆ I → (∀ i, x.val i ∈ Ioo l u) →
        ∀ {T : ℝ≥0}, 0 < T → ∀ (D : ℝ≥0), (∀ x ∈ Icc l u, ‖b x‖ ≤ (D : ℝ)) →
          ∀ i, ((w).lower i = none ∨ (w).upper i = none) → ∀ lower : Bool,
            (∫⁻ f, coincidenceStoppedPushPayoff (jointIntervalChartSensor l u) T lower i
              (canonicalReflectedPositionPushPaths f) ∂ν) ≤ ENNReal.ofReal (u-l+(T : ℝ)*(D : ℝ)) := by
  intro z
  let μ : Measure (StrictUnequalInitialFibre x) := Measure.dirac y
  let _ : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  let _ : IsProbabilityMeasure (μ.prod P).completion := completion_probability _
  obtain ⟨C,ν,F,hν,hSDER,hVector,hDrivers,hLower,hLive,hAtZero,hF,hWindow,hLaw,hHorizon,
    _,_,_,hFDD,_,_,_,_,hCharts⟩ :=
    exists_actualOneWallUnequalJointStartFullLaw X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
      q₀ u v huv hSigma P B hB hBm hBi x rate h y z₀ Ly hyb hh hPosFin hEigen
  refine ⟨ν,hν,hSDER,hVector,hDrivers,hLower,hLive,hAtZero,hFDD,?_⟩
  intro l u hSeg hX T hT D hD i hWall lower
  obtain ⟨A⟩ := hCharts hSeg hX hT
  let m := ⌈T⌉₊
  have hTm : T ≤ (m : ℝ≥0) := Nat.le_ceil _
  let _ := (hHorizon m).1
  have ht := (hHorizon m).2.1
  have hl := (hHorizon m).2.2
  have hp := Filter.Eventually.mono (Filter.Eventually.and (ht.absolutelyContinuous.ae_le hWindow) hl)
    fun _ hω => hω.1 m hω.2
  have hFMeas := (hF m).mono (Filtration.le _ _) le_rfl
  exact A.lintegral_canonicalChartEdgePush_le_of_horizonLaw i hWall
    (ht.brownian i) (ht.coordinate_increment_indep i) ht.absolutelyContinuous
    (initialProductCompleteFiltration_null_initial _ _ _) ν m (F m) hFMeas hp (hLaw m) hl hTm R hSeg D hD lower

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
