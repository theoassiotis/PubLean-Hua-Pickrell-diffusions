module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualJointFibreLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualCanonicalOwnCurvature

/-! The original strict joint finite mixed restart law identifies its
canonical stopped moving push by actual smooth own-gap occupation. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw OneWallLifetimeKernelFamily ContinuousPathHorizon PositiveTimePathLaw
open FiniteMixedEqualRawPrefixData

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {A : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P) (hB := hB) (ℱ := ℱ) (hBa := hBa)
    (hind := hind) A)
  {E₁ : ScalarOneWallExhaustion (Ioo l u) false u}
  {E₂ : ScalarOneWallExhaustion (Ioo l u) true l}
  (X : OneWallLifetimeKernelFamily a b E₁ hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a A.dualDrift E₂ hB ℱ hBa hind)
  (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (Y₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind (A.swap Dₗ Dᵤ hlu))
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (RY : ScalarDiffusionRegularOn a A.dualDrift (Ioo l u))
  (DY : ScalarRegularEndpointLimits a A.dualDrift (Ioo l u) l)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (LY : ℝ≥0) (hbY : LipschitzOnWith LY A.dualDrift (Ioo l u))
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y)) ^ 2 ≤ ρ |x-y|)
  (X₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  {n : ℕ}

local notation "Row" => Fin (n+1) → ℝ
local notation "Pair" => Row × Row
local notation "weak" => {z : Pair | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak (Ioo l u) (Ioo l u)
local notation "Xi" => interiorStrictChamber (Ioo l u) (n+1)
local notation "Values" => ReflectedPathValues (Fin (n+1)) (Fin (n+1))
local notation "Kdual" => actualFiniteMixedUpperInteriorKernel (m := n+1) Y Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "J" => actualFiniteMixedEqualJointDoobKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀

local notation "Path" => C(ℝ≥0,Values)
local notation "Read" => canonicalReflectedPositionPushPaths (ι := Fin (n+1)) (κ := Fin (n+1))
local notation "w" => InterlacingWallIndices.equal (n+1)

include F in
/-- At a strict restart pair, the canonical moving push is precisely the
limit in probability of the literal bracket-weighted smooth curvature.
The original lower-only Doob tilt and original killing exhaustion witness
this identity for any canonical full row with the same joint laws. -/
theorem tendstoInMeasure_finiteMixedEqualJointRestart_ownCurvature
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = fellerDoobEigenvalue rate t * h y)
    (z₀ : Live) (M : MarkovTransitionFamily Live) (hM : ∀ s t, M.kernel s t = J rate h (t-s))
    (z : Live) (hz : z ∈ finiteMixedEqualStrictStates l u (n+1))
    (ν : Measure Path) (hRow : FiniteMixedEqualJointFibreLaw a b z₀ (Measure.dirac z) M ν)
    (sensor : C(Pair,ℝ)) (T : ℝ≥0) (lower : Bool) (i j : Fin (n+1))
    (hOwn : if lower then (w).lower i = some j else (w).upper i = some j)
    (hStart : 0 ≤ sensor z.val) (hChart : ∀ q, 0 ≤ sensor q → q.1 i ∈ Ioo l u) :
    TendstoInMeasure ν (fun k p => (coincidenceStoppedOccupationPayoff sensor T
      (ownCurvatureCost A lower i j k) (Read p)).toReal) atTop
      (fun p => (coincidenceStoppedPushPayoff sensor T lower i (Read p)).toReal) := by
  obtain ⟨x,y,hy⟩ := exists_finiteMixedStrictFibrePair_eq_of_mem hz
  let μ : Measure (StrictEqualInitialFibre x) := Measure.dirac y
  let : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  obtain ⟨C,ν',Seg,N,hN,hRow',hSeg,hLaw,hEq,hHorizon,hBorig,hAorig,hIorig,hCross,hJoint,κ,⟨Craw⟩,_⟩ :=
    F.exists_actualFiniteMixedEqualDoobFullLaw_on_strictFibre_withInteriorCharts X Y hlu Dₗ Dᵤ Y₀ hNull
      R RY DY L hb LY hbY hρ hNoise X₀ x μ rate h hh hPosFin hEigen z₀
  have hTrans : N = M := by
    have hk : N.kernel = M.kernel := funext fun s => funext fun t => (hN s t).trans (hM s t).symm
    cases N
    cases M
    cases hk
    rfl
  have hInit : μ.map StrictEqualInitialFibre.pair = Measure.dirac z := by
    rw [show μ = Measure.dirac y from rfl,
      Measure.map_dirac' StrictEqualInitialFibre.pair_embedding.measurable,hy]
  have hRow'' : FiniteMixedEqualJointFibreLaw a b z₀ (Measure.dirac z) M ν' := hInit ▸ hTrans ▸ hRow'
  rw [hRow.law_eq A hRow'']
  let cap := ⌈T⌉₊
  have hTcap : T ≤ (cap : ℝ≥0) := Nat.le_ceil _
  let Pdrv := constructedBrownianDriverMeasure (Fin (n+1) ⊕ Fin (n+1))
  let : IsProbabilityMeasure Pdrv := constructedBrownianDriverMeasure_probability _
  let : IsProbabilityMeasure (μ.prod Pdrv).completion := completion_probability _
  let := (hHorizon cap).1
  have hDirac : ∀ᵐ p ∂μ, p = y := by simp [μ,ae_dirac_eq]
  have hFactor := initialProductCompleteFiltration_initial_hasLaw μ Pdrv
  have hSample : ∀ᵐ ω : InitialProductSpace μ Pdrv ∂(μ.prod Pdrv).completion, ω.1 = y :=
    ae_of_ae_map hFactor.aemeasurable (hFactor.map_eq.symm ▸ hDirac)
  have hStart' : ∀ᵐ ω ∂(μ.prod Pdrv).completion, 0 ≤ sensor (C.observation 0 ω) := by
    filter_upwards [hSample] with ω hs
    rw [C.initial ω,hs]
    have hPair : (x.val,y.lowerState) = y.pair.val := Prod.ext y.upper_eq.symm rfl
    rw [hPair,hy]
    exact hStart
  have hTilt := (hHorizon cap).2.1
  have hFMeas := (hSeg cap).mono (Filtration.le _ _) le_rfl
  exact Craw.canonical_curvature_tendsto_ownPush A hCross hJoint hTilt.absolutelyContinuous
    (fun S _ hS => initialProductCompleteFiltration_null_initial μ Pdrv _ S hS)
    sensor T lower i j hOwn hStart' hChart ν' cap (Seg cap) hFMeas hTcap (hEq cap) (hLaw cap)
    (hHorizon cap).2.2

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
