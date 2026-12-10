module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualWindowEstimate
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedScalarWeightedWindowExit

/-! Integrate the scaled short-window estimates with the actual lower
drivers, upper determinant, and normalized fibre. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw ContinuousPathHorizon

attribute [local instance] constructedBrownianDriverMeasure_probability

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
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (X₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  {n : ℕ}

local notation "I" => Ioo l u
local notation "Row" => Fin (n+2) → ℝ
local notation "Pair" => Row × Row
local notation "Live" => interlacingLiveSet {z : Pair | equalInterlaces z.1 z.2} I I
local notation "Xi" => interiorStrictChamber I (n+2)
local notation "Kdual" => Y.actualFiniteMixedUpperInteriorKernel (m := n+2)
  Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "H" => actualFiniteMixedEqualNormalizer (n := n+1) R
local notation "Λ" => actualFiniteMixedEqualNormalizedLink (n := n+1) R
local notation "J" => actualFiniteMixedEqualJointDoobKernel (n := n+1)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "η" => fellerDoobEigenvalue
local notation "Ids" => Fin (n+2)
local notation "Ωdrv" => ConstructedBrownianDriverSpace Ids
local notation "Pdrv" => constructedBrownianDriverMeasure Ids
local notation "ReadLower" => (⟨Prod.snd,continuous_snd⟩ : C(Pair,Row))
local notation "V" => constructedOneWallUpperFamilies (W := E₂) (n := n+1) RY DY LY hbY hρ hNoise
local notation "z" => (fun (y : Xi) (i : Ids) =>
  (⟨y.val i,mem_insert_of_mem l (y.property.2 i)⟩ : ↑(insert l I : Set ℝ)))
local notation "raw" => (fun y : Xi => oneWallUpperVectorPath V (z y))
local notation "τ" => (fun y : Xi => oneWallUpperJointClock V (z y))
local notation "νY" => (volume.withDensity (actualPhysicalDualSpeed I a b ((l+u)/2) 1))

include F in
/-- The genuine short-window raw estimate integrates uniformly near
coincidence on the normalized upper starts. -/
theorem exists_finiteMixedEqual_windowEstimate_of_rawWeight
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ z', h z' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ∞)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) (g : Fin (n+2) → ℝ → ℝ)
    (hDet : ∀ x : Xi, ENNReal.ofReal (evaluationDeterminant g x.val) = H h x)
    (hg : ∀ j, ContDiffAt ℝ ((n+2)-1 : ℕ) (g j) x₀) (hW : derivativeDeterminant g x₀ ≠ 0)
    (xRef : Xi) (zRef : Live) (κ : Kernel Xi C(ℝ≥0,Pair)) [IsMarkovKernel κ]
    (M : MarkovTransitionFamily Live) (hM : ∀ s t, M.kernel s t = J rate h (t-s))
    (hFDD : ∀ x, HasMarkovFiniteDimensionalLaws (κ x)
      (fun t p => observationIn zRef id (p t)) (Λ h x) M)
    (hRead : ∀ x t, (fun p => (observationIn zRef id (p t)).val) =ᵐ[κ x] fun p => p t)
    (r s : ℝ) (w : ℝ → ℝ≥0∞) (hw : Measurable w) (hwFin : (∫⁻ z', w z' ∂νY) < ∞)
    (B₀ : ℝ≥0∞) (hB₀ : B₀ < ∞)
    (hFactor : ∀ (T : ℝ≥0), 0 < T → T ≤ 1 → ∀ ε > 0, ∀ y : Xi,
      ∀ D : Ωdrv → C(ℝ≥0,Row), Measurable D →
      MeasurableSet {ω | (T : WithTop ℝ≥0) < τ y ω} →
      (∀ᵐ ω ∂(Pdrv).restrict {ω | (T : WithTop ℝ≥0) < τ y ω}, ∀ t,
        D ω t = raw y (min t T) ω) →
      (∫⁻ ω in {ω | (T : WithTop ℝ≥0) < τ y ω},
        h (liveCarrierPath y (raw y) T ω) *
          (finiteMixedEqualLowerWindowExit (n := n) r s ε T).indicator (fun _ => (1 : ℝ≥0∞)) (D ω)
          ∂Pdrv) ≤
        B₀ * ((let U := (V 0).actual (z y 0)
          ∫⁻ ω in {ω | (T : WithTop ℝ≥0) < U.lifetime ω ∧
            ∃ t ≤ T, ε < |U.path t ω-U.path 0 ω|}, w (U.path T ω) ∂Pdrv) *
          ENNReal.ofReal (vandermonde (Fin.tail y.val)))) :
    ∃ (C : ℝ≥0∞) (d : ℝ), C < ∞ ∧ 0 < d ∧
      ∀ (x : Xi), (∀ i, |x.val i-x₀| ≤ d) → ∀ (T : ℝ≥0), 0 < T → T ≤ 1 → ∀ ε > 0,
        κ x (observeThrough ReadLower T ⁻¹' finiteMixedEqualLowerWindowExit (n := n) r s ε T)
          ≤ C * ((T : ℝ≥0∞)^2 / ENNReal.ofReal (ε^4)) := by
  let Cdrv := constructedBrownianDrivers_contract Ids
  have hNullDrv (N : Set Ωdrv) (hN : Pdrv N = 0) :
      MeasurableSet[constructedBrownianDriverFiltration Ids 0] N := Cdrv.2.2.2.2.2 N hN
  obtain ⟨G⟩ := exists_scalarTwoRegularSiegmundFamily (Cdrv.1 0)
    (constructedBrownianDriverFiltration Ids) (Cdrv.2.1 0) (Cdrv.2.2.1 0)
    (fun N _ hN => hNullDrv N hN) (A.swap Dₗ Dᵤ hlu) hlu
  obtain ⟨C₁,hScalar⟩ := exists_finiteMixedDual_alive_weighted_anchored_exit_borel_bound
    (V 0) hlu Dₗ Dᵤ G hNullDrv R RY DY LY hbY hρ hNoise
  obtain ⟨C₂,hC₂,d,hd,hNorm⟩ :=
    exists_actualFiniteMixedEqualNormalizedLink_uniform_tailRatio A R hlu h hh hPos hH g hx₀ hDet hg hW
  obtain ⟨C₃,hC₃,hSpeed⟩ := exists_finiteMixedEqual_lintegral_le_const_dualSpeed A R hlu
  let C₄ := ENNReal.ofReal (Real.exp |rate|)
  let D := ∫⁻ z', w z' ∂νY
  let C := C₄ * B₀ * C₂ * C₃ * C₁ * D
  have hC : C < ∞ := by
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB₀.ne)
          hC₂.ne) hC₃.ne) ENNReal.coe_ne_top) hwFin.ne)
  refine ⟨C,d,hC,hd,?_⟩
  intro x hx T hT hT₁ ε hε
  obtain ⟨W,hWm,hMaj,hIntegration⟩ := hScalar T ε hε w hw
  obtain ⟨K,hK,hPath,hLaw⟩ := F.exists_finiteMixedEqual_lowerWindowKernel X Y hlu Dₗ Dᵤ Y₀ hNull
    R RY DY L hb LY hbY hρ hNoise X₀ rate h hh hPos hEigen xRef zRef T
  choose _hP hs hL dec hDm hDec hRaw using hPath
  let E := finiteMixedEqualLowerWindowExit (n := n) r s ε T
  have hE := measurableSet_finiteMixedEqualLowerWindowExit (n := n) r s ε T
  let _ : IsProbabilityMeasure (κ x) := inferInstance
  have hWindow := hLaw (κ x) x M hM (hFDD x) (hRead x)
  have hb₀ (y : Xi) :
      (∫⁻ ω in {ω | (T : WithTop ℝ≥0) < τ y ω},
        h (liveCarrierPath y (raw y) T ω) * E.indicator (fun _ => (1 : ℝ≥0∞)) (dec y ω) ∂Pdrv)
        ≤ B₀ * (W (y.val 0) * ENNReal.ofReal (vandermonde (Fin.tail y.val))) := by
    refine (hFactor T hT hT₁ ε hε y (dec y) (hDm y) (hs y) (hRaw y)).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hMaj (z y 0)) bot_le) bot_le
  have hBound := finiteMixedEqualWindow_measure_le_of_rawFactors R h hh hPos x T Pdrv raw τ (η rate)
    (fellerDoobEigenvalue_pos_finite rate T) (κ x) K hWindow dec hDm hDec hs hL
    E hE W hWm B₀ C₂ hb₀ (hNorm x hx W hWm)
  have hInt : (∫⁻ z' in I, W z') ≤ C₃ * (((C₁ : ℝ≥0∞)*(T : ℝ≥0∞)^2 / ENNReal.ofReal (ε^4))*D) :=
    (hSpeed W hWm).trans (mul_le_mul_of_nonneg_left hIntegration bot_le)
  calc
    _ ≤ (η rate T)⁻¹ * B₀ * C₂ * ∫⁻ z' in I, W z' := hBound
    _ ≤ C₄ * B₀ * C₂ * (C₃ * (((C₁ : ℝ≥0∞)*(T : ℝ≥0∞)^2 / ENNReal.ofReal (ε^4))*D)) := by
      gcongr
      exact finiteMixed_inv_eigenvalue_le_of_le_one rate hT₁
    _ = _ := by simp only [C,div_eq_mul_inv]; ac_rfl

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
