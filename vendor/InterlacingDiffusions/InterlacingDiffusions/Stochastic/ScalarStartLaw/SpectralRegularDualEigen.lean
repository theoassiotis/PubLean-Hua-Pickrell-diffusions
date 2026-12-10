module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualSpectralNormalization
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallSpectralEndpointFlux
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSpectralEndpointFlux
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularAbsorbedKilledLaw

/-! The actual dual spectral eigenrelation in the conservative one-wall
and two-wall models of Proposition 3.39. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1400000

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators
open InterlacingDiffusions.Analysis
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

section OneWall

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall c k : ℝ}
  {W : ScalarOneWallExhaustion I isLower wall} {E : ScalarInteriorExhaustion I c}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) (hk : 0 < k)

local notation "kd" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "Khat" => (actualFellerKMKernel G R.dual hNull hc kd)

include D in
/-- A reflecting regular endpoint and an inaccessible opposite
endpoint, in either orientation, give the actual dual eigenvalue. -/
theorem actualDualSpectralWeight_eigen_of_one_wall {n : ℕ}
    (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
    {v : ℝ} (hv : v ∈ I)
    (hSigma : if isLower then scalarFellerUpperSigma a b I c k v = ⊤
      else scalarFellerLowerSigma a b I c k v = ⊤)
    (hSpeed : scalarSpeedMeasure a b I c k univ < ⊤)
    (φ : Fin (n+1) → ℝ → ℝ) (rate : Fin (n+1) → ℝ)
    (hφ : ∀ j, ContDiffOn ℝ n (φ j) I)
    (hφ₂ : ∀ j : Fin n, ContDiffOn ℝ 2 (φ j.succ) I)
    (hφM : ∀ j : Fin n, Measurable (φ j.succ))
    (hφL2 : ∀ j : Fin n, MemLp (φ j.succ) 2 (scalarSpeedMeasure a b I c k))
    (hGen : ∀ j : Fin n, EqOn (scalarDiffusionGenerator a b (φ j.succ))
      (fun y => -rate j.succ * φ j.succ y) I)
    (hScalar : ∀ (j : Fin n) (t : ℝ≥0) (x : I),
      (∫ y, φ j.succ y ∂F.law ⟨x.val,Or.inr x.property⟩ t) =
        Real.exp (-rate j.succ*(t:ℝ)) * φ j.succ x.val)
    (hECT : PositiveECTOn φ I) {d : ℝ} (hd : 0 < d) (hFirst : EqOn (φ 0) (fun _ => d) I)
    (t : ℝ≥0) (x : interiorStrictChamber I n) :
    (∫⁻ y, actualDualSpectralWeight a b c k φ y ∂Khat t x) =
      fellerDoobEigenvalue (-(∑ j : Fin n, rate j.succ)) t * actualDualSpectralWeight a b c k φ x := by
  have : IsFiniteMeasure (scalarSpeedMeasure a b I c k) := ⟨hSpeed⟩
  exact actualDualSpectralWeight_eigen_of_tails G R hNull hc hk φ rate hφ hφ₂
    (fun j => (hφL2 j).integrable (by norm_num)) hGen (fun j =>
      F.scaleFlux_tails_of_inaccessible_opposite_endpoint hNull R D L hb hρ hNoise hc hk
        hv hSigma hSpeed (φ j.succ) (hφM j) (hφ₂ j) (hφL2 j) (rate j.succ) (hGen j) (hScalar j))
    hECT hd hFirst t x

end OneWall

section TwoRegular

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun sample => B t sample - B s sample) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {W : ScalarTwoRegularExtension a b l u}
  {E : ScalarInteriorExhaustion (Ioo l u) ((l+u)/2)}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind W)
  (G : LifetimeScalarKernelFamily W.diffusion W.dualDrift E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)

local notation "I" => Ioo l u
local notation "c" => ((l+u)/2)
local notation "hc" => (show c ∈ I from ⟨by linarith,by linarith⟩)
local notation "μ" => scalarSpeedMeasure a b I c 1
local notation "RD" => (ScalarTwoRegularSiegmundFamily.dualInteriorRegular (E := W))
local notation "kd" => (one_div_pos.mpr (mul_pos (W.regular.positive c (mem_univ c)) one_pos))
local notation "Khat" => (actualFellerKMKernel G RD hNull hc kd)

include R in
/-- At two regular reflecting endpoints the speed is finite for the
actual compact scalar model, so no separate finiteness premise is needed. -/
theorem actualDualSpectralWeight_eigen_of_two_regular {n : ℕ}
    (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    (φ : Fin (n+1) → ℝ → ℝ) (rate : Fin (n+1) → ℝ)
    (hφ : ∀ j, ContDiffOn ℝ n (φ j) I)
    (hφ₂ : ∀ j : Fin n, ContDiffOn ℝ 2 (φ j.succ) I)
    (hφM : ∀ j : Fin n, Measurable (φ j.succ))
    (hφL2 : ∀ j : Fin n, MemLp (φ j.succ) 2 μ)
    (hGen : ∀ j : Fin n, EqOn (scalarDiffusionGenerator a b (φ j.succ))
      (fun y => -rate j.succ * φ j.succ y) I)
    (hScalar : ∀ (j : Fin n) (t : ℝ≥0) (x : ℝ), x ∈ I →
      (∫ y, φ j.succ y ∂F.ambientReflectedTimeKernel hlu hNull L hb t x) =
        Real.exp (-rate j.succ*(t:ℝ)) * φ j.succ x)
    (hECT : PositiveECTOn φ I) {d : ℝ} (hd : 0 < d) (hFirst : EqOn (φ 0) (fun _ => d) I)
    (t : ℝ≥0) (x : interiorStrictChamber I n) :
    (∫⁻ y, actualDualSpectralWeight a b c 1 φ y ∂Khat t x) =
      fellerDoobEigenvalue (-(∑ j : Fin n, rate j.succ)) t * actualDualSpectralWeight a b c 1 φ x := by
  have : IsFiniteMeasure μ := ScalarTwoRegularSiegmundFamily.twoRegular_speed_measure_isFinite hlu W
  have hInt (j : Fin n) : Integrable (φ j.succ) μ := (hφL2 j).integrable (by norm_num)
  have hTails (j : Fin n) := F.scaleFlux_tails_of_two_regular_reflecting hlu hNull L hb R
    (φ j.succ) (hφM j) (hφ₂ j) (hφL2 j) (rate j.succ) (hGen j) (hScalar j)
  let C (j : Fin n) := ‖rate j.succ‖ * ∫ z, ‖φ j.succ z‖ ∂μ
  have hBound (j : Fin n) (y : ℝ) (hy : y ∈ I) :
      ‖scalarScaleFlux a b c 1 (φ j.succ) y‖ ≤ C j :=
    norm_scaleFlux_le_of_upperTail (hInt j) (hTails j y hy).1
  refine actualDualSpectralWeight_eigen_of_scalar G RD R hNull hc one_pos kd φ rate hφ
    (fun j => (hφ₂ j).of_le (by norm_num)) (fun j => ⟨C j,hBound j⟩) ?_ hECT hd hFirst t x
  intro j y s
  let J := scalarScaleFlux a b c 1 (φ j.succ)
  obtain ⟨hC,hD⟩ := scaleFlux_dual_differential_eigenfunction R hc one_pos (φ j.succ)
    (hφ₂ j) (rate j.succ) (hGen j)
  have hExt : EqOn (scalarDiffusionGenerator W.diffusion W.dualDrift J)
      (fun z => -rate j.succ * J z) I := fun z hz =>
    (W.dual_source_generator_eq hz J).trans (hD hz)
  obtain ⟨hL,hU⟩ := tendsto_scaleFlux_compact_endpoints_of_tails R
    (exhaustionAtStart E (startingStage E y) (mem_startingStage E y)) (hInt j) (hTails j)
  rw [G.kernel_apply RD]
  exact (G.interior y).killedLaw_eigen_of_bounded_eigenfunction RD J hC (rate j.succ) hExt
    (C j).toNNReal (fun z hz => (hBound j z hz).trans (Real.le_coe_toNNReal _)) hL hU s

end TwoRegular

end InterlacingDiffusions.Stochastic.ScalarStartLaw
