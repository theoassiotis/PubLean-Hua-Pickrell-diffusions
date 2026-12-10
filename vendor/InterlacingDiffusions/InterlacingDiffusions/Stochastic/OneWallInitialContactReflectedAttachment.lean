module

public import InterlacingDiffusions.Stochastic.InitialContactReflectedAttachment
public import InterlacingDiffusions.Stochastic.OneWallCenteredCanonicalSDERRestart

/-! Attach the actual one-wall equation, its physical regulator, and
the original Brownian record at the common initial position. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [LT κ]

local notation "Pair" => (ι → ℝ) × (κ → ℝ)
local notation "Row" => (ι → ℝ)
local notation "Inc" => Row × Row × Row
local notation "V" => ReflectedPathValues ι κ
local notation "Path" => C(ℝ≥0,V)
local notation "Tail" => C(PositiveTime,V)

/-- The one-wall equation through time zero follows from the canonical
equations on the deterministic centered restarts of a continuous record. -/
theorem hasCanonicalOneWallReflectedSDER_of_centered_restarts
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (w : InterlacingWallIndices ι κ) {isLower : Bool} {wall : ℝ}
    (Dwall : ScalarRegularEndpointLimits a b I wall)
    (ν : Measure Path) [IsProbabilityMeasure ν]
    (x₀ : Pair) (hx₀ : ∀ i, x₀.1 i ∈ insert wall I)
    (hInit : ∀ᵐ (p : Path) ∂ν, p 0 = (x₀,0))
    (δ : ℕ → ℝ≥0) (hAnti : Antitone δ) (hLim : Tendsto δ atTop (𝓝 0))
    (hB : ∀ i, IsBrownianReal (fun (t : ℝ≥0) (p : Path) => canonicalReflectedDriver i (p t)) ν)
    (hRest : ∀ n,
      let Q := ν.map (shiftCentered (δ n))
      letI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
        (measurable_shiftCentered (E := Pair) (G := Inc) (δ n)).aemeasurable).2 inferInstance
      HasCanonicalOneWallReflectedSDER Q a b I w isLower wall) :
    HasCanonicalOneWallReflectedSDER ν a b I w isLower wall := by
  obtain ⟨ha,hb⟩ := Dwall.continuousOn_insertWall R
  apply (hasCanonicalContactSDER_oneWall_iff w isLower wall ν).mp
  apply hasCanonicalContactSDER_of_centered_restarts (R.isOpen.measurableSet.insert wall)
    ha hb (oneWallLowerContactGap w isLower wall) (oneWallUpperContactGap w isLower wall)
    ν x₀ hx₀ hInit δ hAnti hLim hB
  intro n
  let T := shiftCentered (E := Pair) (G := Inc) (δ n)
  let : IsProbabilityMeasure (ν.map T) := (Measure.isProbabilityMeasure_map_iff
    (measurable_shiftCentered (E := Pair) (G := Inc) (δ n)).aemeasurable).2 inferInstance
  exact (hasCanonicalContactSDER_oneWall_iff w isLower wall (ν.map T)).mpr (hRest n)

/-- Uniform bounds on each positive-restart push attach the original
one-wall reflected SDER at the common start, with literal centered tails. -/
theorem exists_canonicalOneWallReflectedSDER_of_bounded_restart_pushes
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (w : InterlacingWallIndices ι κ) {isLower : Bool} {wall : ℝ}
    (Dwall : ScalarRegularEndpointLimits a b I wall)
    (ν : Measure Tail) [IsProbabilityMeasure ν]
    (x₀ : Pair) (hx₀ : ∀ i, x₀.1 i ∈ insert wall I)
    (hPosLimit : ∀ᵐ p ∂ν, Tendsto (fun t : PositiveTime => (p t).1) zeroGerm (𝓝 x₀))
    (δ : ℕ → ℝ≥0) (hAnti : Antitone δ) (hPos : ∀ n, 0 < δ n) (hLim : Tendsto δ atTop (𝓝 0))
    (hAnchor : ∀ᵐ p ∂ν, (p ⟨δ 0,hPos 0⟩).2 = 0)
    (μ : Measure C(ℝ≥0,Row)) (hZero : ∀ᵐ p ∂μ, p 0 = 0)
    (hBrown : ∀ i : ι, IsBrownianReal (fun (t : ℝ≥0) (p : C(ℝ≥0,Row)) => p t i) μ)
    (hNoise : ∀ n,
      (ν.map (restrictCentered ⟨δ n,hPos n⟩)).map
        (fun p : Path => canonicalReflectedDriverVector.comp p) = μ.map (elapsedAdditive (δ n)))
    (hRest : ∀ n,
      let Q := ν.map (restrictCentered (E := Pair) (G := Inc) ⟨δ n,hPos n⟩)
      letI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
        (measurable_restrictCentered (E := Pair) (G := Inc) ⟨δ n,hPos n⟩).aemeasurable).2 inferInstance
      HasCanonicalOneWallReflectedSDER Q a b I w isLower wall)
    (terminalL terminalU : ι → Tail → ℝ)
    (hTerminalL : ∀ i, Measurable (terminalL i)) (hTerminalU : ∀ i, Measurable (terminalU i))
    (K : ι → ℝ≥0∞) (hK : ∀ i, K i < ∞)
    (hBoundL : ∀ i n,
      (∫⁻ p, ENNReal.ofReal (terminalL i p - (p ⟨δ n,hPos n⟩).2.1 i) ∂ν) ≤ K i)
    (hBoundU : ∀ i n,
      (∫⁻ p, ENNReal.ofReal (terminalU i p - (p ⟨δ n,hPos n⟩).2.2.1 i) ∂ν) ≤ K i) :
    ∃ (F : Tail → Path) (hF : Measurable F),
      let P := ν.map F
      letI : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
      HasCanonicalOneWallReflectedSDER P a b I w isLower wall ∧
      (∀ᵐ p ∂ν, F p 0 = (x₀,0) ∧ ∀ t : PositiveTime, (F p t.val).1 = (p t).1) ∧
      P.map (fun p : Path => canonicalReflectedDriverVector.comp p) = μ ∧
      ∀ n, P.map (shiftCentered (δ n)) = ν.map (restrictCentered ⟨δ n,hPos n⟩) := by
  obtain ⟨ha,hb⟩ := Dwall.continuousOn_insertWall R
  let lower := oneWallLowerContactGap w isLower wall
  let upper := oneWallUpperContactGap w isLower wall
  have hRest' (n : ℕ) :
      let Q := ν.map (restrictCentered (E := Pair) (G := Inc) ⟨δ n,hPos n⟩)
      letI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
        (measurable_restrictCentered (E := Pair) (G := Inc) ⟨δ n,hPos n⟩).aemeasurable).2 inferInstance
      HasCanonicalContactSDER Q a b (insert wall I)
        (fun i => (lower i).comp canonicalReflectedPair)
        (fun i => (upper i).comp canonicalReflectedPair) := by
    let T := restrictCentered (E := Pair) (G := Inc) ⟨δ n,hPos n⟩
    let : IsProbabilityMeasure (ν.map T) := (Measure.isProbabilityMeasure_map_iff
      (measurable_restrictCentered (E := Pair) (G := Inc) ⟨δ n,hPos n⟩).aemeasurable).2 inferInstance
    exact (hasCanonicalContactSDER_oneWall_iff w isLower wall (ν.map T)).mpr (hRest n)
  obtain ⟨F,hF,hContact,hInit,hDriver,hTail⟩ := exists_canonicalContactSDER_of_bounded_restart_pushes
    (R.isOpen.measurableSet.insert wall) ha hb lower upper ν
    x₀ hx₀ hPosLimit δ hAnti hPos hLim hAnchor μ hZero hBrown hNoise hRest'
    terminalL terminalU hTerminalL hTerminalU K hK hBoundL hBoundU
  let P := ν.map F
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  exact ⟨F,hF,(hasCanonicalContactSDER_oneWall_iff w isLower wall P).mp hContact,
    hInit,hDriver,hTail⟩

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
