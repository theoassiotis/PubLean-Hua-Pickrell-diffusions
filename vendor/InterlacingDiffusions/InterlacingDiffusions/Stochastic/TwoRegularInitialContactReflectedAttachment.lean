module

public import InterlacingDiffusions.Stochastic.InitialContactReflectedAttachment
public import InterlacingDiffusions.Stochastic.OneWallCenteredCanonicalSDERRestart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularCanonicalCouplingLaw

/-! Attach the original two-wall equations, individual regulators, and
Brownian records at the common initial position. -/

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
open TwoRegularJointRandomStage

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [LT κ]

local notation "Pair" => (ι → ℝ) × (κ → ℝ)
local notation "Row" => (ι → ℝ)
local notation "Inc" => Row × Row × Row
local notation "V" => ReflectedPathValues ι κ
local notation "Path" => C(ℝ≥0,V)
local notation "Tail" => C(PositiveTime,V)

theorem twoRegularLowerContactGap_zero_iff
    (w : InterlacingWallIndices ι κ) (l : ℝ) (i : ι) (z : (ι → ℝ) × (κ → ℝ)) :
    twoRegularLowerContactGap w l i z = 0 ↔
      (∃ k, w.lower i = some k ∧ z.1 i = z.2 k) ∨ (w.lower i = none ∧ z.1 i = l) := by
  cases h : w.lower i <;> simp [twoRegularLowerContactGap,h,sub_eq_zero]

theorem twoRegularUpperContactGap_zero_iff
    (w : InterlacingWallIndices ι κ) (u : ℝ) (i : ι) (z : (ι → ℝ) × (κ → ℝ)) :
    twoRegularUpperContactGap w u i z = 0 ↔
      (∃ k, w.upper i = some k ∧ z.1 i = z.2 k) ∨ (w.upper i = none ∧ z.1 i = u) := by
  cases h : w.upper i <;> simp [twoRegularUpperContactGap,h,sub_eq_zero] <;> exact eq_comm

omit [Fintype ι] [Fintype κ] [LT κ] in
private theorem twoRegular_continuousOn_coefficients
    {a b : ℝ → ℝ} {l u : ℝ} (E : ScalarTwoRegularExtension a b l u) :
    ContinuousOn a (Icc l u) ∧ ContinuousOn b (Icc l u) :=
  ⟨(E.regular.diffusion.continuousOn.mono (subset_univ _)).congr
      (fun _ hx => (E.diffusion_eq hx).symm),
    (E.regular.drift.mono (subset_univ _)).congr
      (fun _ hx => (E.drift_eq hx).symm)⟩

/-- The two-wall contact gaps encode exactly the moving and physical
supports in the canonical equation. -/
theorem hasCanonicalContactSDER_twoRegular_iff
    {a b : ℝ → ℝ} {l u : ℝ} (w : InterlacingWallIndices ι κ) (ν : Measure Path) [IsProbabilityMeasure ν] :
    HasCanonicalContactSDER ν a b (Icc l u)
      (fun i => (twoRegularLowerContactGap w l i).comp canonicalReflectedPair)
      (fun i => (twoRegularUpperContactGap w u i).comp canonicalReflectedPair) ↔
    HasCanonicalTwoRegularReflectedSDER ν a b l u w := by
  constructor
  · intro h i
    obtain ⟨hB,hInd,hKa,hKc,hIn,hEq,hL,hU⟩ := h i
    exact ⟨hB,hInd,hKa,hKc,hIn,hEq,
      hL.mono (fun p hp => ⟨hp.1,hp.2.1,hp.2.2.mono fun t ht =>
        (twoRegularLowerContactGap_zero_iff w l i (p t).1).mp ht⟩),
      hU.mono (fun p hp => ⟨hp.1,hp.2.1,hp.2.2.mono fun t ht =>
        (twoRegularUpperContactGap_zero_iff w u i (p t).1).mp ht⟩)⟩
  · intro h i
    obtain ⟨hB,hInd,hKa,hKc,hIn,hEq,hL,hU⟩ := h i
    exact ⟨hB,hInd,hKa,hKc,hIn,hEq,
      hL.mono (fun p hp => ⟨hp.1,hp.2.1,hp.2.2.mono fun t ht =>
        (twoRegularLowerContactGap_zero_iff w l i (p t).1).mpr ht⟩),
      hU.mono (fun p hp => ⟨hp.1,hp.2.1,hp.2.2.mono fun t ht =>
        (twoRegularUpperContactGap_zero_iff w u i (p t).1).mpr ht⟩)⟩

/-- Deterministic restart retains the original two-wall equation,
including both individual pushes on the true physical carrier. -/
theorem centeredRestart_hasCanonicalTwoRegularReflectedSDER
    {a b : ℝ → ℝ} {l u : ℝ} (E : ScalarTwoRegularExtension a b l u)
    (w : InterlacingWallIndices ι κ)
    (ν : Measure Path) [IsProbabilityMeasure ν] (s : ℝ≥0)
    (h : HasCanonicalTwoRegularReflectedSDER ν a b l u w) :
    let Q := ν.map (shiftCentered (E := Pair) (G := Inc) s)
    letI : IsProbabilityMeasure Q :=
      (Measure.isProbabilityMeasure_map_iff (measurable_shiftCentered (E := Pair) (G := Inc) s).aemeasurable).2
        inferInstance
    HasCanonicalTwoRegularReflectedSDER Q a b l u w := by
  let Q := ν.map (shiftCentered (E := Pair) (G := Inc) s)
  let : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (measurable_shiftCentered (E := Pair) (G := Inc) s).aemeasurable).2
      inferInstance
  obtain ⟨ha,hb⟩ := twoRegular_continuousOn_coefficients E
  exact (hasCanonicalContactSDER_twoRegular_iff w Q).mp
    (centeredRestart_hasCanonicalContactSDER isClosed_Icc.isLocallyClosed ha hb
      (twoRegularLowerContactGap w l) (twoRegularUpperContactGap w u) ν s
      ((hasCanonicalContactSDER_twoRegular_iff w ν).mpr h))

/-- The two-wall equation through time zero follows from the canonical
equations on the deterministic centered restarts of a continuous record. -/
theorem hasCanonicalTwoRegularReflectedSDER_of_centered_restarts
    {a b : ℝ → ℝ} {l u : ℝ} (E : ScalarTwoRegularExtension a b l u)
    (w : InterlacingWallIndices ι κ)
    (ν : Measure Path) [IsProbabilityMeasure ν]
    (x₀ : Pair) (hx₀ : ∀ i, x₀.1 i ∈ Icc l u)
    (hInit : ∀ᵐ (p : Path) ∂ν, p 0 = (x₀,0))
    (δ : ℕ → ℝ≥0) (hAnti : Antitone δ) (hLim : Tendsto δ atTop (𝓝 0))
    (hB : ∀ i, IsBrownianReal (fun (t : ℝ≥0) (p : Path) => canonicalReflectedDriver i (p t)) ν)
    (hRest : ∀ n,
      let Q := ν.map (shiftCentered (δ n))
      letI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
        (measurable_shiftCentered (E := Pair) (G := Inc) (δ n)).aemeasurable).2 inferInstance
      HasCanonicalTwoRegularReflectedSDER Q a b l u w) :
    HasCanonicalTwoRegularReflectedSDER ν a b l u w := by
  obtain ⟨ha,hb⟩ := twoRegular_continuousOn_coefficients E
  apply (hasCanonicalContactSDER_twoRegular_iff w ν).mp
  apply hasCanonicalContactSDER_of_centered_restarts isClosed_Icc.measurableSet
    ha hb (twoRegularLowerContactGap w l) (twoRegularUpperContactGap w u)
    ν x₀ hx₀ hInit δ hAnti hLim hB
  intro n
  let T := shiftCentered (E := Pair) (G := Inc) (δ n)
  let : IsProbabilityMeasure (ν.map T) := (Measure.isProbabilityMeasure_map_iff
    (measurable_shiftCentered (E := Pair) (G := Inc) (δ n)).aemeasurable).2 inferInstance
  exact (hasCanonicalContactSDER_twoRegular_iff w (ν.map T)).mpr (hRest n)

/-- Uniform bounds on each positive-restart push attach the original
two-wall reflected SDER at the common start, with literal centered tails. -/
theorem exists_canonicalTwoRegularReflectedSDER_of_bounded_restart_pushes
    {a b : ℝ → ℝ} {l u : ℝ} (E : ScalarTwoRegularExtension a b l u)
    (w : InterlacingWallIndices ι κ)
    (ν : Measure Tail) [IsProbabilityMeasure ν]
    (x₀ : Pair) (hx₀ : ∀ i, x₀.1 i ∈ Icc l u)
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
      HasCanonicalTwoRegularReflectedSDER Q a b l u w)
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
      HasCanonicalTwoRegularReflectedSDER P a b l u w ∧
      (∀ᵐ p ∂ν, F p 0 = (x₀,0) ∧ ∀ t : PositiveTime, (F p t.val).1 = (p t).1) ∧
      P.map (fun p : Path => canonicalReflectedDriverVector.comp p) = μ ∧
      ∀ n, P.map (shiftCentered (δ n)) = ν.map (restrictCentered ⟨δ n,hPos n⟩) := by
  obtain ⟨ha,hb⟩ := twoRegular_continuousOn_coefficients E
  let lower := twoRegularLowerContactGap w l
  let upper := twoRegularUpperContactGap w u
  have hRest' (n : ℕ) :
      let Q := ν.map (restrictCentered (E := Pair) (G := Inc) ⟨δ n,hPos n⟩)
      letI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
        (measurable_restrictCentered (E := Pair) (G := Inc) ⟨δ n,hPos n⟩).aemeasurable).2 inferInstance
      HasCanonicalContactSDER Q a b (Icc l u)
        (fun i => (lower i).comp canonicalReflectedPair)
        (fun i => (upper i).comp canonicalReflectedPair) := by
    let T := restrictCentered (E := Pair) (G := Inc) ⟨δ n,hPos n⟩
    let : IsProbabilityMeasure (ν.map T) := (Measure.isProbabilityMeasure_map_iff
      (measurable_restrictCentered (E := Pair) (G := Inc) ⟨δ n,hPos n⟩).aemeasurable).2 inferInstance
    exact (hasCanonicalContactSDER_twoRegular_iff w (ν.map T)).mpr (hRest n)
  obtain ⟨F,hF,hContact,hInit,hDriver,hTail⟩ := exists_canonicalContactSDER_of_bounded_restart_pushes
    isClosed_Icc.measurableSet ha hb lower upper ν
    x₀ hx₀ hPosLimit δ hAnti hPos hLim hAnchor μ hZero hBrown hNoise hRest'
    terminalL terminalU hTerminalL hTerminalU K hK hBoundL hBoundU
  let P := ν.map F
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  exact ⟨F,hF,(hasCanonicalContactSDER_twoRegular_iff w P).mp hContact,
    hInit,hDriver,hTail⟩

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
