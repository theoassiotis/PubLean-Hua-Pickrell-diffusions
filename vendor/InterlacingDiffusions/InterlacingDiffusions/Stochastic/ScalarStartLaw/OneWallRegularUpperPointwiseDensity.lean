module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUpperKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularTerminalPrimitive
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Order.Lattice

/-! Pointwise signs for the actual one-wall Karlin–McGregor density
on the open terminal chamber. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (u v q₀ : I) (huv : u.val < v.val)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀ = ⊤
      else scalarFellerLowerN a b I c k q₀ = ⊤))

local notation "p" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
local notation "State" => insert wall I

include q₀ huv hEnd in
/-- The literal determinant is pointwise nonnegative on its open
positive-time terminal chamber by continuity and the checked killed law. -/
theorem actualOneWallUpperDensity_nonneg
    {n : ℕ} {t : ℝ≥0} (ht : 0 < t)
    (x : interiorStrictChamber State (n+1)) (y : interiorStrictChamber I (n+1)) :
    0 ≤ determinantKernel (p t u v) x.val y.val := by
  let U : Set (Fin (n+1) → ℝ) := interiorStrictChamber I (n+1)
  let M : Measure (Fin (n+1) → ℝ) := volume.restrict U
  let g := determinantKernel (p t u v) x.val
  have hU := isOpen_interiorStrictChamber R.isOpen (n+1)
  have hPos : 0 ≤ᵐ[M] g := by
    filter_upwards [(F.actualOneWallUpperKernel_properties G R D hNull hc hk L hb hρ hNoise
      u v q₀ huv hEnd ht x).1,ae_restrict_mem hU.measurableSet] with q hq hqu
    rw [F.determinantKernel_upperScalarDensity_eq G R D hNull hc hk L hb hρ hNoise
      u v t x.property.2 hqu.2] at hq
    exact hq
  have hContinuous : ContinuousOn g U := by
    have hM : ContinuousOn (fun q : (Fin (n+1) → ℝ) =>
        fun i j : Fin (n+1) => p t u v (x.val i) (q j)) U := by
      refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
      exact (F.averagedDensity_continuousOn_terminal_insertWall G R D hNull hc hk L hb hρ hNoise
        q₀ u v huv hEnd ht (x.property.2 i)).comp (continuous_apply j).continuousOn
          (fun q hq => hq.2 j)
    exact continuous_id.matrix_det.comp_continuousOn hM
  have heq : g =ᵐ[M] (fun q => max (g q) 0) := hPos.mono fun _ h => (max_eq_left h).symm
  have he := (Measure.eqOn_open_of_ae_eq (μ := volume) heq hU hContinuous
    (hContinuous.sup continuousOn_const)) y.property
  change 0 ≤ g y.val
  rw [he]
  exact le_max_right (g y.val) 0

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
