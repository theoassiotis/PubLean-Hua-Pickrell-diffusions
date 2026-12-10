module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedConfluentEntrance
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallUpperKilledCarrierReference

/-! Transfer of ambient almost-everywhere properties to a surviving raw terminal row. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The fixed-time physical terminal law under the original survival
restriction is the ambient pushforward of its typed killed row. -/
theorem OneWallUpperKilledCarrierReference.map_surviving_terminal
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {n : ℕ} {I : Set ℝ} {wall : ℝ} (hI : IsOpen I) {x : interiorStrictChamber I (n+1)}
    {K : ℝ≥0 → Kernel (interiorStrictChamber I (n+1)) (interiorStrictChamber I (n+1))}
    {Y : ℝ≥0 → Ω → Fin (n+1) → ℝ} {τ : Ω → WithTop ℝ≥0}
    (C : OneWallUpperKilledCarrierReference P ℱ wall x K Y τ) (T : ℝ≥0) :
    (P.restrict {ω | (T : WithTop ℝ≥0) < τ ω}).map (Y T) = (K T x).map Subtype.val := by
  have hS : MeasurableSet (interiorStrictChamber I (n+1)) :=
    (isOpen_interiorStrictChamber hI (n+1)).measurableSet
  have hLive : ∀ᵐ ω ∂P.restrict {ω | (T : WithTop ℝ≥0) < τ ω}, Y T ω ∈ interiorStrictChamber I (n+1) :=
    (ae_restrict_iff' (C.survival_measurable T)).2 (C.fixedTime_interior T)
  rw [← C.rows T, nnrealKilledCarrierMeasure, Real.toNNReal_coe,
    Measure.map_map measurable_subtype_coe (liveCarrierPath_measurable hS x Y C.path_measurable T)]
  apply Measure.map_congr
  filter_upwards [hLive] with ω hω
  simpa only [Real.toNNReal_coe,Function.comp_apply] using
    (liveCarrierPath_coe_of_mem x Y T ω (by simpa only [Real.toNNReal_coe] using hω)).symm

namespace OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {hB : IsBrownianReal B P}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion (Ioo l u) isLower wall} {A : ScalarTwoRegularExtension a b l u}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  (hWall : wall = if isLower then l else u) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (D : ScalarRegularEndpointLimits a b (Ioo l u) wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u)) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

include F G hWall hlu hNull R D L hb hρ hNoise in
/-- The literal finite mixed killed terminal row is absolutely continuous
relative to full ambient Lebesgue measure at every positive time. -/
theorem finiteMixed_surviving_terminal_absolutelyContinuous
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} {ℱ' : Filtration ℝ≥0 mΩ'}
    {n : ℕ} {x : interiorStrictChamber (Ioo l u) (n+1)}
    {Y : ℝ≥0 → Ω' → Fin (n+1) → ℝ} {τ : Ω' → WithTop ℝ≥0}
    (C : OneWallUpperKilledCarrierReference P' ℱ' wall x
      (F.actualFiniteMixedUpperInteriorKernel G hWall hlu hNull R D L hb hρ hNoise) Y τ)
    {T : ℝ≥0} (hT : 0 < T) :
    (P'.restrict {ω | (T : WithTop ℝ≥0) < τ ω}).map (Y T) ≪ volume := by
  rw [C.map_surviving_terminal R.isOpen T,
    F.map_actualFiniteMixedUpperInteriorKernel_eq_ambientStrictDeterminantMeasure G hWall hlu hNull R D L
      hb hρ hNoise hT x, ambientStrictDeterminantMeasure, ← volume_pi]
  exact (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict

end OneWallLifetimeKernelFamily

end InterlacingDiffusions.Stochastic.ScalarStartLaw
