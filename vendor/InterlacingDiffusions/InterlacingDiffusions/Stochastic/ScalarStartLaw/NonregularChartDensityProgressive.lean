module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularKilledChartDensity
public import InterlacingDiffusions.Stochastic.KilledProgressiveDensity
public import InterlacingDiffusions.Stochastic.RandomInitialTwoLevelPrefixData

/-! The progressive representative of the actual unequal killed Doob
density is constructed from the same real compact prefix equations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ} {I : Set ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ ℱL : Filtration ℝ≥0 mΩ}
  {XB : Fin (n+2) → ℝ≥0 → Ω → ℝ} {a b : ℝ → ℝ}
  {x : interiorStrictChamber I (n+2)} {y : Ω → Fin (n+1) → ℝ}
  {K : ℝ≥0 → Kernel (UnequalInitialLive I (n+1)) (UnequalInitialLive I (n+1))}
  (C : UnequalCouplingBasis P ℱ ℱL XB a b x y K)
  {hXB : ∀ i, IsBrownianReal (XB i) P} {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {c : ℝ}
  (A : TwoLevelInteriorPrefixData P ℱ XB hXB hXBa hindX YB hYB hYBa hindY a b I c
    (InterlacingWallIndices.unequal (n+1)) C.observation C.lowerPush C.upperPush C.lifetime)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (z₀ : UnequalInitialLive I (n+1))

include A hNull z₀ in
private theorem exists_progressive_killed_unequal_observation :
    ∃ Z', IsProgressive ℱ Z' ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.lifetime ω →
      Z' t ω = C.observation t ω := by
  let X j i := (A.upperEquation j i)
  let Y j i := (A.lowerEquation j i).toReflectedSelf
  let Z (j : ℕ) (t : ℝ≥0) (ω : Ω) := ((fun i => (X j i).auxiliaryPath t ω),
    (fun k => (Y j k).auxiliaryPath t ω))
  have hZa (j : ℕ) : StronglyAdapted ℱ (Z j) := by
    intro t
    letI : MeasurableSpace Ω := ℱ t
    exact ((Measurable.of_eval fun i => ((X j i).auxiliaryPath_adapted t).measurable).prodMk
      (Measurable.of_eval fun i => ((Y j i).auxiliaryPath_adapted t).measurable)).stronglyMeasurable
  have hZc (j : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => Z j t ω) := by
    filter_upwards [ae_all_iff.mpr fun i => (X j i).auxiliaryPath_continuous,
      ae_all_iff.mpr fun k => (Y j k).auxiliaryPath_continuous] with ω hx hy
    exact (continuous_pi hx).prodMk (continuous_pi hy)
  have hZchoose (j : ℕ) := exists_progressive_continuous_version hNull z₀.val (Z j) (hZa j) (hZc j)
  choose Zchart hA' _ hZ' using hZchoose
  have hXEq : ∀ᵐ ω ∂P, ∀ j i t, t ≤ A.clock j ω →
      (X j i).auxiliaryPath t ω = (C.observation t ω).1 i := by
    filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => (X j i).auxiliaryPath_prefix,
      A.upper_eq] with ω he hOrig j i t ht
    exact (he j i t ht).trans (hOrig j t ht i).1
  have hYEq : ∀ᵐ ω ∂P, ∀ j i t, t ≤ A.clock j ω →
      (Y j i).auxiliaryPath t ω = (C.observation t ω).2 i := by
    filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => (Y j i).auxiliaryPath_prefix,
      A.lower_eq] with ω he hOrig j i t ht
    exact (he j i t ht).trans (hOrig j t ht i)
  have hEq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.lifetime ω →
      ∀ᶠ j in atTop, Zchart j t ω = C.observation t ω := by
    filter_upwards [ae_all_iff.mpr hZ',A.clock_mono,hXEq,hYEq] with ω hz hm hx hy t ht
    obtain ⟨j,hj⟩ := (A.clock_covers ω t).mp ht
    filter_upwards [eventually_ge_atTop j] with k hk
    rw [hz k t]
    exact Prod.ext (funext fun i => hx k i t (hj.le.trans (hm hk)))
      (funext fun i => hy k i t (hj.le.trans (hm hk)))
  obtain ⟨Z',hP,hA⟩ := exists_progressive_killed_observation hNull C.lifetime C.lifetime_isStoppingTime
    z₀.val C.observation Zchart hA' hEq
  refine ⟨Z',hP,?_⟩
  filter_upwards [hA] with ω hA t ht
  exact (hA t).trans (ite_eq_left ht)

include A hNull in
/-- The progressive version of the genuine lower density is the original
conditional martingale up to indistinguishability. The terminal laws
are the actual finite-horizon pair laws for all horizons. -/
theorem exists_progressive_lowerDoobDensity
    (hI : IsOpen I) (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
    (hh : Measurable h) (hPosFin : ∀ z, 0 < h z ∧ h z < ∞)
    (heigen : ∀ d z, ∫⁻ z', h (liveYProjection z') ∂K d z =
      fellerDoobEigenvalue rate d * h (liveYProjection z)) :
    ∃ D : ℝ≥0 → Ω → ℝ, IsStronglyProgressive ℱ D ∧ Martingale D ℱ P ∧
      (∀ᵐ ω ∂P, ∀ t, D t ω = nnrealKilledRandomInitialDoobDensity
        z₀ C.observation C.lifetime (h ∘ liveYProjection) (fellerDoobEigenvalue rate) t ω) ∧
      ∀ T, P.withDensity (fun ω => ENNReal.ofReal (D T ω)) =
        nnrealKilledRandomInitialDoobMeasure P z₀ C.observation C.lifetime (h ∘ liveYProjection)
          (fellerDoobEigenvalue rate) T := by
  obtain ⟨Z',hZ',hRead⟩ := exists_progressive_killed_unequal_observation C A hNull z₀
  obtain ⟨hM, _, _⟩ := UnequalCouplingBasis.lowerDoobDensity_martingale C z₀ rate h hI hh hPosFin heigen
  have hS := interlacingLiveSet_measurableSet (isClosed_unequalInterlacing (n+1))
    hI.isLocallyClosed hI.isLocallyClosed
  have hEta : Measurable (fellerDoobEigenvalue rate) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul NNReal.continuous_coe.measurable)).ennreal_ofReal
  obtain ⟨D,hDP,hDM,hD,hMeasure⟩ := exists_progressive_killedDoobDensity P hS z₀ C.observation
    C.lifetime C.lifetime_isStoppingTime C.lifetime_pos (h ∘ liveYProjection) (hh.comp measurable_liveYProjection)
    (fellerDoobEigenvalue rate) hEta hM Z' hZ' hRead
  refine ⟨D,hDP,hDM,hD,fun T => (hMeasure T).trans ?_⟩
  symm
  exact nnrealKilledRandomInitialDoobMeasure_eq_withDensity_real P z₀ C.observation C.lifetime
    (h ∘ liveYProjection) (fun q => hPosFin (liveYProjection q))
    (fellerDoobEigenvalue rate) (fun t => (fellerDoobEigenvalue_pos_finite rate t).1) T

end InterlacingDiffusions.Stochastic.ScalarStartLaw
