module

public import InterlacingDiffusions.Stochastic.KilledRandomInitialDensityMartingale
public import InterlacingDiffusions.Stochastic.RandomInitialJointMarkov
public import InterlacingDiffusions.Stochastic.KilledProgressiveDensity
public import InterlacingDiffusions.Stochastic.KilledProgressiveObservationOfContinuity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalDoobFiniteHorizons
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerYDoob

/-! The lower Doob density on the original strict-fibre two-wall basis.
The progressive version has the exact original finite-horizon terminal laws
and agrees with the physical lower-row likelihood before killing. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage

open ScalarStartLaw ScalarTwoRegularSiegmundFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ} {l u : ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ ℱL : Filtration ℝ≥0 mΩ}
  {XB : Fin (n+2) → ℝ≥0 → Ω → ℝ} {a b : ℝ → ℝ}
  {x : interiorStrictChamber (Ioo l u) (n+2)} {y : Ω → Fin (n+1) → ℝ}
  {K : ℝ≥0 → Kernel (twoRegularUnequalBlockLiveSet l u (n+1))
    (twoRegularUnequalBlockLiveSet l u (n+1))}
  (C : TwoRegularUnequalCouplingBasis P ℱ ℱL XB a b l u x y K)
  (z₀ : twoRegularUnequalBlockLiveSet l u (n+1)) (rate : ℝ)
  (h : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
local notation "W" => nnrealKilledRandomInitialDoobDensity z₀ C.observation C.lifetime
  (fun z : twoRegularUnequalBlockLiveSet l u (n+1) => h (liveYProjection z)) (fellerDoobEigenvalue rate)

/-- The actual pair uses the lower eigenfunction, with its own observed
initial value in the denominator. -/
theorem TwoRegularUnequalCouplingBasis.lowerDoobDensity_eq_of_live
    {ω : Ω} {t : ℝ≥0} (hτ : (t : WithTop ℝ≥0) < C.lifetime ω)
    (h0 : C.observation 0 ω ∈ twoRegularUnequalBlockLiveSet l u (n+1))
    (ht : C.observation t ω ∈ twoRegularUnequalBlockLiveSet l u (n+1)) :
    W t ω = Real.exp (-rate*(t:ℝ)) *
      (h ⟨(C.observation t ω).2,ht.2.1,ht.2.2.2⟩).toReal /
      (h ⟨(C.observation 0 ω).2,h0.2.1,h0.2.2.2⟩).toReal := by
  have hRead (s : ℝ≥0) (hs : C.observation s ω ∈ twoRegularUnequalBlockLiveSet l u (n+1)) :
      liveYProjection (liveCarrierPath z₀ C.observation s ω) = ⟨(C.observation s ω).2,hs.2.1,hs.2.2.2⟩ := by
    apply Subtype.ext
    have he := liveCarrierPath_coe_of_mem z₀ C.observation (s:ℝ) ω (by simpa only [Real.toNNReal_coe] using hs)
    exact (congrArg Prod.snd he).trans (by rw [Real.toNNReal_coe])
  rw [nnrealKilledRandomInitialDoobDensity,indicator_of_mem (show ω ∈ _ from hτ),
    ENNReal.toReal_mul,ENNReal.toReal_div,fellerDoobEigenvalue_inv,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,hRead t ht]
  rw [show (0 : ℝ) = ((0 : ℝ≥0) : ℝ) from NNReal.coe_zero.symm,hRead 0 h0]
  exact div_mul_eq_mul_div _ _ _

/-- The real lower weight on the actual pair is a true martingale on its
original filtration. The terminal tilt is a probability at every horizon. -/
theorem TwoRegularUnequalCouplingBasis.lowerDoobDensity_martingale
    (hh : Measurable h) (hPosFin : ∀ z, 0 < h z ∧ h z < ∞)
    (heigen : ∀ d z, ∫⁻ z', h (liveYProjection z') ∂K d z =
      fellerDoobEigenvalue rate d * h (liveYProjection z)) :
    Martingale W ℱ P ∧ W 0 =ᵐ[P] 1 ∧
      ∀ t, IsProbabilityMeasure (P.withDensity (fun ω => ENNReal.ofReal (W t ω))) := by
  have hS := measurableSet_twoRegularBlockLiveCarrier (l := l) (u := u)
    (unequalInitialWeak (n+1)) (isClosed_unequalInterlacing (n+1))
  have hAdapt (t : ℝ≥0) : Measurable[ℱ t] (liveCarrierPath z₀ C.observation t) :=
    @liveCarrierPath_measurable_at Ω _ (ℱ t) _ _ hS z₀ C.observation t (C.adapted t).measurable
  exact nnrealKilledRandomInitialDoobDensity_martingale P z₀ C.observation C.lifetime ℱ
    C.lifetime_isStoppingTime hAdapt K (fun z : twoRegularUnequalBlockLiveSet l u (n+1) => h (liveYProjection z)) (hh.comp measurable_liveYProjection)
    (fun z => hPosFin (liveYProjection z)) (fellerDoobEigenvalue rate) (fellerDoobEigenvalue_zero rate)
    (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_add rate) heigen (C.killed z₀) C.lifetime_pos

/-- If the lower function has a continuous real representative in an
open physical chart, the actual weight is continuous at any time spent
in that chart strictly before killing. This is enough for stopped Bayes. -/
theorem TwoRegularUnequalCouplingBasis.lowerDoobDensity_continuousAt_of_chart
    (U : Set (Fin (n+1) → ℝ)) (hU : IsOpen U)
    (H : (Fin (n+1) → ℝ) → ℝ) (hH : ContinuousOn H U)
    (hRep : ∀ v : interiorStrictChamber (Ioo l u) (n+1), v.val ∈ U → (h v).toReal = H v.val) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.lifetime ω →
      (C.observation t ω).2 ∈ U → ContinuousAt (fun s => W s ω) t := by
  filter_upwards [C.live,C.continuous_live] with ω hLive hCont t ht hChart
  have h0 := hLive 0 ((WithTop.coe_le_coe.mpr (show 0 ≤ t from bot_le)).trans_lt ht)
  let denom := (h ⟨(C.observation 0 ω).2,h0.2.1,h0.2.2.2⟩).toReal
  have hc : ContinuousAt (fun s => (C.observation s ω).2) t := continuous_snd.continuousAt.comp (hCont t ht)
  have hU' : ∀ᶠ s in 𝓝 t, (C.observation s ω).2 ∈ U :=
    hc.preimage_mem_nhds (hU.mem_nhds hChart)
  have hLive' : ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : WithTop ℝ≥0) < C.lifetime ω :=
    (isOpen_lt WithTop.continuous_coe continuous_const).mem_nhds ht
  have he : (fun s : ℝ≥0 => Real.exp (-rate*(s:ℝ)) * H (C.observation s ω).2 / denom) =ᶠ[𝓝 t]
      fun s => W s ω := by
    filter_upwards [hU',hLive'] with s hs hsτ
    rw [TwoRegularUnequalCouplingBasis.lowerDoobDensity_eq_of_live C z₀ rate h hsτ h0 (hLive s hsτ),hRep _ hs]
  have hRepr : ContinuousAt (fun s => H (C.observation s ω).2) t :=
    (hH.continuousAt (hU.mem_nhds hChart)).comp (f := fun s => (C.observation s ω).2) hc
  have hEx : Continuous (fun s : ℝ≥0 => Real.exp (-rate*(s:ℝ))) :=
    Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
  exact ((hEx.continuousAt.mul hRepr).div_const denom).congr_of_eventuallyEq he.symm

/-- The two-wall lower weight is progressively measurable on the original
filtration, with the same martingale and the same terminal laws at every horizon. -/
theorem exists_progressive_twoRegularLowerDoobDensity
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hh : Measurable h) (hPosFin : ∀ z, 0 < h z ∧ h z < ∞)
    (heigen : ∀ d z, ∫⁻ z', h (liveYProjection z') ∂K d z =
      fellerDoobEigenvalue rate d * h (liveYProjection z)) :
    ∃ D : ℝ≥0 → Ω → ℝ, IsStronglyProgressive ℱ D ∧ Martingale D ℱ P ∧
      D 0 =ᵐ[P] 1 ∧ (∀ᵐ ω ∂P, ∀ t, D t ω = W t ω) ∧
      ∀ T, P.withDensity (fun ω => ENNReal.ofReal (D T ω)) =
        nnrealKilledRandomInitialDoobMeasure P z₀ C.observation C.lifetime
          (fun z : twoRegularUnequalBlockLiveSet l u (n+1) => h (liveYProjection z)) (fellerDoobEigenvalue rate) T := by
  obtain ⟨Z', hZ', hRead⟩ := exists_progressive_killed_observation_of_continuous_live
    hNull C.lifetime C.lifetime_isStoppingTime z₀.val C.observation C.adapted C.continuous_live
  have hReadLive : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.lifetime ω →
      Z' t ω = C.observation t ω := by
    filter_upwards [hRead] with ω hω t ht
    exact (hω t).trans (ite_eq_left ht)
  obtain ⟨hM, hM₀, _⟩ := C.lowerDoobDensity_martingale z₀ rate h hh hPosFin heigen
  have hS := measurableSet_twoRegularBlockLiveCarrier (l := l) (u := u)
    (unequalInitialWeak (n+1)) (isClosed_unequalInterlacing (n+1))
  have hEta : Measurable (fellerDoobEigenvalue rate) :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul NNReal.continuous_coe.measurable)).ennreal_ofReal
  obtain ⟨D, hDP, hDM, hD, hMeasure⟩ := exists_progressive_killedDoobDensity P hS z₀ C.observation
    C.lifetime C.lifetime_isStoppingTime C.lifetime_pos (fun z : twoRegularUnequalBlockLiveSet l u (n+1) => h (liveYProjection z))
    (hh.comp measurable_liveYProjection) (fellerDoobEigenvalue rate) hEta hM Z' hZ' hReadLive
  have hD₀ : D 0 =ᵐ[P] W 0 := hD.mono fun _ hω => hω 0
  refine ⟨D, hDP, hDM, hD₀.trans hM₀, hD, fun T => (hMeasure T).trans ?_⟩
  symm
  exact nnrealKilledRandomInitialDoobMeasure_eq_withDensity_real P z₀ C.observation C.lifetime
    (fun z : twoRegularUnequalBlockLiveSet l u (n+1) => h (liveYProjection z)) (fun q => hPosFin (liveYProjection q))
    (fellerDoobEigenvalue rate) (fun t => (fellerDoobEigenvalue_pos_finite rate t).1) T

end InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
