module

public import InterlacingDiffusions.Stochastic.KilledRandomInitialDensityMartingale
public import InterlacingDiffusions.Stochastic.RandomInitialUnequalBasis
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerYDoob

/-! On an actual live unequal pair the density is the discounted ratio of
the lower function along the original observation. It is continuous at
any live time in an open chart where that function has a continuous representative. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ} {I : Set ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ ℱL : Filtration ℝ≥0 mΩ}
  {XB : Fin (n+2) → ℝ≥0 → Ω → ℝ} {a b : ℝ → ℝ}
  {x : interiorStrictChamber I (n+2)} {y : Ω → Fin (n+1) → ℝ}
  {K : ℝ≥0 → Kernel (UnequalInitialLive I (n+1)) (UnequalInitialLive I (n+1))}
  (C : UnequalCouplingBasis P ℱ ℱL XB a b x y K)
  (z₀ : UnequalInitialLive I (n+1)) (rate : ℝ)
  (h : interiorStrictChamber I (n+1) → ℝ≥0∞)

set_option quotPrecheck false
local notation "W" => nnrealKilledRandomInitialDoobDensity z₀ C.observation C.lifetime
  (h ∘ liveYProjection) (fellerDoobEigenvalue rate)

/-- The actual pair uses the lower eigenfunction, with its own observed
initial value in the denominator. -/
theorem UnequalCouplingBasis.lowerDoobDensity_eq_of_live
    {ω : Ω} {t : ℝ≥0} (hτ : (t : WithTop ℝ≥0) < C.lifetime ω)
    (h0 : C.observation 0 ω ∈ interlacingLiveSet (unequalInitialWeak (n+1)) I I)
    (ht : C.observation t ω ∈ interlacingLiveSet (unequalInitialWeak (n+1)) I I) :
    W t ω = Real.exp (-rate*(t:ℝ)) *
      (h ⟨(C.observation t ω).2,ht.2.1,ht.2.2.2⟩).toReal /
      (h ⟨(C.observation 0 ω).2,h0.2.1,h0.2.2.2⟩).toReal := by
  have hRead (s : ℝ≥0) (hs : C.observation s ω ∈ interlacingLiveSet (unequalInitialWeak (n+1)) I I) :
      liveYProjection (liveCarrierPath z₀ C.observation s ω) = ⟨(C.observation s ω).2,hs.2.1,hs.2.2.2⟩ := by
    apply Subtype.ext
    have he := liveCarrierPath_coe_of_mem z₀ C.observation (s:ℝ) ω (by simpa only [Real.toNNReal_coe] using hs)
    exact (congrArg Prod.snd he).trans (by rw [Real.toNNReal_coe])
  rw [nnrealKilledRandomInitialDoobDensity,indicator_of_mem (show ω ∈ _ from hτ),
    ENNReal.toReal_mul,ENNReal.toReal_div,fellerDoobEigenvalue_inv,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,Function.comp_apply,Function.comp_apply,hRead t ht]
  rw [show (0 : ℝ) = ((0 : ℝ≥0) : ℝ) from NNReal.coe_zero.symm,hRead 0 h0]
  exact div_mul_eq_mul_div _ _ _

/-- The real lower weight on the actual pair is a true martingale on its
original filtration. The terminal tilt is a probability at every horizon. -/
theorem UnequalCouplingBasis.lowerDoobDensity_martingale
    (hI : IsOpen I) (hh : Measurable h) (hPosFin : ∀ z, 0 < h z ∧ h z < ∞)
    (heigen : ∀ d z, ∫⁻ z', h (liveYProjection z') ∂K d z =
      fellerDoobEigenvalue rate d * h (liveYProjection z)) :
    Martingale W ℱ P ∧ W 0 =ᵐ[P] 1 ∧
      ∀ t, IsProbabilityMeasure (P.withDensity (fun ω => ENNReal.ofReal (W t ω))) := by
  have hAdapt (t : ℝ≥0) : Measurable[ℱ t] (liveCarrierPath z₀ C.observation t) := by
    let Z (s : ℝ≥0) := C.observation t
    have hZ : ∀ s, Measurable[ℱ t] (Z s) := fun _ => (C.adapted t).measurable
    have he := @liveCarrierPath_measurable Ω _ (ℱ t) _ _
      (interlacingLiveSet_measurableSet (isClosed_unequalInterlacing (n+1)) hI.isLocallyClosed hI.isLocallyClosed)
      z₀ Z hZ (t : ℝ)
    have hEq : liveCarrierPath z₀ Z t = liveCarrierPath z₀ C.observation t := by
      classical
      funext ω
      have hx : (t : ℝ).toNNReal = t := Real.toNNReal_coe
      unfold liveCarrierPath
      exact congrArg (fun r : ℝ≥0 => if hz : C.observation r ω ∈ _ then ⟨C.observation r ω,hz⟩ else z₀) hx.symm
    exact hEq ▸ he
  exact nnrealKilledRandomInitialDoobDensity_martingale P z₀ C.observation C.lifetime ℱ
    C.lifetime_isStoppingTime hAdapt K (h ∘ liveYProjection) (hh.comp measurable_liveYProjection)
    (fun z => hPosFin (liveYProjection z)) (fellerDoobEigenvalue rate) (fellerDoobEigenvalue_zero rate)
    (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_add rate) heigen (C.killed z₀) C.lifetime_pos

/-- If the lower function has a continuous real representative in an
open physical chart, the actual weight is continuous at any time spent
in that chart strictly before killing. This is enough for stopped Bayes. -/
theorem UnequalCouplingBasis.lowerDoobDensity_continuousAt_of_chart
    (U : Set (Fin (n+1) → ℝ)) (hU : IsOpen U)
    (H : (Fin (n+1) → ℝ) → ℝ) (hH : ContinuousOn H U)
    (hRep : ∀ v : interiorStrictChamber I (n+1), v.val ∈ U → (h v).toReal = H v.val) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.lifetime ω →
      (C.observation t ω).2 ∈ U → ContinuousAt (fun s => W s ω) t := by
  filter_upwards [C.live,C.continuous_live] with ω hLive hCont t ht hChart
  have h0 := hLive 0 ((WithTop.coe_le_coe.mpr (show 0 ≤ t from bot_le)).trans_lt ht)
  let denom := (h ⟨(C.observation 0 ω).2,h0.2.1,h0.2.2.2⟩).toReal
  have hc : ContinuousAt (fun s => (C.observation s ω).2) t := (hCont t ht).snd
  have hU' : ∀ᶠ s in 𝓝 t, (C.observation s ω).2 ∈ U :=
    hc.preimage_mem_nhds (hU.mem_nhds hChart)
  have hLive' : ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : WithTop ℝ≥0) < C.lifetime ω :=
    (isOpen_lt WithTop.continuous_coe continuous_const).mem_nhds ht
  have he : (fun s : ℝ≥0 => Real.exp (-rate*(s:ℝ)) * H (C.observation s ω).2 / denom) =ᶠ[𝓝 t]
      fun s => W s ω := by
    filter_upwards [hU',hLive'] with s hs hsτ
    rw [UnequalCouplingBasis.lowerDoobDensity_eq_of_live C z₀ rate h hsτ h0 (hLive s hsτ),hRep _ hs]
  have hRepr : ContinuousAt (fun s => H (C.observation s ω).2) t :=
    (hH.continuousAt (hU.mem_nhds hChart)).comp (f := fun s => (C.observation s ω).2) hc
  have hEx : Continuous (fun s : ℝ≥0 => Real.exp (-rate*(s:ℝ))) :=
    Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
  exact ((hEx.continuousAt.mul hRepr).div_const denom).congr_of_eventuallyEq he.symm

end InterlacingDiffusions.Stochastic.ScalarStartLaw
