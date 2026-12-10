module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualConfluentLowerPayoff
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedNormalizedTailMoment
public import InterlacingDiffusions.Stochastic.PositiveTimeOscillationLimit

/-! Integration of the raw mixed-boundary window estimate against the
literal normalized fibre. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ContinuousPathHorizon PositiveTimePathLaw ScalarStartLaw

variable {n : ℕ}

local notation "Row" => Fin (n+2) → ℝ
local notation "Pair" => Row × Row
local notation "ReadLower" => (⟨Prod.snd,continuous_snd⟩ : C(Pair,Row))
local notation "ReadFirst" => (⟨fun y => y 0,continuous_apply 0⟩ : C(Row,ℝ))

/-- A strict first-coordinate exit with the remaining lower row in the
specified strict interior chart throughout the closed elapsed window. -/
def finiteMixedEqualLowerWindowExit (r s ε : ℝ) (T : ℝ≥0) : Set C(ℝ≥0,Row) :=
  anchoredElapsedExit ReadFirst ε T ∩
    {p | ∀ t ≤ T, Fin.tail (p t) ∈ interiorStrictChamber (Ioo r s) (n+1)}

theorem measurableSet_finiteMixedEqualLowerWindowExit (r s ε : ℝ) (T : ℝ≥0) :
    MeasurableSet (finiteMixedEqualLowerWindowExit (n := n) r s ε T) := by
  have ht : Continuous (Fin.tail : Row → Fin (n+1) → ℝ) :=
    continuous_pi fun j => continuous_apply j.succ
  have hc : IsCompact (Iic T) := by
    rw [show Iic T = Icc 0 T from by ext t; simp only [mem_Iic,mem_Icc,zero_le,true_and]]
    exact isCompact_Icc
  have ho : IsOpen ((Fin.tail : Row → Fin (n+1) → ℝ) ⁻¹'
      interiorStrictChamber (Ioo r s) (n+1)) :=
    (isOpen_interiorStrictChamber isOpen_Ioo _).preimage ht
  exact (measurableSet_anchoredElapsedExit _ _ _).inter
    (ContinuousMap.isOpen_setOfPred_mapsTo hc ho).measurableSet

variable {a b : ℝ → ℝ} {l u : ℝ}

local notation "I" => Ioo l u
local notation "Xi" => interiorStrictChamber I (n+2)
local notation "Live" => interlacingLiveSet {z : Pair | equalInterlaces z.1 z.2} I I
local notation "H" => actualFiniteMixedEqualNormalizer (n := n+1)
local notation "Λ" => actualFiniteMixedEqualNormalizedLink (n := n+1)
local notation "Δ" => fun y : Row => ENNReal.ofReal (vandermonde (Fin.tail y))

/-- Cancellation can be used in either direction, including when a
nonnegative payoff fails to have a finite integral. -/
theorem inv_normalizer_mul_lintegral_unweightedLowerFibre
    (R : ScalarDiffusionRegularOn a b I) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞) (x : Xi)
    (f : Xi → ℝ≥0∞) (hf : Measurable f) :
    (H R h x)⁻¹ * (∫⁻ y, f y ∂finiteMixedEqualUnweightedLowerFibre R x) =
      ∫⁻ z : Live, f (liveYProjection z) / h (liveYProjection z) ∂Λ R h x := by
  let k (y : Xi) := f y / h y
  have hk : Measurable k := hf.div hh
  calc
    _ = ∫⁻ y, k y ∂(Λ R h x).map liveYProjection := by
      rw [lintegral_actualFiniteMixedEqualNormalizedLink_lower R h hh x k hk]
      congr 1
      apply lintegral_congr
      intro y
      change f y = h y * (f y / h y)
      rw [div_eq_mul_inv,mul_left_comm,
        ENNReal.mul_inv_cancel (hPos y).1.ne' (hPos y).2.ne,mul_one]
    _ = _ := lintegral_map hk measurable_liveYProjection

/-- A product bound for the literal surviving terminal payoff becomes a
bound on the actual normalized joint restart. The argument uses the
same genuine lower clock as the window kernel and cancels the initial
lower weight exactly. -/
theorem finiteMixedEqualWindow_measure_le_of_rawFactors
    {Ω : Type*} [MeasurableSpace Ω]
    (R : ScalarDiffusionRegularOn a b I) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞) (x : Xi) (T : ℝ≥0)
    (P : Measure Ω) (Y : Xi → ℝ≥0 → Ω → Row) (τ : Xi → Ω → WithTop ℝ≥0)
    (η : ℝ≥0 → ℝ≥0∞) (hη : 0 < η T ∧ η T < ∞)
    (μ : Measure C(ℝ≥0,Pair)) (κ : Kernel Xi C(ℝ≥0,Row))
    (hWindow : μ.map (observeThrough ReadLower T) = κ ∘ₘ (Λ R h x).map liveYProjection)
    (A : Xi → Ω → C(ℝ≥0,Row)) (hA : ∀ y, Measurable (A y))
    (hLaw : ∀ y, κ y = (nnrealKilledDoobMeasure P y (Y y) (τ y) h η T).map (A y))
    (hSurv : ∀ y, MeasurableSet {ω | (T : WithTop ℝ≥0) < τ y ω})
    (hRead : ∀ y, Measurable (liveCarrierPath y (Y y) (T : ℝ)))
    (S : Set C(ℝ≥0,Row)) (hS : MeasurableSet S)
    (W : ℝ → ℝ≥0∞) (hW : Measurable W) (B C : ℝ≥0∞)
    (hRaw : ∀ y, (∫⁻ ω in {ω | (T : WithTop ℝ≥0) < τ y ω},
      h (liveCarrierPath y (Y y) T ω) * S.indicator (fun _ => (1 : ℝ≥0∞)) (A y ω) ∂P) ≤
      B * (W (y.val 0) * Δ y.val))
    (hNorm : (∫⁻ z : Live, (W (z.val.2 0) * Δ z.val.2) /
        h (liveYProjection z) ∂Λ R h x) ≤ C * ∫⁻ z in I, W z) :
    μ ((observeThrough ReadLower T) ⁻¹' S) ≤ (η T)⁻¹ * B * C * ∫⁻ z in I, W z := by
  let f (p : C(ℝ≥0,Row)) := S.indicator (fun _ => (1 : ℝ≥0∞)) p
  have hf : Measurable f := measurable_const.indicator hS
  have hTail : Measurable (Fin.tail : Row → Fin (n+1) → ℝ) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply j.succ
  have hF : Measurable (fun y : Xi => W (y.val 0) * Δ y.val) :=
    (hW.comp ((measurable_pi_apply 0).comp measurable_subtype_coe)).mul
      (continuous_vandermonde.measurable.ennreal_ofReal.comp
        (hTail.comp measurable_subtype_coe))
  have hMeasure : μ ((observeThrough ReadLower T) ⁻¹' S) =
      ∫⁻ p, f (observeThrough ReadLower T p) ∂μ := by
    rw [← lintegral_map hf (measurable_observeThrough ReadLower T)]
    change _ = ∫⁻ p, S.indicator (1 : C(ℝ≥0,Row) → ℝ≥0∞) p
      ∂μ.map (observeThrough ReadLower T)
    rw [lintegral_indicator_one hS, Measure.map_apply (measurable_observeThrough ReadLower T) hS]
  rw [hMeasure,lintegral_finiteMixedEqual_lowerWindow R h hh hPos x T P Y τ η hη μ κ
    hWindow A hA hLaw hSurv hRead f hf]
  calc
    _ ≤ (H R h x)⁻¹ * (η T)⁻¹ * (∫⁻ y, B * (W (y.val 0) * Δ y.val)
        ∂finiteMixedEqualUnweightedLowerFibre R x) :=
      mul_le_mul_of_nonneg_left (lintegral_mono hRaw) bot_le
    _ = (η T)⁻¹ * B * ((H R h x)⁻¹ * (∫⁻ y, W (y.val 0) * Δ y.val
        ∂finiteMixedEqualUnweightedLowerFibre R x)) := by
      rw [lintegral_const_mul _ hF]
      ac_rfl
    _ = (η T)⁻¹ * B * (∫⁻ z : Live, (W (z.val.2 0) * Δ z.val.2) /
        h (liveYProjection z) ∂Λ R h x) := by
      rw [inv_normalizer_mul_lintegral_unweightedLowerFibre R h hh hPos x _ hF]
      rfl
    _ ≤ _ := by
      rw [mul_assoc ((η T)⁻¹*B) C]
      exact mul_le_mul_of_nonneg_left hNorm bot_le

/-- On the entire open finite interval, the physical dual speed controls
ordinary Lebesgue measure by one finite constant. -/
theorem exists_finiteMixedEqual_lintegral_le_const_dualSpeed
    (A : ScalarTwoRegularExtension a b l u) (R : ScalarDiffusionRegularOn a b I)
    (hlu : l < u) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ W : ℝ → ℝ≥0∞, Measurable W →
      (∫⁻ z in I, W z) ≤ C * ∫⁻ z, W z ∂(volume.withDensity
        (actualPhysicalDualSpeed I a b ((l+u)/2) 1)) := by
  let m := actualPhysicalDualSpeed I a b ((l+u)/2) 1
  have hm : Measurable m := measurable_actualPhysicalDualSpeed R (by
    exact ⟨by linarith,by linarith⟩) 1
  obtain ⟨d,hd,hBound⟩ := exists_actualFiniteMixedDualSpeed_lower_bound A hlu
  let k := ENNReal.ofReal d
  have hk₀ : k ≠ 0 := (ENNReal.ofReal_pos.mpr hd).ne'
  have hkT : k ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨k⁻¹,lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hk₀),?_⟩
  intro W hW
  change _ ≤ k⁻¹ * ∫⁻ z, W z ∂(volume.withDensity m)
  rw [← lintegral_indicator measurableSet_Ioo,
    lintegral_withDensity_eq_lintegral_mul _ hm hW,
    ← lintegral_const_mul _ (hm.mul hW)]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ I
  · rw [indicator_of_mem hz]
    have hVal : k ≤ m z := by
      rw [← ENNReal.ofReal_toReal (show m z ≠ ∞ from actualPhysicalDualSpeed_ne_top z)]
      exact ENNReal.ofReal_le_ofReal (hBound _ hz)
    calc
      _ = k⁻¹ * (k * W z) := by rw [← mul_assoc,ENNReal.inv_mul_cancel hk₀ hkT,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hVal bot_le) bot_le
  · rw [indicator_of_notMem hz]
    exact bot_le

open ScalarStartLaw in
/-- The inverse of the all-time Doob eigenvalue has a uniform unit-window
bound for either sign of its exponent. -/
theorem finiteMixed_inv_eigenvalue_le_of_le_one (rate : ℝ) {T : ℝ≥0} (hT : T ≤ 1) :
    (fellerDoobEigenvalue rate T)⁻¹ ≤ ENNReal.ofReal (Real.exp |rate|) := by
  rw [fellerDoobEigenvalue_inv]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hT' : (T:ℝ) ≤ 1 := by exact_mod_cast hT
  calc
    -rate * (T:ℝ) ≤ |rate| * (T:ℝ) := mul_le_mul_of_nonneg_right (neg_le_abs rate) T.coe_nonneg
    _ ≤ |rate| * 1 := mul_le_mul_of_nonneg_left hT' (abs_nonneg _)
    _ = _ := mul_one _

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
