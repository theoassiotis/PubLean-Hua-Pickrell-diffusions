module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedFirstLowerFibre
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedTailVandermondeFibre
public import InterlacingDiffusions.Analysis.AnchoredClusterDeterminantBound

/-! Cancellation of the lower likelihood on actual normalized finite
mixed equal-size fibres, with the exact unequal-tail moment. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw

variable {a b : ℝ → ℝ} {l u : ℝ} {n : ℕ}

local notation "I" => Ioo l u
local notation "Row" => Fin (n+1) → ℝ
local notation "Xi" => interiorStrictChamber I (n+1)
local notation "weak" => {z : Row × Row | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak I I
local notation "H" => actualFiniteMixedEqualNormalizer (n := n)
local notation "Λ" => actualFiniteMixedEqualNormalizedLink (n := n)
local notation "speed" => actualPhysicalDualSpeed I a b ((l+u)/2) 1

/-- A statewise reciprocal lower eigenfunction cancels the actual
normalized-fibre tilt, leaving the original speed-weighted box and the
literal upper normalizing integral. -/
theorem lintegral_actualFiniteMixedEqualNormalizedLink_div_lowerWeight
    (R : ScalarDiffusionRegularOn a b I) (hlu : l < u)
    (h : Xi → ℝ≥0∞) (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (x : Xi) (f : Row → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z : Live, f z.val.2 / h (liveYProjection z) ∂Λ R h x) =
      (∫⁻ y in equalInitialFibre I x.val, (∏ i, speed (y i)) * f y) / H R h x := by
  let L₀ := physicalWeightedFibreKernel R.isOpen (isClosed_equalInterlacing (n+1)) speed
  let weight (y : Row) := ∏ i, speed (y i)
  have hSpeed : Measurable speed := measurable_actualPhysicalDualSpeed R
    (show (l+u)/2 ∈ I from ⟨by linarith,by linarith⟩) 1
  have hSpeedFin (z : ℝ) : speed z ≠ ∞ := actualPhysicalDualSpeed_ne_top z
  let : IsSFiniteKernel L₀ := physicalWeightedFibreKernel_isSFinite R.isOpen
    (isClosed_equalInterlacing (n+1)) hSpeedFin
  have hW : Measurable weight := Finset.measurable_fun_prod _
    (fun i _ => hSpeed.comp (measurable_pi_apply i))
  let read (z : Live) := z.val.2
  have hRead : Measurable read := measurable_snd.comp measurable_subtype_coe
  let ν : Measure Row := volume.restrict (equalInitialFibre I x.val)
  have hMap : (L₀ x).map read = ν.withDensity weight := by
    have hm := congrArg (Measure.map (Prod.snd : Row × Row → Row))
      (map_physicalWeightedFibreKernel R.isOpen (isClosed_equalInterlacing (n+1))
        hSpeed hSpeedFin x)
    have hLift : Measurable (Prod.mk x.val : Row → Row × Row) := measurable_const.prodMk measurable_id
    change Measure.map Prod.snd (Measure.map Subtype.val (L₀ x)) = _ at hm
    rw [Measure.map_map measurable_snd measurable_subtype_coe, Measure.map_map measurable_snd hLift,
      show (Prod.snd : Row × Row → Row) ∘ Prod.mk x.val = id from rfl, Measure.map_id,
      restrict_physicalLiveYFibre_equal_eq x] at hm
    exact hm
  let g : Live → ℝ≥0∞ := h ∘ liveYProjection
  have hg : Measurable g := hh.comp measurable_liveYProjection
  have hF : Measurable (fun z : Live => f (read z)) := hf.comp hRead
  let d (z : Live) := g z / H R h x
  let q (z : Live) := f (read z) / g z
  have hd : Measurable d := hg.div_const _
  have hq : Measurable q := hF.div hg
  have hNormApply : Λ R h x = (L₀ x).withDensity d := by
    unfold actualFiniteMixedEqualNormalizedLink
    exact normalizedLink_apply L₀ hg x
  have hCancel (z : Live) : (g z / H R h x) * (f (read z) / g z) = f (read z) / H R h x := by
    calc
      _ = (g z * (g z)⁻¹) * (f (read z) / H R h x) := by simp only [div_eq_mul_inv]; ac_rfl
      _ = _ := by
        have hz : 0 < g z ∧ g z < ∞ := hPos (liveYProjection z)
        rw [ENNReal.mul_inv_cancel hz.1.ne' hz.2.ne, one_mul]
  change (∫⁻ z, q z ∂Λ R h x) = _
  rw [hNormApply, lintegral_withDensity_eq_lintegral_mul _ hd hq]
  change (∫⁻ z, (g z / H R h x) * (f (read z) / g z) ∂L₀ x) = _
  simp_rw [hCancel, div_eq_mul_inv]
  rw [lintegral_mul_const _ hF, ← lintegral_map hf hRead, hMap,
    lintegral_withDensity_eq_lintegral_mul _ hW hf]
  rfl

/-- The free-coordinate weight and the tail Vandermonde have a uniform
normalized moment bound after cancellation of the actual lower
likelihood. The speed constant is independent of every strict start. -/
theorem exists_lintegral_actualFiniteMixedEqualNormalizedLink_tailRatio_le
    (E : ScalarTwoRegularExtension a b l u) (R : ScalarDiffusionRegularOn a b I) (hlu : l < u)
    (h : Xi → ℝ≥0∞) (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞) :
    ∃ M > 0, ∀ (x : Xi) (w : ℝ → ℝ≥0∞), Measurable w →
      (∫⁻ z : Live, w (z.val.2 0) * ENNReal.ofReal (vandermonde (Fin.tail z.val.2)) /
        h (liveYProjection z) ∂Λ R h x) ≤
      ENNReal.ofReal M ^ (n+1) *
        ((∫⁻ q in Ioc l (x.val 0), w q) * ENNReal.ofReal (vandermonde x.val / (n.factorial : ℝ))) /
          H R h x := by
  obtain ⟨M,hM,hBound⟩ := exists_actualFiniteMixedDualSpeed_upper_bound E hlu
  refine ⟨M,hM,fun x w hw => ?_⟩
  let f (y : Row) := w (y 0) * ENNReal.ofReal (vandermonde (Fin.tail y))
  have hTail : Measurable (Fin.tail : Row → Fin n → ℝ) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply i.succ)
  have hf : Measurable f := (hw.comp (measurable_pi_apply 0)).mul
    (continuous_vandermonde.measurable.ennreal_ofReal.comp hTail)
  have hPoint : ∀ᵐ y ∂(volume : Measure Row).restrict (equalInitialFibre I x.val),
      (∏ i, speed (y i)) * f y ≤ ENNReal.ofReal M ^ (n+1) * f y := by
    filter_upwards [ae_restrict_mem (measurableSet_equalInitialFibre R.isOpen.measurableSet x.val)] with y hy
    refine mul_le_mul_of_nonneg_right ?_ (zero_le : 0 ≤ f y)
    calc
      _ ≤ ∏ _ : Fin (n+1), ENNReal.ofReal M := Finset.prod_le_prod (fun i _ => by
        rw [← ENNReal.ofReal_toReal (actualPhysicalDualSpeed_ne_top (y i))]
        exact ENNReal.ofReal_le_ofReal (hBound (y i) (hy.2 i)))
      _ = _ := by simp
  change (∫⁻ z : Live, f z.val.2 / h (liveYProjection z) ∂Λ R h x) ≤ _
  rw [lintegral_actualFiniteMixedEqualNormalizedLink_div_lowerWeight R hlu h hh hPos x f hf]
  simp only [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le : 0 ≤ (H R h x)⁻¹)
  calc
    _ ≤ ∫⁻ y in equalInitialFibre I x.val, ENNReal.ofReal M ^ (n+1) * f y := lintegral_mono_ae hPoint
    _ = _ := by
      rw [lintegral_const_mul _ hf]
      exact congrArg (ENNReal.ofReal M ^ (n+1) * ·)
        (lintegral_equalInitialFibre_firstWeight_tailVandermonde x.property.2 x.property.1 w hw)

/-- The normalized tail moment has a finite uniform bound for all strict
upper starts sufficiently near the common interior point. The only
first-coordinate term in the bound is its ordinary Lebesgue integral. -/
theorem exists_actualFiniteMixedEqualNormalizedLink_uniform_tailRatio
    (E : ScalarTwoRegularExtension a b l u) (R : ScalarDiffusionRegularOn a b I) (hlu : l < u)
    (h : Xi → ℝ≥0∞) (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hH : ∀ x : Xi, 0 < H R h x ∧ H R h x < ∞)
    (g : Fin (n+1) → ℝ → ℝ) {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (hDet : ∀ x : Xi, ENNReal.ofReal (evaluationDeterminant g x.val) = H R h x)
    (hg : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (g j) x₀) (hW : derivativeDeterminant g x₀ ≠ 0) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∃ ε > 0, ∀ (x : Xi), (∀ i, |x.val i-x₀| ≤ ε) →
      ∀ (w : ℝ → ℝ≥0∞), Measurable w →
        (∫⁻ y : Live, w (y.val.2 0) * ENNReal.ofReal (vandermonde (Fin.tail y.val.2)) /
          h (liveYProjection y) ∂Λ R h x) ≤ C * (∫⁻ z in I, w z) := by
  have hAll : ∀ᶠ x in coalescingStarts (n+1) x₀, ∀ i, x i ∈ I :=
    eventually_all.mpr fun i => (tendsto_coalescingStarts_apply x₀ i) (R.isOpen.mem_nhds hx₀)
  have hPosDet : ∀ᶠ x in coalescingStarts (n+1) x₀, 0 < evaluationDeterminant g x := by
    filter_upwards [hAll,eventually_coalescingStarts_strictMono (n := n+1) x₀] with x hx hMono
    let z : Xi := ⟨x,hMono,hx⟩
    exact ENNReal.ofReal_pos.mp ((hDet z).symm ▸ (hH z).1)
  obtain ⟨m,hm,hNear⟩ := eventually_mul_vandermonde_le_evaluationDeterminant hg hW hPosDet
  obtain ⟨U,hU,hGood⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hNear
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨M,hM,hMoment⟩ := exists_lintegral_actualFiniteMixedEqualNormalizedLink_tailRatio_le E R hlu h hh hPos
  let A := ENNReal.ofReal M ^ (n+1)
  let C := ENNReal.ofReal ((1 : ℝ)/(m * (n.factorial : ℝ)))
  refine ⟨A*C,by dsimp [A,C]; finiteness,r/2,by positivity,?_⟩
  intro x hx w hw
  have hXBall : x.val ∈ Metric.ball (fun _ : Fin (n+1) => x₀) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hn : ‖x.val - (fun _ : Fin (n+1) => x₀)‖ ≤ r/2 :=
      (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ r/2)).2 (fun i => by
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using hx i)
    exact hn.trans_lt (by linarith)
  have hLower : ENNReal.ofReal (m*vandermonde x.val) ≤ H R h x := by
    rw [← hDet x]
    exact ENNReal.ofReal_le_ofReal (hGood ⟨hBall hXBall,x.property.1⟩)
  have hV := vandermonde_pos x.property.1
  have hFactorial : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hVRatio : ENNReal.ofReal (vandermonde x.val / (n.factorial : ℝ)) / H R h x ≤ C := by
    calc
      _ ≤ ENNReal.ofReal (vandermonde x.val / (n.factorial : ℝ)) /
          ENNReal.ofReal (m*vandermonde x.val) := by
        simp only [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (ENNReal.inv_le_inv.mpr hLower) bot_le
      _ = C := by
        rw [← ENNReal.ofReal_div_of_pos (mul_pos hm hV)]
        unfold C
        congr 1
        field_simp [hm.ne',hV.ne',hFactorial]
  let p := ∫⁻ z in Ioc l (x.val 0), w z
  let q := ∫⁻ z in I, w z
  let V := ENNReal.ofReal (vandermonde x.val / (n.factorial : ℝ))
  have hp : p ≤ q := lintegral_mono_set fun _ hz => ⟨hz.1,hz.2.trans_lt (x.property.2 0).2⟩
  calc
    _ ≤ A * (p * V) / H R h x := hMoment x w hw
    _ = A * (V / H R h x) * p := by simp only [div_eq_mul_inv]; ac_rfl
    _ ≤ A * C * q := by gcongr

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
