module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualConfluentLowerRestart

/-! The initial harmonic factor cancels for arbitrary nonnegative payoff
of an actual finite mixed equal-size lower window. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions

/-- Cancelling the strictly positive, finite initial harmonic factor in
an exact killed terminal tilt leaves the original surviving payoff. -/
theorem mul_lintegral_nnrealKilledDoobMeasure {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {S : Set E} (P : Measure Ω)
    (y : S) (Y : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0)
    (h : S → ℝ≥0∞) (hh : Measurable h) (hy : 0 < h y ∧ h y < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (T : ℝ≥0)
    (hSurv : MeasurableSet {ω | (T : WithTop ℝ≥0) < τ ω})
    (hRead : Measurable (liveCarrierPath y Y (T : ℝ)))
    (f : Ω → ℝ≥0∞) (hf : Measurable f) :
    h y * (∫⁻ ω, f ω ∂nnrealKilledDoobMeasure P y Y τ h η T) =
      (η T)⁻¹ * ∫⁻ ω in {ω | (T : WithTop ℝ≥0) < τ ω}, h (liveCarrierPath y Y T ω) * f ω ∂P := by
  let terminal := h ∘ liveCarrierPath y Y (T : ℝ)
  have hTerminal : Measurable terminal := hh.comp hRead
  let c := (η T)⁻¹ / h y
  let alive := {ω | (T : WithTop ℝ≥0) < τ ω}
  have hC : Measurable (fun ω => c * terminal ω) := measurable_const.mul hTerminal
  have hCF : Measurable (fun ω => (c * terminal ω) * f ω) := hC.mul hf
  have hTF : Measurable (fun ω => terminal ω * f ω) := hTerminal.mul hf
  change h y * (∫⁻ ω, f ω ∂P.withDensity (alive.indicator (fun ω => c * terminal ω))) =
    (η T)⁻¹ * ∫⁻ ω in alive, terminal ω * f ω ∂P
  rw [withDensity_indicator hSurv, lintegral_withDensity_eq_lintegral_mul _ hC hf]
  change h y * (∫⁻ ω in alive, (c * terminal ω) * f ω ∂P) =
    (η T)⁻¹ * ∫⁻ ω in alive, terminal ω * f ω ∂P
  rw [← lintegral_const_mul _ hCF, ← lintegral_const_mul _ hTF]
  apply lintegral_congr
  intro ω
  change h y * ((((η T)⁻¹ / h y) * terminal ω) * f ω) = (η T)⁻¹ * (terminal ω * f ω)
  simp only [div_eq_mul_inv,mul_assoc]
  rw [mul_left_comm (h y) (η T)⁻¹, ← mul_assoc (h y) (h y)⁻¹,
    mul_comm (h y) (h y)⁻¹, ENNReal.inv_mul_cancel hy.1.ne' hy.2.ne, one_mul]

end InterlacingDiffusions

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw ContinuousPathHorizon

variable {a b : ℝ → ℝ} {l u : ℝ} {n : ℕ}
local notation "I" => Ioo l u
local notation "Row" => Fin (n+1) → ℝ
local notation "Pair" => Row × Row
local notation "weak" => {z : Pair | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak I I
local notation "Xi" => interiorStrictChamber I (n+1)
local notation "speed" => actualPhysicalDualSpeed I a b ((l+u)/2) 1
local notation "H" => actualFiniteMixedEqualNormalizer (n := n)
local notation "Λ" => actualFiniteMixedEqualNormalizedLink (n := n)
local notation "LowerRead" => (⟨Prod.snd,continuous_snd⟩ : C(Pair,Row))

/-- The speed-weighted lower fibre before multiplying by its harmonic
function or dividing by the upper normalization. -/
def finiteMixedEqualUnweightedLowerFibre
    (R : ScalarDiffusionRegularOn a b I) (x : Xi) : Measure Xi :=
  (physicalWeightedFibreKernel R.isOpen (isClosed_equalInterlacing (n+1)) speed x).map liveYProjection

/-- The unweighted-in-h initial lower law is literally product dual speed
restricted to the actual strict lower fibre, in physical coordinates. -/
theorem map_finiteMixedEqualUnweightedLowerFibre
    (R : ScalarDiffusionRegularOn a b I) (hlu : l < u) (x : Xi) :
    (finiteMixedEqualUnweightedLowerFibre R x).map Subtype.val =
      ((volume : Measure Row).restrict (equalInitialFibre I x.val)).withDensity (fun y => ∏ i, speed (y i)) := by
  let L₀ := physicalWeightedFibreKernel R.isOpen (isClosed_equalInterlacing (n+1)) speed
  have hSpeed : Measurable speed := measurable_actualPhysicalDualSpeed R
    (show (l+u)/2 ∈ I from ⟨by linarith,by linarith⟩) 1
  have hSpeedFin (z : ℝ) : speed z ≠ ∞ := actualPhysicalDualSpeed_ne_top z
  have hLift : Measurable (Prod.mk x.val : Row → Pair) := measurable_const.prodMk measurable_id
  have hm := congrArg (Measure.map (Prod.snd : Pair → Row))
    (map_physicalWeightedFibreKernel R.isOpen (isClosed_equalInterlacing (n+1)) hSpeed hSpeedFin x)
  change Measure.map Prod.snd (Measure.map Subtype.val (L₀ x)) = _ at hm
  rw [Measure.map_map measurable_snd measurable_subtype_coe, Measure.map_map measurable_snd hLift,
    show (Prod.snd : Pair → Row) ∘ Prod.mk x.val = id from rfl, Measure.map_id,
    restrict_physicalLiveYFibre_equal_eq x] at hm
  change ((L₀ x).map liveYProjection).map Subtype.val = _
  rw [Measure.map_map measurable_subtype_coe measurable_liveYProjection]
  exact hm

/-- The normalized lower fibre integral is the actual unnormalized speed
fibre integral weighted by the lower harmonic function. -/
theorem lintegral_actualFiniteMixedEqualNormalizedLink_lower
    (R : ScalarDiffusionRegularOn a b I) (h : Xi → ℝ≥0∞) (hh : Measurable h) (x : Xi)
    (f : Xi → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, f y ∂(Λ R h x).map liveYProjection) =
      (H R h x)⁻¹ * ∫⁻ y, h y * f y ∂finiteMixedEqualUnweightedLowerFibre R x := by
  let L₀ := physicalWeightedFibreKernel R.isOpen (isClosed_equalInterlacing (n+1)) speed
  let : IsSFiniteKernel L₀ := physicalWeightedFibreKernel_isSFinite R.isOpen
    (isClosed_equalInterlacing (n+1)) (fun z => (show speed z ≠ ∞ from actualPhysicalDualSpeed_ne_top z))
  unfold finiteMixedEqualUnweightedLowerFibre actualFiniteMixedEqualNormalizedLink
  have hfg : Measurable (fun y => h y * f y) := hh.mul hf
  rw [lintegral_map hf measurable_liveYProjection, lintegral_map hfg measurable_liveYProjection,
    normalizedLink_apply _ (hh.comp measurable_liveYProjection)]
  let d := (H R h x)⁻¹
  change (∫⁻ z, f (liveYProjection z) ∂(L₀ x).withDensity (fun z => h (liveYProjection z) / H R h x)) =
    d * ∫⁻ z, h (liveYProjection z) * f (liveYProjection z) ∂L₀ x
  have hWeight : Measurable (fun z : Live => h (liveYProjection z) / H R h x) :=
    (hh.comp measurable_liveYProjection).div_const _
  have hF : Measurable (fun z : Live => f (liveYProjection z)) := hf.comp measurable_liveYProjection
  have hHF : Measurable (fun z : Live => h (liveYProjection z) * f (liveYProjection z)) :=
    hfg.comp measurable_liveYProjection
  rw [lintegral_withDensity_eq_lintegral_mul _ hWeight hF, ← lintegral_const_mul _ hHF]
  apply lintegral_congr
  intro z
  change (h (liveYProjection z) / H R h x) * f (liveYProjection z) =
    (H R h x)⁻¹ * (h (liveYProjection z) * f (liveYProjection z))
  rw [div_eq_mul_inv]
  ac_rfl

/-- Any nonnegative measurable payoff of a joint lower window may be
integrated directly over the original surviving driver samples and the
speed-only initial fibre. The input supplies the literal killed path
representation checked in `exists_finiteMixedEqual_lowerWindowKernel`. -/
theorem lintegral_finiteMixedEqual_lowerWindow
    {Ω : Type*} [MeasurableSpace Ω]
    (R : ScalarDiffusionRegularOn a b I) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞) (x : Xi) (T : ℝ≥0)
    (P : Measure Ω) (Y : Xi → ℝ≥0 → Ω → Row) (τ : Xi → Ω → WithTop ℝ≥0)
    (η : ℝ≥0 → ℝ≥0∞) (hη : 0 < η T ∧ η T < ∞)
    (μ : Measure C(ℝ≥0,Pair)) (κ : Kernel Xi C(ℝ≥0,Row))
    (hWindow : μ.map (observeThrough LowerRead T) = κ ∘ₘ (Λ R h x).map liveYProjection)
    (A : Xi → Ω → C(ℝ≥0,Row)) (hA : ∀ y, Measurable (A y))
    (hLaw : ∀ y, κ y = (nnrealKilledDoobMeasure P y (Y y) (τ y) h η T).map (A y))
    (hSurv : ∀ y, MeasurableSet {ω | (T : WithTop ℝ≥0) < τ y ω})
    (hRead : ∀ y, Measurable (liveCarrierPath y (Y y) (T : ℝ)))
    (f : C(ℝ≥0,Row) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f (observeThrough LowerRead T p) ∂μ) =
      (H R h x)⁻¹ * (η T)⁻¹ *
        ∫⁻ y, (∫⁻ ω in {ω | (T : WithTop ℝ≥0) < τ y ω},
          h (liveCarrierPath y (Y y) T ω) * f (A y ω) ∂P) ∂finiteMixedEqualUnweightedLowerFibre R x := by
  let g (y : Xi) := ∫⁻ p, f p ∂κ y
  let U (y : Xi) := ∫⁻ ω in {ω | (T : WithTop ℝ≥0) < τ y ω},
    h (liveCarrierPath y (Y y) T ω) * f (A y ω) ∂P
  have hg : Measurable g := hf.lintegral_kernel
  have hEq (y : Xi) : h y * g y = (η T)⁻¹ * U y := by
    change h y * (∫⁻ p, f p ∂κ y) = _
    rw [hLaw y,lintegral_map hf (hA y)]
    exact mul_lintegral_nnrealKilledDoobMeasure P y (Y y) (τ y) h hh (hPos y)
      η T (hSurv y) (hRead y) (f ∘ A y) (hf.comp (hA y))
  have hUeq : U = fun y => η T * (h y * g y) := by
    funext y
    rw [hEq y,← mul_assoc, mul_comm (η T) (η T)⁻¹,
      ENNReal.inv_mul_cancel hη.1.ne' hη.2.ne,one_mul]
  have hU : Measurable U := hUeq ▸ measurable_const.mul (hh.mul hg)
  rw [← lintegral_map hf (measurable_observeThrough LowerRead T), hWindow]
  change (∫⁻ p, f p ∂((Λ R h x).map liveYProjection).bind κ) =
    (H R h x)⁻¹ * (η T)⁻¹ * ∫⁻ y, U y ∂finiteMixedEqualUnweightedLowerFibre R x
  rw [Measure.lintegral_bind κ.aemeasurable hf.aemeasurable,
    lintegral_actualFiniteMixedEqualNormalizedLink_lower R h hh x g hg,
    mul_assoc ((H R h x)⁻¹) ((η T)⁻¹),
    ← lintegral_const_mul _ hU]
  exact congrArg ((H R h x)⁻¹ * ·) (lintegral_congr hEq)

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
