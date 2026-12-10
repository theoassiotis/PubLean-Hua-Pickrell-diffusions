module

public import InterlacingDiffusions.Stochastic.CanonicalGreaterYJointMarkov
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularLeftCanonicalReflection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftTypedReflection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightPairKernel

/-! Fixed-time interior readout and all-time physical support under
reflection of the continuous greater-Y record. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 900000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic
open ScalarStartLaw ContinuousPathHorizon

variable {I : Set ℝ} {wall : ℝ} {n : ℕ}
local notation "Path" => C(ℝ≥0,ReflectedPathValues (Fin n) (Fin (n+1)))
local notation "Pair" => GreaterYInitialLive I n
local notation "Upper" => interiorStrictChamber I n
local notation "Lower" => interiorStrictChamber I (n+1)
local notation "Phys" => greaterYOneRegularRightPairState n I wall

theorem HasCanonicalGreaterYInteriorCouplingLaws.ae_raw_pair_mem
    {ν : Measure Path} {z₀ : Pair} {x : Upper}
    {Λ : Kernel Upper Pair} {Q : ℝ≥0 → Kernel Pair Pair}
    {KX : ℝ≥0 → Kernel Upper Upper} {KY : ℝ≥0 → Kernel Lower Lower}
    (h : HasCanonicalGreaterYInteriorCouplingLaws ν z₀ x Λ Q KX KY)
    (hPhysical : ∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ Phys)
    (t : ℝ≥0) : ∀ᵐ f ∂ν, (f t).1 ∈ interlacingLiveSet
      {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2} I I := by
  filter_upwards [hPhysical,h.upper_fixedTime t,h.lower_observation t] with f hp hx hy
  have hlo := (liveYProjection (observationIn z₀ (fun z : ReflectedPathValues (Fin n) (Fin (n+1)) => z.1)
    (f t))).property.2
  rw [hy] at hlo
  exact ⟨(hp t).1,(hp t).2.1,hx.2,hlo⟩

local notation "Iᵣ" => (fun z : ℝ => -z) ⁻¹' I
local notation "Physᵣ" => greaterYOneRegularRightPairState n Iᵣ (-wall)
local notation "Upperᵣ" => interiorStrictChamber Iᵣ n
local notation "pathReflection" => greaterYReverseReflectedPath n

/-- Reflection preserves the half-closed physical support and the strict
upper chamber simultaneously at every time. -/
theorem ae_greaterYReverseReflectedPath_support {ν : Measure Path}
    (h : ∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ Physᵣ ∧ (f t).1.1 ∈ Upperᵣ) :
    ∀ᵐ f ∂ν.map pathReflection, ∀ t : ℝ≥0, (f t).1 ∈ Phys ∧ (f t).1.1 ∈ Upper := by
  apply (pathReflection).toMeasurableEquiv.measurableEmbedding.ae_map_iff.mpr
  filter_upwards [h] with f hf t
  have hPhysical (p : (Fin n → ℝ) × (Fin (n+1) → ℝ)) :
      p ∈ Phys ↔ Sum.elim p.1 p.2 ∈ greaterYOneRegularRightLiveState n I wall :=
    and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun hz => Sum.rec hz.1 hz.2,fun hz => ⟨fun i => hz (.inl i),fun i => hz (.inr i)⟩⟩
  have hPhysicalᵣ (p : (Fin n → ℝ) × (Fin (n+1) → ℝ)) :
      p ∈ Physᵣ ↔ Sum.elim p.1 p.2 ∈ greaterYOneRegularRightLiveState n Iᵣ (-wall) :=
    and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun hz => Sum.rec hz.1 hz.2,fun hz => ⟨fun i => hz (.inl i),fun i => hz (.inr i)⟩⟩
  have hPack : Sum.elim (pathReflection f t).1.1 (pathReflection f t).1.2 =
      greaterYReverseMeasurableEquiv n (Sum.elim (f t).1.1 (f t).1.2) := by
    funext i
    cases i <;> rfl
  have hUpper (p : Fin n → ℝ) :
      greaterYRowReflection n p ∈ Upperᵣ ↔ p ∈ Upper :=
    and_congr (strictMono_reverseNegate_iff p) (greaterYRowReflection_interior_iff p)
  refine ⟨(hPhysical _).mpr ?_,(hUpper _).mp ?_⟩
  · change Sum.elim (pathReflection f t).1.1 (pathReflection f t).1.2 ∈
      greaterYOneRegularRightLiveState n I wall
    rw [hPack]
    exact (greaterYReverseMeasurableEquiv_mem_live_iff
      (I := I) (wall := wall) (greaterYReverseMeasurableEquiv n (Sum.elim (f t).1.1 (f t).1.2))).mp
      (by simpa only [greaterYReverseMeasurableEquiv_apply_apply] using (hPhysicalᵣ _).mp (hf t).1)
  · change greaterYRowReflection n (greaterYRowReflection n (f t).1.1) ∈ Upperᵣ
    rw [show greaterYRowReflection n (greaterYRowReflection n (f t).1.1) = (f t).1.1 from
      (greaterYRowReflection n).left_inv _]
    exact (hf t).2

end InterlacingDiffusions.Stochastic
