module

public import HuaPickrell.MultilevelRawContactWindow
public import HuaPickrell.MultilevelContactLaw
import Mathlib.MeasureTheory.Integral.Prod

/-! The literal one-sided contact occupation as a measurable readout of
the actual canonical two-row path. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology
open InterlacingDiffusions.Stochastic
open HuaPickrell.ContactLocalTime

namespace HuaPickrell.Multilevel

variable {ι κ : Type*}

local notation "Bundle" => C(Time, ReflectedPathValues ι κ)

/-- The canonical right window of the oriented physical contact gap.
For an upper wall it reads the left window of the original signed gap. -/
def canonicalRightOccupation (a₀ : ℝ → ℝ) (q : Bundle → Time)
    (i : ι) (k : κ) (lower : Bool) (ε : ℝ) : Bundle → ℝ :=
  rightOccupation
    (fun t p => if lower then (p t).1.1 i - (p t).1.2 k else (p t).1.2 k - (p t).1.1 i)
    (fun t p => 2 * a₀ ((p t).1.1 i) + 2 * a₀ ((p t).1.2 k)) q ε

/-- The occupation indicator, random time domain and bracket are jointly
measurable on the canonical path space and time. -/
theorem measurable_canonicalRightOccupation [Fintype ι] [Fintype κ] (a₀ : ℝ → ℝ) (ha : Continuous a₀)
    (q : Bundle → Time) (hq : Measurable q) (i : ι) (k : κ) (lower : Bool) (ε : ℝ) :
    Measurable (canonicalRightOccupation a₀ q i k lower ε) := by
  let X (z : Bundle × ℝ) : ℝ := (z.1 z.2.toNNReal).1.1 i
  let Y (z : Bundle × ℝ) : ℝ := (z.1 z.2.toNNReal).1.2 k
  let gap (z : Bundle × ℝ) : ℝ := if lower then X z - Y z else Y z - X z
  let bracket (z : Bundle × ℝ) : ℝ := 2 * a₀ (X z) + 2 * a₀ (Y z)
  have hX : Continuous X := by dsimp [X]; fun_prop
  have hY : Continuous Y := by dsimp [Y]; fun_prop
  have hGap : Continuous gap := by
    cases lower
    · exact hY.sub hX
    · exact hX.sub hY
  have hBracket : Continuous bracket :=
    (continuous_const.mul (ha.comp hX)).add (continuous_const.mul (ha.comp hY))
  let V : Set (Bundle × ℝ) := {z | 0 ≤ gap z ∧ gap z < ε}
  let U : Set (Bundle × ℝ) := {z | 0 < z.2 ∧ z.2 ≤ (q z.1 : ℝ)}
  have hV : MeasurableSet V :=
    (measurableSet_le measurable_const hGap.measurable).inter
      (measurableSet_lt hGap.measurable measurable_const)
  have hU : MeasurableSet U :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_coe_nnreal_real.comp (hq.comp measurable_fst)))
  let H := V.indicator bracket
  have hH : Measurable H := hBracket.measurable.indicator hV
  have hm := (hH.stronglyMeasurable.indicator hU).integral_prod_right' (ν := volume)
  have he :
      (fun p : Bundle => (∫ r : ℝ, U.indicator H (p,r)) / ε) =
        canonicalRightOccupation a₀ q i k lower ε := by
    funext p
    change (∫ r : ℝ, (Ioc (0 : ℝ) (q p : ℝ)).indicator (fun r => H (p,r)) r) / ε = _
    rw [integral_indicator measurableSet_Ioc]
    unfold canonicalRightOccupation rightOccupation windowMass
    apply congrArg (fun u : ℝ => u / ε)
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r _
    simp only [H, Set.indicator_apply, V, mem_ofPred_eq, bracket, gap, X, Y]
  rw [← he]
  exact hm.measurable.div_const ε

/-- Only the two positions through the evaluation time enter the
one-sided occupation. Passage to a continuous finite path segment and
extension past its endpoint preserves the readout. -/
theorem canonicalRightOccupation_congr_through
    (a₀ : ℝ → ℝ) (T : Time) (p p' : Bundle)
    (i : ι) (k : κ) (lower : Bool) (ε : ℝ)
    (h : ∀ t ≤ T, (p t).1 = (p' t).1) :
    canonicalRightOccupation a₀ (fun _ => T) i k lower ε p =
      canonicalRightOccupation a₀ (fun _ => T) i k lower ε p' := by
  unfold canonicalRightOccupation rightOccupation windowMass
  apply congrArg (fun u : ℝ => u / ε)
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  let g (u : (ι → ℝ) × (κ → ℝ)) : ℝ :=
    if lower then u.1 i - u.2 k else u.2 k - u.1 i
  exact congrArg (fun u => if 0 ≤ g u ∧ g u < ε then
      2 * a₀ (u.1 i) + 2 * a₀ (u.2 k) else 0)
    (h r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2))

/-- On an actual raw prefix the canonical and original occupation readouts
agree with the same physical bracket and the same side of the face. -/
theorem canonicalRightOccupation_eq_raw_of_positions {Ω : Type*} {n : ℕ}
    (Z : Time → Ω → (ι → ℝ) × (Fin (n+1) → ℝ))
    (q : Ω → Time) (p : C(Time, ReflectedPathValues ι (Fin (n+1)))) (ω : Ω)
    (i : ι) (k : Fin (n+1)) (lower : Bool) (ε : ℝ)
    (h : ∀ t ≤ q ω, (p t).1 = Z t ω) :
    canonicalRightOccupation a (fun _ => q ω) i k lower ε p =
      rawRightOccupation Z q i k lower ε ω := by
  unfold canonicalRightOccupation rawRightOccupation rightOccupation windowMass
  apply congrArg (fun u : ℝ => u / ε)
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  let g (u : (ι → ℝ) × (Fin (n+1) → ℝ)) : ℝ :=
    if lower then u.1 i - u.2 k else u.2 k - u.1 i
  exact congrArg (fun u => if 0 ≤ g u ∧ g u < ε then
      2 * a (u.1 i) + 2 * a (u.2 k) else 0)
    (h r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2))

/-- On canonical Hua–Pickrell paths the convergence at reciprocal integer
widths therefore gives the actual one-sided limit as the width tends to
zero, for any finite path law. -/
theorem canonicalRightOccupation_tendsto_of_width [Fintype ι] [Fintype κ]
    (μ : Measure Bundle) [IsFiniteMeasure μ] (q : Bundle → Time) (hq : Measurable q)
    (i : ι) (k : κ) (lower : Bool) (L : Bundle → ℝ)
    (hL : TendstoInMeasure μ (fun n => canonicalRightOccupation a q i k lower (width n)) atTop L) :
    TendstoInMeasure μ (canonicalRightOccupation a q i k lower) (𝓝[>] (0 : ℝ)) L := by
  let gap (t : Time) (p : Bundle) : ℝ :=
    if lower then (p t).1.1 i - (p t).1.2 k else (p t).1.2 k - (p t).1.1 i
  let bracket (t : Time) (p : Bundle) : ℝ := 2 * a ((p t).1.1 i) + 2 * a ((p t).1.2 k)
  have ha : Continuous a := by unfold a; fun_prop
  have hg (p : Bundle) : Continuous (fun t => gap t p) := by
    cases lower <;> simp only [gap, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  have hb (p : Bundle) : Continuous (fun t => bracket t p) := by
    unfold bracket
    fun_prop
  have hb₀ (p : Bundle) (t : Time) : 0 ≤ bracket t p := by
    unfold bracket a
    positivity
  exact rightOccupation_tendsto_of_width gap bracket q L
    (Eventually.of_forall hg) (Eventually.of_forall hb) (Eventually.of_forall hb₀)
    (fun n => (measurable_canonicalRightOccupation a ha q hq i k lower (width n)).aestronglyMeasurable)
    hL

end HuaPickrell.Multilevel
