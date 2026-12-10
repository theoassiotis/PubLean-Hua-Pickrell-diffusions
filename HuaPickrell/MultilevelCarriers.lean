module

public import HuaPickrell.InteriorSemigroup
public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorDensity

/-! The strict analytics and the original full-line reflected row use the
same ordered coordinates. -/

@[expose] public section

open Set MeasureTheory InterlacingDiffusions

namespace HuaPickrell.Multilevel

theorem physical_chamber_eq_strict (n : ℕ) :
    interiorStrictChamber (univ : Set ℝ) n = strictChamber n := by
  ext x
  simp [interiorStrictChamber, scalarInteriorProduct]

/-- Identify the full-line physical strict row with the analytic strict row. -/
def fullLineInteriorEquiv (n : ℕ) : interiorStrictChamber (univ : Set ℝ) n ≃ᵐ Interior n where
  toFun x := ⟨x.val, x.property.1⟩
  invFun x := ⟨x.val, x.property, fun _ => mem_univ _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_subtype_coe.subtype_mk
  measurable_invFun := measurable_subtype_coe.subtype_mk

@[simp] theorem fullLineInteriorEquiv_val {n : ℕ} (x : interiorStrictChamber (univ : Set ℝ) n) :
    (fullLineInteriorEquiv n x).val = x.val := rfl

end HuaPickrell.Multilevel
