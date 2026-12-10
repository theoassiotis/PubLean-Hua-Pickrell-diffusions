module

public import HuaPickrell.MultilevelFibreSource

/-! Fixed-time contact exclusion for the actual normalized Gibbs fibre. -/

@[expose] public section

open Filter Set MeasureTheory
open InterlacingDiffusions

namespace HuaPickrell.Multilevel

/-- Every cross-row equality is a Lebesgue-null coordinate hyperplane in
the physical Gibbs fibre, including the two contact faces of each gap. -/
theorem hpLowerLink_ae_cross_ne (s : ℂ) (n : ℕ)
    (x : interiorStrictChamber (univ : Set ℝ) (n + 1)) :
    ∀ᵐ y ∂hpLowerLink s n x, ∀ i j, y.val j ≠ x.val i := by
  have hm : Measure.map Subtype.val (hpLowerLink s n x) = brownianMeasure x.val :=
    (physicalFibre_of_scaleDensity s n (hp_fibre_regular s (n + 1))
      (hp_scaleDensity_eq_dualSpeed s (n + 1)) x).2
  have hAbs : brownianMeasure x.val ≪ (volume : Measure (Fin n → ℝ)) :=
    (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  apply ae_of_ae_map (f := Subtype.val) measurable_subtype_coe.aemeasurable
    (p := fun y : Fin n → ℝ => y j ≠ x.val i)
  rw [hm]
  apply hAbs.ae_le
  exact Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure ℝ)) j (x.val i)

end HuaPickrell.Multilevel
