module

/- Nonnegative integration in the Weyl formula.
This module concerns static finite-dimensional entry-volume and spectral identities. -/

public import HuaPickrell.DysonReuse.SourceWeyl

/-! Tonelli's theorem for the two adjacent ordered spectral levels.
The box support itself supplies the chamber restrictions. -/

@[expose] public section
open Set MeasureTheory CauchyMoments InterlacingDiffusions
open scoped ENNReal BigOperators
namespace HuaPickrell.DysonReuse
noncomputable section

theorem lintegral_ascending_interlacing_product (n : ℕ)
    (W : (Fin n → ℝ) → ℝ≥0∞) (G : (Fin (n+1) → ℝ) → ℝ≥0∞)
    (hW : Measurable W) (hG : Measurable G) :
    (∫⁻ x : Fin n → ℝ in ascendingChamber n,
      ∫⁻ lam in {lam : Fin (n+1) → ℝ | x ∈ interlacingBox lam}, W x*G lam) =
      ∫⁻ lam : Fin (n+1) → ℝ in ascendingChamber (n+1),
        (∫⁻ x : Fin n → ℝ in interlacingBox lam,W x)*G lam := by
  let K : (Fin n → ℝ) × (Fin (n+1) → ℝ) → ℝ≥0∞ :=
    {p | p.1 ∈ interlacingBox p.2}.indicator (fun p => W p.1*G p.2)
  have hK : Measurable K := ((hW.comp measurable_fst).mul (hG.comp measurable_snd)).indicator
    (measurableSet_interlacingRelation n)
  have hleft : (∫⁻ x : Fin n → ℝ in ascendingChamber n,
      ∫⁻ lam in {lam : Fin (n+1) → ℝ | x ∈ interlacingBox lam}, W x*G lam) =
      ∫⁻ x : Fin n → ℝ in ascendingChamber n,∫⁻ lam : Fin (n+1) → ℝ,K (x,lam) := by
    apply lintegral_congr
    intro x
    rw [← lintegral_indicator (measurableSet_interlacingEndpoints x)]
    rfl
  rw [hleft,lintegral_lintegral_swap (f := fun x lam => K (x,lam)) hK.aemeasurable]
  have hinner (lam : Fin (n+1) → ℝ) :
      (∫⁻ x : Fin n → ℝ in ascendingChamber n,K (x,lam)) =
        (∫⁻ x : Fin n → ℝ in interlacingBox lam,W x)*G lam := by
    have he : (fun x => K (x,lam)) =
        (interlacingBox lam).indicator (fun x => W x*G lam) := rfl
    rw [he,lintegral_indicator (measurableSet_interlacingBox lam),
      Measure.restrict_restrict (measurableSet_interlacingBox lam),
      inter_eq_left.mpr (interlacingBox_subset_ascendingChamber lam),lintegral_mul_const _ hW]
  simp_rw [hinner]
  symm
  apply setLIntegral_eq_of_support_subset
  intro lam hlam
  by_contra hnot
  have he := interlacingBox_eq_empty_of_not_strictMono lam hnot
  have hz : (∫⁻ x : Fin n → ℝ in interlacingBox lam,W x)*G lam=0 := by rw [he]; simp
  exact hlam hz

end
end HuaPickrell.DysonReuse
