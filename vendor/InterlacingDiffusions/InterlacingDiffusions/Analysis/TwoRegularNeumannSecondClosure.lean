module

public import InterlacingDiffusions.Analysis.OneWallRegularC12Closure

/-! Closure of the backward second spatial jet at both regular physical
walls from the interior generator identity. -/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace InterlacingDiffusions.Analysis

/-- Continuous backward time and first spatial jets, together with the
interior generator equation, force the second spatial jet throughout the
closed physical interval. The two endpoint derivatives are one-sided. -/
theorem twoRegular_second_hasDerivWithinAt
    {l u : ℝ} (hlu : l < u) {a b Ft Fx : ℝ → ℝ}
    (ha : ContinuousOn a (Icc l u)) (hb : ContinuousOn b (Icc l u))
    (haPos : ∀ x ∈ Icc l u, 0 < a x)
    (hFt : ContinuousOn Ft (Icc l u)) (hFx : ContinuousOn Fx (Icc l u))
    (hDiff : DifferentiableOn ℝ Fx (Ioo l u))
    (hGen : ∀ x ∈ Ioo l u, a x * deriv Fx x + b x * Fx x = Ft x) :
    ∀ x ∈ Icc l u, HasDerivWithinAt Fx ((Ft x - b x * Fx x) / a x) (Icc l u) x := by
  let Q := fun x => (Ft x - b x * Fx x) / a x
  have hQc : ContinuousOn Q (Icc l u) :=
    (hFt.sub (hb.mul hFx)).div ha fun z hz => (haPos z hz).ne'
  have hDer (x : ℝ) (hx : x ∈ Ioo l u) : HasDerivAt Fx (Q x) x := by
    have hd := (hDiff x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)
    apply hd.hasDerivAt.congr_deriv
    apply (eq_div_iff (haPos x (Ioo_subset_Icc_self hx)).ne').mpr
    have h := hGen x hx
    rw [mul_comm (deriv Fx x) (a x)]
    linarith only [h]
  intro x hx
  rcases eq_or_lt_of_le hx.1 with he | hleft
  · subst x
    have hLim : Tendsto (deriv Fx) (𝓝[>] l) (𝓝 (Q l)) := by
      have hId : Tendsto id (𝓝[>] l) (𝓝[Icc l u] l) :=
        tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds,
          mem_of_superset (Ioo_mem_nhdsGT hlu) Ioo_subset_Icc_self⟩
      apply ((hQc l hx).tendsto.comp hId).congr'
      filter_upwards [Ioo_mem_nhdsGT hlu] with z hz
      exact (hDer z hz).deriv.symm
    exact (hasDerivWithinAt_Ici_of_tendsto_deriv hDiff
      ((hFx l hx).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsGT hlu) hLim).mono Icc_subset_Ici_self
  rcases eq_or_lt_of_le hx.2 with he | hright
  · subst x
    have hLim : Tendsto (deriv Fx) (𝓝[<] u) (𝓝 (Q u)) := by
      have hId : Tendsto id (𝓝[<] u) (𝓝[Icc l u] u) :=
        tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds,
          mem_of_superset (Ioo_mem_nhdsLT hlu) Ioo_subset_Icc_self⟩
      apply ((hQc u hx).tendsto.comp hId).congr'
      filter_upwards [Ioo_mem_nhdsLT hlu] with z hz
      exact (hDer z hz).deriv.symm
    exact (hasDerivWithinAt_Iic_of_tendsto_deriv hDiff
      ((hFx u hx).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsLT hlu) hLim).mono Icc_subset_Iic_self
  exact (hDer x ⟨hleft,hright⟩).hasDerivWithinAt

end InterlacingDiffusions.Analysis
