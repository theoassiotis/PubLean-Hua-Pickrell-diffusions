module

public import HuaPickrell.FiniteLawIdentification
public import HuaPickrell.ScalarGaugeConsequences
import Mathlib.Tactic

/-! The strict analytic row law and the physical finite Hua–Pickrell law
agree at every elapsed time from a strictly ordered initial row. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open InterlacingDiffusions

namespace HuaPickrell.Multilevel

theorem measurable_toChamber (n : ℕ) : Measurable (@Interior.toChamber n) :=
  measurable_subtype_coe.subtype_mk

/-- The actual strict primal semigroup in the weighted-kernel form used by
the generic reflected coupling. This holds at time zero as well. -/
theorem primalInterior_eq_withDensity (s : ℂ) (n : ℕ) (t : Time) (x : Interior n) :
    (ScalarGauge.primalInteriorSemigroup s n).kernel t x =
      (interiorKM (ScalarGauge.primalDensity s n) n t x).withDensity
        (fun y => ENNReal.ofReal (Real.exp (-eigenvalue s n * (t : ℝ))) *
          interiorWeight n y / interiorWeight n x) := by
  let η := interiorEigenvalue s n t
  let K := interiorKM (ScalarGauge.primalDensity s n) n t
  let w := interiorWeight n
  have hm := InterlacingDiffusions.measurable_weight (interiorWeight_measurable n)
    (interiorWeight_measurable n) η⁻¹
  have he : η⁻¹ = ENNReal.ofReal (Real.exp (-eigenvalue s n * (t : ℝ))) := by
    unfold η interiorEigenvalue
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_mul]
  change (weightedKernel K η⁻¹ w w) x = _
  rw [weightedKernel, Kernel.withDensity_apply _ hm, he]

/-- The normalized strict-determinant kernel, pushed to the closed row,
is the actual finite SDE kernel of Lemma 4.2. -/
theorem primalInterior_map_toChamber (s : ℂ) {n : ℕ} (hn : 0 < n)
    (t : Time) (x : Interior n) :
    ((ScalarGauge.primalInteriorSemigroup s n).kernel t x).map Interior.toChamber =
      (hpMarkovSemigroup s n hn).kernel t (Interior.toChamber x) := by
  by_cases hzero : t = 0
  · subst t
    rw [(ScalarGauge.primalInteriorSemigroup s n).zero, (hpMarkovSemigroup s n hn).zero,
      Kernel.id_apply, Kernel.id_apply, Measure.map_dirac' (measurable_toChamber n)]
  have ht := pos_of_ne_zero hzero
  apply (measurableEmbedding_chamber_val n).map_injective
  rw [Measure.map_map measurable_subtype_coe (measurable_toChamber n)]
  change ((ScalarGauge.primalInteriorSemigroup s n).kernel t x).map Subtype.val = _
  have hC := (canonical_hasHPInteriorDensity s n hn t ht (Interior.toChamber x) x.property).2
  rw [hC, InteriorLawAssembly.map_chamber_density s t ht (Interior.toChamber x),
    ScalarGauge.primalInteriorSemigroup_density s ht x]
  let g (y : Fin n → ℝ) : ℝ≥0∞ := ENNReal.ofReal
    (KilledDoobLaw.rowDensity s (ScalarGauge.primalDensity s n) t x.val y)
  have hg : Measurable g := (InteriorLawAssembly.continuous_rowDensity s t ht x.val).measurable.ennreal_ofReal
  have hfun : (fun y : Interior n => ENNReal.ofReal
      (hpDensity s (ScalarGauge.primalDensity s n) t (Interior.toChamber x) (Interior.toChamber y))) =
      g ∘ Subtype.val := rfl
  rw [hfun]
  change (((InterlacingDiffusions.chamberVolume n).withDensity (fun y : Interior n => g y.val)).map
    (Subtype.val : Interior n → Fin n → ℝ)) =
    ((volume : Measure (Fin n → ℝ)).restrict {y | StrictMono y}).withDensity g
  rw [KilledDoobLaw.map_withDensity_comp _ Subtype.val measurable_subtype_coe g hg, chamberVolume_map]
  rfl

end HuaPickrell.Multilevel
