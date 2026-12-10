module

public import HuaPickrell.MultilevelDualWeight
public import HuaPickrell.VandermondeLink
public import InterlacingDiffusions.BrownianSupport
public import InterlacingDiffusions.BrownianLive
import Mathlib.Tactic

/-! Algebra and ambient fibre measures for the one-step link in (15).
These lemmas only use the currently pinned analytical fibre API. -/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
open InterlacingDiffusions

namespace HuaPickrell.Multilevel

theorem dualSpeedProduct_mul_lowerWeight (s : ℂ) {n : ℕ} (y : Interior n) :
    ENNReal.ofReal (∏ i, dualSpeed s (n + 1) (y.val i)) * lowerWeight s n y =
      ENNReal.ofReal (HuaPickrell.vandermonde y.val) := by
  rw [lowerWeight, ← ENNReal.ofReal_mul
    (Finset.prod_nonneg fun i _ => (dualSpeed_pos s (n + 1) _).le)]
  congr 1
  unfold dualVandermondeWeight
  change (∏ i, dualSpeed s (n + 1) (y.val i)) *
    (HuaPickrell.vandermonde y.val * dualParticleWeight s (Interior.toChamber y)) = _
  calc
    _ = HuaPickrell.vandermonde y.val *
        (dualParticleWeight s (Interior.toChamber y) *
          ∏ i, dualSpeed s (n + 1) (y.val i)) := by ring
    _ = _ := by
      have hc := dualParticleWeight_mul_dualSpeed s (Interior.toChamber y)
      change dualParticleWeight s (Interior.toChamber y) *
        (∏ i, dualSpeed s (n + 1) (y.val i)) = 1 at hc
      rw [hc, mul_one]

theorem fibre_integrand_eq_vandermonde_ae (s : ℂ) {n : ℕ}
    (x : Interior (n + 1)) (gbar : (Fin n → ℝ) → ℝ≥0∞)
    (hg : ∀ y : Interior n, gbar y.val = lowerWeight s n y) :
    (fun y => ENNReal.ofReal (∏ i, dualSpeed s (n + 1) (y i)) * gbar y) =ᵐ[
      (volume : Measure (Fin n → ℝ)).restrict (fibre x.val)]
      fun y => ENNReal.ofReal (HuaPickrell.vandermonde y) := by
  have hs : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)).restrict (fibre x.val), StrictMono y := by
    rw [← Measure.restrict_congr_set (strictFibre_ae_eq_fibre x.val)]
    exact (ae_restrict_mem (measurableSet_strictFibre x.val)).mono fun _ hy =>
      strictMono_of_mem_strictFibre x.property.monotone hy
  filter_upwards [hs] with y hy
  rw [hg ⟨y, hy⟩]
  exact dualSpeedProduct_mul_lowerWeight s ⟨y, hy⟩

/-- The exact upper Vandermonde divided by the lower-rank factorial, for
any measurable extension of the actual lower weight off its strict carrier. -/
theorem fibre_integral_lowerWeight (s : ℂ) {n : ℕ}
    (x : Interior (n + 1)) (gbar : (Fin n → ℝ) → ℝ≥0∞)
    (hg : ∀ y : Interior n, gbar y.val = lowerWeight s n y) :
    (∫⁻ y in fibre x.val,
      ENNReal.ofReal (∏ i, dualSpeed s (n + 1) (y i)) * gbar y) =
      ENNReal.ofReal (HuaPickrell.vandermonde x.val / (n.factorial : ℝ)) := by
  rw [lintegral_congr_ae (fibre_integrand_eq_vandermonde_ae s x gbar hg)]
  have h := weightedNormalizer_brownian x.val x.property
  simpa only [weightedNormalizer, Finset.prod_const_one, one_mul,
    InterlacingDiffusions.vandermonde, HuaPickrell.vandermonde_eq_det] using h

theorem spectralLinkDensity_eq_brownianWeight {n : ℕ}
    (x : Chamber (n + 1)) (y : Chamber n) :
    spectralLinkDensity x y = brownianWeight x.val y.val := by
  classical
  have hi : y.val ∈ fibre x.val ↔ Interlaces x y := mem_fibre_iff
  by_cases h : Interlaces x y
  · rw [spectralLinkDensity, ite_eq_left h, brownianWeight, indicator_of_mem (hi.mpr h),
      brownianDensity]
    simp only [HuaPickrell.vandermonde_eq_det]
    rfl
  · rw [spectralLinkDensity, ite_eq_right h, brownianWeight,
      indicator_of_notMem (fun hy => h (hi.mp hy))]

/-- Forgetting the weak-chamber proof in the paper's density gives the
same ambient law as the strict Brownian fibre measure. -/
theorem map_spectralDensity_brownianMeasure {n : ℕ} (x : Chamber (n + 1)) :
    Measure.map Subtype.val ((HuaPickrell.chamberVolume n).withDensity
      (fun y => ENNReal.ofReal (spectralLinkDensity x y))) = brownianMeasure x.val := by
  have hm : Measurable (fun y : Fin n → ℝ => ENNReal.ofReal (brownianWeight x.val y)) :=
    ((measurable_brownianWeight n).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have he : (fun y : Chamber n => ENNReal.ofReal (spectralLinkDensity x y)) =
      (fun y => ENNReal.ofReal (brownianWeight x.val y)) ∘ Subtype.val := by
    funext y
    rw [Function.comp_apply, spectralLinkDensity_eq_brownianWeight]
  rw [he, LaguerreGeneral.Internal.map_withDensity_comp _ _ _
    (measurableEmbedding_chamber_val n).measurable hm, chamberVolume_map_val]
  have hi : (fun y => ENNReal.ofReal (brownianWeight x.val y)) =
      (fibre x.val).indicator (fun y => ENNReal.ofReal (brownianDensity x.val y)) := by
    funext y
    by_cases hy : y ∈ fibre x.val <;> simp [brownianWeight, hy]
  rw [hi, withDensity_indicator (measurableSet_fibre x.val),
    Measure.restrict_restrict (measurableSet_fibre x.val)]
  have hsub : fibre x.val ⊆ {y : Fin n → ℝ | Monotone y} :=
    fun _ hy => monotone_of_mem_fibre x.property hy
  rw [inter_eq_left.mpr hsub]
  rfl

theorem measurable_interiorToChamber (n : ℕ) :
    Measurable (Interior.toChamber : Interior n → Chamber n) :=
  measurable_subtype_coe.subtype_mk

/-- The strict-carrier live link transported to the paper's closed chamber
is every link satisfying the exact `IsSpectralLink` specification at this start. -/
theorem brownianLiveKernel_toChamber {n : ℕ}
    (K : Kernel (Chamber (n + 1)) (Chamber n)) (hK : IsSpectralLink K)
    (x : Interior (n + 1)) :
    Measure.map Interior.toChamber
      (brownianLiveKernel n (⟨x.val, x.property⟩ : StrictX n)) = K (Interior.toChamber x) := by
  apply (measurableEmbedding_chamber_val n).map_injective
  rw [Measure.map_map measurable_subtype_coe (measurable_interiorToChamber n)]
  change Measure.map Subtype.val (brownianLiveKernel n (⟨x.val, x.property⟩ : StrictX n)) = _
  rw [← Kernel.map_apply (brownianLiveKernel n) measurable_subtype_coe,
    brownianLiveKernel_map, brownianKernel_apply,
    (hK.2.1 (Interior.toChamber x) x.property), map_spectralDensity_brownianMeasure]
  rfl

end HuaPickrell.Multilevel
