module

public import HuaPickrell.MultilevelFibreScale
public import HuaPickrell.MultilevelCarriers
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelSourceLinks
import Mathlib.Tactic

/-! The exact physical one-step fibre from the reflected-array source,
specialized to the Hua–Pickrell lower weight. This module is checked in the
aa15237 interlacing dependency probe; it is not part of the unchanged main pin. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
open InterlacingDiffusions InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace HuaPickrell.Multilevel

def physicalLowerWeight (s : ℂ) (n : ℕ)
    (y : interiorStrictChamber (univ : Set ℝ) n) : ℝ≥0∞ :=
  lowerWeight s n (fullLineInteriorEquiv n y)

theorem measurable_physicalLowerWeight (s : ℂ) (n : ℕ) :
    Measurable (physicalLowerWeight s n) :=
  (lowerWeight_measurable s n).comp (fullLineInteriorEquiv n).measurable

theorem hp_actualPhysicalDualSpeed_eq (s : ℂ) (N : ℕ) (z : ℝ) :
    actualPhysicalDualSpeed univ a (drift s N) 0 1 z =
      ENNReal.ofReal (dualSpeed s N z) := by
  rw [actualPhysicalDualSpeed, indicator_of_mem (mem_univ z), hp_scaleDensity_eq_dualSpeed]

set_option maxHeartbeats 1100000 in
/-- Exact normalizer and ambient normalized lower-link law, with only the
scalar scale-density identification left as an explicit adapter premise. -/
theorem physicalFibre_of_scaleDensity (s : ℂ) (n : ℕ)
    (R : ScalarDiffusionRegularOn a (drift s (n + 1)) univ)
    (hscale : ∀ z, scalarScaleDensity a (drift s (n + 1)) 0 1 z =
      dualSpeed s (n + 1) z)
    (x : interiorStrictChamber (univ : Set ℝ) (n + 1)) :
    gtFibreNormalizer R 0 1 (physicalLowerWeight s n) x =
        ENNReal.ofReal (HuaPickrell.vandermonde x.val / (n.factorial : ℝ)) ∧
    Measure.map Subtype.val (gtLowerLink R 0 1 (physicalLowerWeight s n) x) =
      brownianMeasure x.val := by
  obtain ⟨gbar, _, hg, hN, hLink⟩ :=
    gtFibreNormalizer_and_lowerLink_eq_density R 0 1 (mem_univ 0) one_pos
      (physicalLowerWeight s n) (measurable_physicalLowerWeight s n)
  let xx : Interior (n + 1) := fullLineInteriorEquiv (n + 1) x
  have hg' (y : Interior n) : gbar y.val = lowerWeight s n y :=
    hg ((fullLineInteriorEquiv n).symm y)
  have hG := fibre_integrand_eq_vandermonde_ae s xx gbar hg'
  have hNorm : gtFibreNormalizer R 0 1 (physicalLowerWeight s n) x =
      ENNReal.ofReal (HuaPickrell.vandermonde x.val / (n.factorial : ℝ)) := by
    rw [hN]
    simp_rw [hscale]
    exact fibre_integral_lowerWeight s xx gbar hg'
  refine ⟨hNorm, ?_⟩
  rw [hLink, brownianMeasure]
  apply withDensity_congr_ae
  filter_upwards [hG] with y hy
  simp_rw [hscale]
  rw [hy, hNorm]
  have hV : 0 < HuaPickrell.vandermonde x.val :=
    vandermonde_pos_of_strictMono x.property.1
  have hFac : 0 < (n.factorial : ℝ) := by positivity
  rw [← ENNReal.ofReal_div_of_pos (div_pos hV hFac)]
  unfold brownianDensity InterlacingDiffusions.vandermonde
  rw [← HuaPickrell.vandermonde_eq_det, ← HuaPickrell.vandermonde_eq_det]
  congr 1
  field_simp [hV.ne', hFac.ne']

theorem physicalLowerLink_strict_of_scaleDensity (s : ℂ) (n : ℕ)
    (R : ScalarDiffusionRegularOn a (drift s (n + 1)) univ)
    (hscale : ∀ z, scalarScaleDensity a (drift s (n + 1)) 0 1 z =
      dualSpeed s (n + 1) z)
    (x : interiorStrictChamber (univ : Set ℝ) (n + 1)) :
    Measure.map (fullLineInteriorEquiv n)
      (gtLowerLink R 0 1 (physicalLowerWeight s n) x) =
        brownianLiveKernel n (⟨x.val, x.property.1⟩ : StrictX n) := by
  apply (strictYEmbedding n).map_injective
  rw [Measure.map_map measurable_subtype_coe (fullLineInteriorEquiv n).measurable]
  change Measure.map Subtype.val (gtLowerLink R 0 1 (physicalLowerWeight s n) x) = _
  rw [(physicalFibre_of_scaleDensity s n R hscale x).2,
    ← Kernel.map_apply (brownianLiveKernel n) measurable_subtype_coe,
    brownianLiveKernel_map, brownianKernel_apply]

/-- The actual normalized physical fibre, transported from its strict carrier,
is precisely the adjacent spectral link used by Hua–Pickrell. -/
theorem physicalLowerLink_toChamber_of_scaleDensity (s : ℂ) (n : ℕ)
    (R : ScalarDiffusionRegularOn a (drift s (n + 1)) univ)
    (hscale : ∀ z, scalarScaleDensity a (drift s (n + 1)) 0 1 z =
      dualSpeed s (n + 1) z)
    (K : Kernel (Chamber (n + 1)) (Chamber n)) (hK : IsSpectralLink K)
    (x : interiorStrictChamber (univ : Set ℝ) (n + 1)) :
    Measure.map (Interior.toChamber ∘ fullLineInteriorEquiv n)
      (gtLowerLink R 0 1 (physicalLowerWeight s n) x) =
        K (Interior.toChamber (fullLineInteriorEquiv (n + 1) x)) := by
  rw [← Measure.map_map (measurable_interiorToChamber n)
    (fullLineInteriorEquiv n).measurable,
    physicalLowerLink_strict_of_scaleDensity s n R hscale x]
  exact brownianLiveKernel_toChamber K hK (fullLineInteriorEquiv (n + 1) x)

theorem physicalFibreNormalizer_pos_finite_of_scaleDensity (s : ℂ) (n : ℕ)
    (R : ScalarDiffusionRegularOn a (drift s (n + 1)) univ)
    (hscale : ∀ z, scalarScaleDensity a (drift s (n + 1)) 0 1 z =
      dualSpeed s (n + 1) z)
    (x : interiorStrictChamber (univ : Set ℝ) (n + 1)) :
    0 < gtFibreNormalizer R 0 1 (physicalLowerWeight s n) x ∧
      gtFibreNormalizer R 0 1 (physicalLowerWeight s n) x < ∞ := by
  rw [(physicalFibre_of_scaleDensity s n R hscale x).1]
  exact ⟨ENNReal.ofReal_pos.mpr (div_pos
    (vandermonde_pos_of_strictMono x.property.1) (by positivity)), ENNReal.ofReal_lt_top⟩

theorem physicalFibreNormalizer_ratio_of_scaleDensity (s : ℂ) (n : ℕ)
    (R : ScalarDiffusionRegularOn a (drift s (n + 1)) univ)
    (hscale : ∀ z, scalarScaleDensity a (drift s (n + 1)) 0 1 z =
      dualSpeed s (n + 1) z)
    (x y : interiorStrictChamber (univ : Set ℝ) (n + 1)) :
    gtFibreNormalizer R 0 1 (physicalLowerWeight s n) y /
      gtFibreNormalizer R 0 1 (physicalLowerWeight s n) x =
        ENNReal.ofReal (HuaPickrell.vandermonde y.val) /
          ENNReal.ofReal (HuaPickrell.vandermonde x.val) := by
  have hx : 0 < HuaPickrell.vandermonde x.val := vandermonde_pos_of_strictMono x.property.1
  have hf : 0 < (n.factorial : ℝ) := by positivity
  rw [(physicalFibre_of_scaleDensity s n R hscale y).1,
    (physicalFibre_of_scaleDensity s n R hscale x).1,
    ← ENNReal.ofReal_div_of_pos (div_pos hx hf), ← ENNReal.ofReal_div_of_pos hx]
  congr 1
  field_simp

theorem hp_fibre_regular (s : ℂ) (N : ℕ) :
    ScalarDiffusionRegularOn a (drift s N) univ where
  isOpen := isOpen_univ
  ordConnected := Set.ordConnected_univ
  diffusion := by unfold a; fun_prop
  positive := fun x _ => a_pos x
  drift := by unfold drift; fun_prop

def hpFibreNormalizer (s : ℂ) (n : ℕ) :
    interiorStrictChamber (univ : Set ℝ) (n + 1) → ℝ≥0∞ :=
  gtFibreNormalizer (hp_fibre_regular s (n + 1)) 0 1 (physicalLowerWeight s n)

def hpLowerLink (s : ℂ) (n : ℕ) :
    Kernel (interiorStrictChamber (univ : Set ℝ) (n + 1))
      (interiorStrictChamber (univ : Set ℝ) n) :=
  gtLowerLink (hp_fibre_regular s (n + 1)) 0 1 (physicalLowerWeight s n)

/-- Exact physical fibre normalizer for the scalar upper generator at rank
`n + 1` and the prescribed killed-dual lower weight. -/
theorem hpFibreNormalizer_eq (s : ℂ) (n : ℕ)
    (x : interiorStrictChamber (univ : Set ℝ) (n + 1)) :
    hpFibreNormalizer s n x =
      ENNReal.ofReal (HuaPickrell.vandermonde x.val / (n.factorial : ℝ)) :=
  (physicalFibre_of_scaleDensity s n (hp_fibre_regular s (n + 1))
    (hp_scaleDensity_eq_dualSpeed s (n + 1)) x).1

theorem hpFibreNormalizer_pos_finite (s : ℂ) (n : ℕ)
    (x : interiorStrictChamber (univ : Set ℝ) (n + 1)) :
    0 < hpFibreNormalizer s n x ∧ hpFibreNormalizer s n x < ∞ :=
  physicalFibreNormalizer_pos_finite_of_scaleDensity s n (hp_fibre_regular s (n + 1))
    (hp_scaleDensity_eq_dualSpeed s (n + 1)) x

instance hpLowerLink_isMarkov (s : ℂ) (n : ℕ) : IsMarkovKernel (hpLowerLink s n) :=
  gtLowerLink_isMarkov (hp_fibre_regular s (n + 1)) 0 1 (physicalLowerWeight s n)
    (measurable_physicalLowerWeight s n) (hpFibreNormalizer_pos_finite s n)

theorem hpLowerLink_strict (s : ℂ) (n : ℕ)
    (x : interiorStrictChamber (univ : Set ℝ) (n + 1)) :
    Measure.map (fullLineInteriorEquiv n) (hpLowerLink s n x) =
      brownianLiveKernel n (⟨x.val, x.property.1⟩ : StrictX n) :=
  physicalLowerLink_strict_of_scaleDensity s n (hp_fibre_regular s (n + 1))
    (hp_scaleDensity_eq_dualSpeed s (n + 1)) x

theorem hpLowerLink_toChamber (s : ℂ) (n : ℕ)
    (K : Kernel (Chamber (n + 1)) (Chamber n)) (hK : IsSpectralLink K)
    (x : interiorStrictChamber (univ : Set ℝ) (n + 1)) :
    Measure.map (Interior.toChamber ∘ fullLineInteriorEquiv n) (hpLowerLink s n x) =
      K (Interior.toChamber (fullLineInteriorEquiv (n + 1) x)) :=
  physicalLowerLink_toChamber_of_scaleDensity s n (hp_fibre_regular s (n + 1))
    (hp_scaleDensity_eq_dualSpeed s (n + 1)) K hK x

theorem hpFibreNormalizer_ratio (s : ℂ) (n : ℕ)
    (x y : interiorStrictChamber (univ : Set ℝ) (n + 1)) :
    hpFibreNormalizer s n y / hpFibreNormalizer s n x =
      ENNReal.ofReal (HuaPickrell.vandermonde y.val) /
        ENNReal.ofReal (HuaPickrell.vandermonde x.val) :=
  physicalFibreNormalizer_ratio_of_scaleDensity s n (hp_fibre_regular s (n + 1))
    (hp_scaleDensity_eq_dualSpeed s (n + 1)) x y

theorem hpFibreNormalizer_ratio_interiorWeight (s : ℂ) (n : ℕ)
    (x y : interiorStrictChamber (univ : Set ℝ) (n + 1)) :
    hpFibreNormalizer s n y / hpFibreNormalizer s n x =
      interiorWeight (n + 1) (fullLineInteriorEquiv (n + 1) y) /
        interiorWeight (n + 1) (fullLineInteriorEquiv (n + 1) x) := by
  simpa only [interiorWeight, fullLineInteriorEquiv_val] using hpFibreNormalizer_ratio s n x y

end HuaPickrell.Multilevel
