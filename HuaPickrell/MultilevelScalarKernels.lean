module

public import HuaPickrell.MultilevelScalarLifetime
public import HuaPickrell.MultilevelCarriers
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerYDoob
import Mathlib.Tactic

/-! Match the full-line lifetime kernels used in the reflected theorem with
the actual scalar kernels already identified for Hua–Pickrell. -/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions InterlacingDiffusions.Stochastic
  InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace HuaPickrell.Multilevel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Time → Ω → ℝ} {hB : IsBrownianReal B μ} {ℱ : Filtration Time mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ r t, r ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B r ω) inferInstance) (ℱ r) μ}

local notation "whole" => (univ : Set ℝ)

variable {c d : ℝ} {E : ScalarInteriorExhaustion whole 0}
  (F : LifetimeScalarKernelFamily a (fun x => c * x + d) E hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, μ N = 0 → MeasurableSet[ℱ 0] N)

local notation "R" => affine_regular c d

private theorem continuous_density_eq {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hp' : ∀ z, 0 ≤ p z) (hq' : ∀ z, 0 ≤ q z)
    (h : (volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (p y)) =
      volume.withDensity (fun y => ENNReal.ofReal (q y))) : p = q := by
  apply (Continuous.ae_eq_iff_eq volume hp hq).mp
  have hAE := (withDensity_eq_iff_of_sigmaFinite
    hp.measurable.ennreal_ofReal.aemeasurable hq.measurable.ennreal_ofReal.aemeasurable).mp h
  filter_upwards [hAE] with y hy
  exact (ENNReal.ofReal_eq_ofReal_iff (hp' y) (hq' y)).mp hy

set_option maxHeartbeats 550000 in
                                                                       
                                                                      
theorem affine_lifetime_density {k : ℝ} (hk : 0 < k) {t : Time} (ht : 0 < t) (x : ℝ) :
    actualLifetimeRegularDensity F R hNull (mem_univ 0) hk t x = ScalarGauge.density c d t x := by
  let p := actualLifetimeRegularDensity F R hNull (mem_univ 0) hk t x
  let q := ScalarGauge.density c d t x
  let ξ : whole := ⟨x, mem_univ _⟩
  have hp := actualLifetimeRegularDensity_properties F R hNull (mem_univ 0) hk ht
  have hK : F.kernel R (ξ,t) = (volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (p y)) :=
    (hp.1 ξ).2
  have hpc : Continuous p :=
    (actualLifetimeRegularDensity_continuous F R hNull (mem_univ 0) hk).comp
      (continuous_const.prodMk (continuous_id.subtype_mk fun y => mem_univ y) :
        Continuous (fun y : ℝ => ((ξ, (⟨t,ht⟩ : ScalarPositiveTime)), (⟨y,mem_univ y⟩ : whole))))
  have hpair : Continuous (fun y : ℝ => (x, y)) := continuous_const.prodMk continuous_id
  have hqc : Continuous q := by
    change Continuous ((fun w : ℝ × ℝ => ScalarGauge.density c d t w.1 w.2) ∘ fun y => (x, y))
    exact (ScalarGauge.continuous_density c d t).comp hpair
  apply continuous_density_eq hpc hqc (hp.2.1 ξ) (fun y => (ScalarGauge.density_pos c d ht x y).le)
  rw [← hK, affine_lifetime_kernel F hNull ξ t]
  exact ScalarGauge.affine_kernel_eq_density c d t ht x

set_option backward.isDefEq.respectTransparency false in
/-- The actual collision-killed row is the analytic determinant at every time,
including the identity kernel at zero. -/
theorem affine_actualKM_map {n : ℕ} {k : ℝ} (hk : 0 < k) (t : Time)
    (x : interiorStrictChamber whole n) :
    (actualFellerKMKernel F R hNull (mem_univ 0) hk t x).map (fullLineInteriorEquiv n) =
      interiorKM (ScalarGauge.density c d) n t (fullLineInteriorEquiv n x) := by
  let e := fullLineInteriorEquiv n
  by_cases ht : t = 0
  · subst t
    rw [actualFellerKMKernel_zero, interiorKM, ite_eq_left rfl, Kernel.id_apply, Kernel.id_apply,
      Measure.map_dirac' e.measurable]
  apply (strictYEmbedding n).map_injective
  rw [Measure.map_map measurable_subtype_coe e.measurable]
  change (actualFellerKMKernel F R hNull (mem_univ 0) hk t x).map Subtype.val =
    (interiorKM (ScalarGauge.density c d) n t (e x)).map Subtype.val
  obtain ⟨hm,hK⟩ := actualFellerKMKernel_map_physicalDensity F R hNull (mem_univ 0) hk
    (pos_of_ne_zero ht) x
  have hp : actualLifetimeRegularDensity F R hNull (mem_univ 0) hk t = ScalarGauge.density c d t :=
    funext (affine_lifetime_density F hNull hk (pos_of_ne_zero ht))
  rw [hp] at hm hK
  let density (y : Fin n → ℝ) :=
    ENNReal.ofReal (determinantKernel (ScalarGauge.density c d t) x.val y)
  have hmeas := measurable_interiorKMDensity (n := n) (p := ScalarGauge.density c d)
    (ScalarGauge.continuous_density c d t)
  rw [hK, interiorKM, ite_eq_right ht, interiorKMPositive, densityKernel_apply _ hmeas]
  change (volume.restrict (interiorStrictChamber whole n)).withDensity density =
    ((InterlacingDiffusions.chamberVolume n).withDensity (density ∘ Subtype.val)).map Subtype.val
  rw [map_withDensity_observable _ _ _ measurable_subtype_coe (show Measurable density from hm),
    chamberVolume_map, physical_chamber_eq_strict]

/-- Transport the original reflected theorem's strict Doob kernels to the
shared analytic carrier without changing paths, weights, or times. -/
theorem affine_actualDoob_map {n : ℕ} {k : ℝ} (hk : 0 < k) (t : Time) (rate : ℝ)
    (w : interiorStrictChamber whole n → ℝ≥0∞) (hw : Measurable w)
    (x : interiorStrictChamber whole n) :
    (actualFellerKMDoobKernel F R hNull (mem_univ 0) hk t (fellerDoobEigenvalue rate t) w x).map
        (fullLineInteriorEquiv n) =
      (interiorKM (ScalarGauge.density c d) n t (fullLineInteriorEquiv n x)).withDensity
        (fun y => ENNReal.ofReal (Real.exp (-rate * (t : ℝ))) *
          w ((fullLineInteriorEquiv n).symm y) / w x) := by
  let e := fullLineInteriorEquiv n
  let g (y : Interior n) := ENNReal.ofReal (Real.exp (-rate * (t : ℝ))) * w (e.symm y) / w x
  have hg : Measurable g := (measurable_const.mul (hw.comp e.symm.measurable)).div_const _
  have he : (fun y => ENNReal.ofReal (Real.exp (-rate * (t : ℝ))) * w y / w x) = g ∘ e := by
    funext y
    simp [g]
  rw [actualFellerKMDoobKernel_apply F R hNull (mem_univ 0) hk t rate w hw, he,
    map_withDensity_observable _ _ _ e.measurable hg, affine_actualKM_map F hNull hk]

end HuaPickrell.Multilevel
