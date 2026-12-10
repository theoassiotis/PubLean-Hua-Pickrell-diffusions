module

public import HuaPickrell.CayleyCoefficients
public import HuaPickrell.LocalIto
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimeConsistency

/-! The Cayley eigenangle equation on the original Brownian basis. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
open InterlacingDiffusions.Stochastic
open LaguerreGeneral.Internal

namespace HuaPickrell.Cayley

/-- Apply the Cayley eigenangle coordinate to an ordered real row. -/
def angles {n : ℕ} (x : Chamber n) : Fin n → ℝ := angle ∘ x.val

theorem continuous_angles (n : ℕ) : Continuous (@angles n) := by
  apply continuous_pi
  intro i
  exact contDiff_angle.continuous.comp ((continuous_apply i).comp continuous_subtype_val)

theorem angles_strict {n : ℕ} {x : Chamber n} (h : Strict x) : StrictMono (angles x) :=
  angle_strictMono.comp h

/-- The noise coefficient of the angle equation in (18). -/
def angleNoise (θ : ℝ) : ℝ := 2 * Real.sqrt 2 * Real.cos (θ / 2)

theorem continuous_angleNoise : Continuous angleNoise := by
  unfold angleNoise
  fun_prop

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Equation (18) holds for the actual transformed trajectory on the
original Brownian basis, retaining the original continuous local integral. -/
theorem angles_ito_of_isHPSolution {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (s : ℂ) (D : BrownianBasis n Ω μ) (x : Chamber n)
    (X : Time → Ω → Chamber n) (h : IsHPSolution s D x X) :
    IsItôTrajectory D (fun i θ => θ i) (fun i θ => angleNoise (θ i))
      (angleDrift s n) (angles x) (fun t ω => angles (X t ω)) := by
  let Z (i : Fin n) (t : Time) (ω : Ω) := (X t ω).val i
  let K (i : Fin n) (t : Time) (ω : Ω) := sigma (Z i t ω)
  let b (i : Fin n) (t : Time) (ω : Ω) := particleDrift s n i (X t ω)
  let L (i : Fin n) (t : Time) (ω : Ω) := angleNoise (angles (X t ω) i)
  have hZ (i : Fin n) : Continuous (fun y : Chamber n => y.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hLa (i : Fin n) : StronglyAdapted D.filtration (L i) := fun t =>
    (continuous_angleNoise.comp ((continuous_apply i).comp (continuous_angles n))).comp_stronglyMeasurable
      (h.1.adapted t)
  have hLc (i : Fin n) : ∀ᵐ ω ∂μ, Continuous (fun t => L i t ω) :=
    h.1.continuous.mono fun _ hc => continuous_angleNoise.comp (((continuous_apply i).comp (continuous_angles n)).comp hc)
  have hEq (i : Fin n) : ∀ᵐ ω ∂μ, ∀ t,
      Z i t ω - Z i 0 ω = continuousLocalIto (D.brownian i) D.filtration (D.adapted i)
        (D.coordinateIncrementIndependent i) (K i) (h.1.integrandAdapted i) (h.1.integrandContinuous i) t ω +
        ∫ r in Ioc (0 : ℝ) (t : ℝ), b i r.toNNReal ω := by
    filter_upwards [h.1.initial, h.1.equation] with ω h0 he t
    change X 0 ω = x at h0
    unfold Z
    rw [h0]
    have hAt := he t i
    change (X t ω).val i = x.val i + continuousLocalIto (D.brownian i) D.filtration (D.adapted i)
      (D.coordinateIncrementIndependent i) (K i) (h.1.integrandAdapted i) (h.1.integrandContinuous i) t ω +
      ∫ r in Ioc (0 : ℝ) (t : ℝ), b i r.toNNReal ω at hAt
    linarith only [hAt]
  have hComp (i : Fin n) := LocalIto.scalar_comp (D.brownian i) D.filtration (D.adapted i)
    (D.coordinateIncrementIndependent i) (Z i) (b i) (K i)
    (fun t => (hZ i).comp_stronglyMeasurable (h.1.adapted t))
    (h.1.continuous.mono fun _ hc => (hZ i).comp hc)
    (h.1.driftIntegrable.mono fun _ hb u v => (hb u i).symm.trans (hb v i))
    (h.1.integrandAdapted i) (h.1.integrandContinuous i) (hEq i) angle contDiff_angle
  choose hDa hDc hFormula using hComp
  have hIto (i : Fin n) (j : ℕ) := continuousLocalIto_congr_on_prefix
    (hB := D.brownian i) (hBa := D.adapted i) (hind := D.coordinateIncrementIndependent i)
    (fun t ω => deriv angle (Z i t ω) * K i t ω) (L i) (hDa i) (hLa i) (hDc i) (hLc i)
    (fun _ => (j : Time)) (Eventually.of_forall fun ω t _ => angle_diffusion (Z i t ω))
  have hItoAll (i : Fin n) : ∀ᵐ ω ∂μ, ∀ t,
      continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.coordinateIncrementIndependent i)
        (fun t ω => deriv angle (Z i t ω) * K i t ω) (hDa i) (hDc i) t ω =
      continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.coordinateIncrementIndependent i)
        (L i) (hLa i) (hLc i) t ω := by
    filter_upwards [ae_all_iff.mpr (hIto i)] with ω he t
    obtain ⟨j, hj⟩ := exists_nat_ge t
    exact he j t hj
  have hBoth : ∀ᵐ ω ∂μ, ∀ (t : Time) (i : Fin n),
      IntervalIntegrable (fun r : ℝ => angleDrift s n i (angles (X r.toNNReal ω))) volume 0 (t : ℝ) ∧
      angles (X t ω) i = angles x i +
        continuousLocalIto (D.brownian i) D.filtration (D.adapted i) (D.coordinateIncrementIndependent i)
          (L i) (hLa i) (hLc i) t ω +
        ∫ r in Ioc (0 : ℝ) (t : ℝ), angleDrift s n i (angles (X r.toNNReal ω)) := by
    filter_upwards [h.1.initial, h.1.continuous, h.1.driftIntegrable,
        ae_all_iff.mpr hFormula, ae_all_iff.mpr hItoAll] with ω h0 hc hb hf hi t i
    have hZc : Continuous (fun r : ℝ => Z i r.toNNReal ω) :=
      ((hZ i).comp hc).comp continuous_real_toNNReal
    have hKc : Continuous (fun r : ℝ => K i r.toNNReal ω) :=
      (show Continuous sigma by unfold sigma a; fun_prop).comp hZc
    have hD : IntegrableOn (fun r : ℝ => deriv angle (Z i r.toNNReal ω) * b i r.toNNReal ω)
        (Ioc 0 (t : ℝ)) volume :=
      ((hb t i).continuousOn_mul ((contDiff_angle.continuous_deriv (by norm_num)).comp hZc).continuousOn).1
    have hQ : IntegrableOn (fun r : ℝ => iteratedDeriv 2 angle (Z i r.toNNReal ω) * K i r.toNNReal ω ^ 2)
        (Ioc 0 (t : ℝ)) volume :=
      (((contDiff_angle.continuous_iteratedDeriv' 2).comp hZc).mul (hKc.pow 2)).intervalIntegrable 0 (t : ℝ) |>.1
    have hCoeff (r : ℝ) : angleDrift s n i (angles (X r.toNNReal ω)) =
        deriv angle (Z i r.toNNReal ω) * b i r.toNNReal ω +
          (1/2 : ℝ) * (iteratedDeriv 2 angle (Z i r.toNNReal ω) * K i r.toNNReal ω ^ 2) := by
      have hp := angle_particleDrift s n i (X r.toNNReal ω)
      have hk : K i r.toNNReal ω ^ 2 = 2 * a (Z i r.toNNReal ω) := by
        unfold K sigma
        exact Real.sq_sqrt (by unfold a; positivity)
      rw [hk, show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
      change angleDrift s n i (angle ∘ (X r.toNNReal ω).val) = _
      rw [← hp]
      unfold b Z
      ring
    have hd : (∫ r in Ioc (0 : ℝ) (t : ℝ), angleDrift s n i (angles (X r.toNNReal ω))) =
      (∫ r in Ioc (0 : ℝ) (t : ℝ), deriv angle (Z i r.toNNReal ω) * b i r.toNNReal ω) +
      (1/2 : ℝ) * ∫ r in Ioc (0 : ℝ) (t : ℝ), iteratedDeriv 2 angle (Z i r.toNNReal ω) * K i r.toNNReal ω ^ 2 := by
      simp_rw [hCoeff]
      rw [integral_add hD (hQ.const_mul _), integral_const_mul]
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mpr
      ((hD.add (hQ.const_mul _)).congr (Eventually.of_forall fun r => (hCoeff r).symm)), ?_⟩
    have he := hf i t
    rw [hi i t] at he
    change X 0 ω = x at h0
    change angle ((X t ω).val i) - angle ((X 0 ω).val i) = _ at he
    rw [h0] at he
    change angle ((X t ω).val i) = angle (x.val i) + _ + _
    linarith only [he, hd]
  have hDrift : ∀ᵐ ω ∂μ, ∀ (t : ℝ) (i : Fin n),
      IntervalIntegrable (fun r => angleDrift s n i (angles (X r.toNNReal ω))) volume 0 t := by
    filter_upwards [hBoth] with ω he t i
    by_cases ht : 0 ≤ t
    · simpa only [Real.coe_toNNReal t ht] using (he t.toNNReal i).1
    · have hle : t ≤ 0 := le_of_not_ge ht
      apply IntervalIntegrable.symm
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
      have hb : IntegrableOn (fun _ : ℝ => angleDrift s n i (angles (X 0 ω))) (Ioc t 0) volume :=
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => angleDrift s n i (angles (X 0 ω))) volume t 0).1
      apply hb.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.toNNReal_of_nonpos hr.2]
  exact ⟨h.1.initial.mono fun _ h0 => congrArg angles h0,
    fun t => (continuous_angles n).comp_stronglyMeasurable (h.1.adapted t),
    h.1.continuous.mono fun _ hc => (continuous_angles n).comp hc, hLa, hLc,
    hDrift, hBoth.mono fun _ he t i => (he t i).2⟩

end HuaPickrell.Cayley
