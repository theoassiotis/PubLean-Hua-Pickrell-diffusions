module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallDominatedKernelDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelActionBackward
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelGenerator

/-! Backward equations for the literal pointwise action of the original
one-wall killed semigroup once its positive-time L² action is continuous
in the starting position. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory InnerProductSpace Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
  {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
  [IsFiniteMeasure (scalarSpeedMeasure a b I c k)]
  (C : ℝ≥0 → ℝ≥0)
  (hDom : ∀ (t : ℝ≥0), 0 < t → ∀ x : ℝ,
    F.realTimeKernel hNull R D L hb hρ hNoise t x ≤ (C t : ℝ≥0∞) • scalarSpeedMeasure a b I c k)

local notation "κ" => F.realTimeKernel hNull R D L hb hρ hNoise
local notation "ν" => scalarSpeedMeasure a b I c k
local notation "H" => Lp ℂ 2 ν
local notation "S" => F.l2Operator hNull R D L hb hρ hNoise hc hk
local notation "T" => (fun t : ℝ => S (Real.toNNReal t))
local notation "q" => F.dominatedRieszRow R D hNull L hb hρ hNoise C hDom

/-- The actual pointwise action on a speed-L² class. -/
def dominatedKernelL2Action (t x : ℝ) (f : H) : ℂ :=
  inner ℂ (q t.toNNReal x) f

local notation "U" => F.dominatedKernelL2Action R D hNull L hb hρ hNoise C hDom

include hc hk in
theorem dominatedKernelL2Action_ae {t : ℝ} (ht : 0 < t) (f : H) :
    (fun x => U t x f) =ᵐ[ν] T t f := by
  filter_upwards [F.l2Operator_apply_ae hNull R D L hb hρ hNoise hc hk t.toNNReal f] with x hx
  exact (F.dominatedRieszRow_eval R D hNull L hb hρ hNoise C hDom
    (Real.toNNReal_pos.mpr ht) x f).trans hx.symm

include hc hk in
theorem dominatedKernelL2Action_eq_fixed_anchor {r : ℝ≥0} (hr : 0 < r)
    {t : ℝ} (ht : (r : ℝ) ≤ t) (x : ℝ) (f : H) :
    U t x f = U r x (T (t-(r : ℝ)) f) := by
  have hsum : r+(t-(r : ℝ)).toNNReal = t.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add,Real.coe_toNNReal _ (sub_nonneg.mpr ht),
      Real.coe_toNNReal _ (r.coe_nonneg.trans ht)]
    ring
  change inner ℂ (q t.toNNReal x) f =
    inner ℂ (q (r : ℝ).toNNReal x) (T (t-(r : ℝ)) f)
  rw [Real.toNNReal_coe,← hsum,F.dominatedRieszRow_add R D hNull L hb hρ hNoise hc hk C hDom hr]
  exact (F.l2Operator_selfAdjoint hNull R D L hb hρ hNoise hc hk (t-(r : ℝ)).toNNReal).isSymmetric _ _

include hc hk in
theorem dominatedKernelL2Action_hasDerivAt_fixed_anchor {r : ℝ≥0} (hr : 0 < r)
    {t : ℝ} (ht : (r : ℝ) < t) (x : ℝ) (f : H) :
    HasDerivAt (fun s => U s x f) (U r x ((deriv T (t-(r : ℝ))) f)) t := by
  let L₀ := innerSL ℂ (q r x)
  let ev : (H →L[ℂ] H) →L[ℝ] ℂ :=
    (L₀.comp (ContinuousLinearMap.apply ℂ H f)).restrictScalars ℝ
  have hSub : HasDerivAt (fun s : ℝ => s-(r : ℝ)) 1 t :=
    (hasDerivAt_id t).sub_const (r : ℝ)
  have hOp : HasDerivAt T (deriv T (t-(r : ℝ))) (t-(r : ℝ)) :=
    F.l2Operator_hasDerivAt hNull R D L hb hρ hNoise hc hk (sub_pos.mpr ht)
  have hShift := hOp.scomp_of_eq t hSub rfl
  have h := (ev.hasFDerivAt (x := T (t-(r : ℝ)))).comp_hasDerivAt t hShift
  simp only [one_smul] at h
  change HasDerivAt (fun s : ℝ => inner ℂ (q r x) (T (s-(r : ℝ)) f))
    (inner ℂ (q r x) ((deriv T (t-(r : ℝ))) f)) t at h
  have hEq (g : H) : inner ℂ (q r x) g = U r x g := by
    simp only [dominatedKernelL2Action,Real.toNNReal_coe]
  simp_rw [hEq] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact F.dominatedKernelL2Action_eq_fixed_anchor R D hNull L hb hρ hNoise hc hk C hDom hr hs.le x f

omit [IsFiniteMeasure (scalarSpeedMeasure a b I c k)] in
include hc hk in
/-- Positive-time differentiation commutes with an earlier elapsed-time
factor of the original one-wall speed-L² semigroup. -/
theorem l2Operator_deriv_add_left {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    deriv T (s+t) = T s * deriv T t := by
  have hAdd : HasDerivAt (fun u : ℝ => s+u) 1 t := (hasDerivAt_id t).const_add s
  have hT := F.l2Operator_hasDerivAt hNull R D L hb hρ hNoise hc hk
    (add_pos_of_nonneg_of_pos hs ht)
  have hL := hT.scomp_of_eq t hAdd rfl
  have hR := (F.l2Operator_hasDerivAt hNull R D L hb hρ hNoise hc hk ht).const_mul (T s)
  have hE : (fun u : ℝ => T (s+u)) =ᶠ[𝓝 t] (fun u => T s * T u) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    have he : (s+u).toNNReal = s.toNNReal+u.toNNReal := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (add_nonneg hs hu.le),NNReal.coe_add,
        Real.coe_toNNReal _ hs,Real.coe_toNNReal _ hu.le]
    simp only [he]
    exact F.l2Operator_add hNull R D L hb hρ hNoise hc hk s.toNNReal u.toNNReal
  simp only [one_smul] at hL
  exact hL.unique (hR.congr_of_eventuallyEq hE)

include hc hk in
/-- A fixed earlier operator derivative can be used as the terminal
L² input for the pointwise time jet. -/
theorem dominatedKernelL2Action_time_deriv_eq_shift {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (x : ℝ) (f : H) :
    deriv (fun r => U r x f) t = U (t-s) x ((deriv T s) f) := by
  let r := ((t-s)/2).toNNReal
  have hr : 0 < r := Real.toNNReal_pos.mpr (by positivity)
  have hrR : (r : ℝ) = (t-s)/2 := Real.coe_toNNReal _ (by positivity)
  have hrt : (r : ℝ) < t := by rw [hrR]; linarith
  have hrs : (r : ℝ) ≤ t-s := by rw [hrR]; linarith
  have hN : 0 ≤ t-s-(r : ℝ) := sub_nonneg.mpr hrs
  have hShift := F.l2Operator_deriv_add_left R D hNull L hb hρ hNoise hc hk hN hs
  rw [show t-s-(r : ℝ)+s = t-(r : ℝ) by ring] at hShift
  rw [(F.dominatedKernelL2Action_hasDerivAt_fixed_anchor R D hNull L hb hρ hNoise
    hc hk C hDom hr hrt x f).deriv,hShift,mul_apply_eq_comp,
    F.dominatedKernelL2Action_eq_fixed_anchor R D hNull L hb hρ hNoise
      hc hk C hDom hr hrs x ((deriv T s) f)]

include hc hk in
theorem dominatedKernelL2Action_time_deriv_ae {t : ℝ} (ht : 0 < t) (f : H) :
    (fun x => deriv (fun s => U s x f) t) =ᵐ[ν] (deriv T t) f := by
  let r := (t/2).toNNReal
  have hr : 0 < r := Real.toNNReal_pos.mpr (by positivity)
  have hrR : (r : ℝ) = t/2 := Real.coe_toNNReal _ (by positivity)
  have hrt : (r : ℝ) < t := by rw [hrR]; linarith
  have he : deriv T t = T r * deriv T (t-(r : ℝ)) := by
    have he' := F.l2Operator_deriv_add_left R D hNull L hb hρ hNoise hc hk
      r.coe_nonneg (sub_pos.mpr hrt)
    rwa [show (r : ℝ)+(t-(r : ℝ)) = t by ring] at he'
  filter_upwards [F.dominatedKernelL2Action_ae R D hNull L hb hρ hNoise hc hk C hDom
    (NNReal.coe_pos.mpr hr) ((deriv T (t-(r : ℝ))) f)] with x hx
  rw [(F.dominatedKernelL2Action_hasDerivAt_fixed_anchor R D hNull L hb hρ hNoise hc hk C hDom
    hr hrt x f).deriv,he]
  exact hx

include hc hk in
theorem dominatedKernelL2Action_weak_backward (f : H) {t : ℝ} (ht : 0 < t)
    (j : ℝ → ℝ) (hj : ContDiff ℝ 2 j) (hK : HasCompactSupport j) (hKI : tsupport j ⊆ I) :
    (∫ x, (U t x f).re * scalarDiffusionGenerator a b j x ∂ν) =
      ∫ x, (deriv (fun s => U s x f) t).re * j x ∂ν := by
  obtain ⟨J,Lj,hJ,hLj,hOp⟩ := F.exists_l2Operator_weak_generator hNull R D L hb hρ hNoise hc hk j hj hK hKI
  have h := congrArg Complex.re (hOp f t ht)
  have hU := (F.dominatedKernelL2Action_ae R D hNull L hb hρ hNoise hc hk C hDom ht f).symm.mono
    (fun _ => congrArg Complex.re)
  have hV := (F.dominatedKernelL2Action_time_deriv_ae R D hNull L hb hρ hNoise hc hk C hDom ht f).symm.mono
    (fun _ => congrArg Complex.re)
  rw [realPart_inner_L2_of_real_first J ((deriv T t) f) _ _ hJ hV,
    realPart_inner_L2_of_real_first Lj (T t f) _ _ hLj hU] at h
  simpa only [mul_comm] using h.symm

include hc hk in
/-- Interior backward regularity for every terminal L² input, using the
literal weak generator and spatial continuity of the positive-time action. -/
theorem dominatedKernelL2Action_backward
    (hCont : ∀ t > 0, ∀ f : H, ContinuousOn (fun x => (U t x f).re) I)
    (f : H) {t : ℝ} (ht : 0 < t) :
    let u (x : ℝ) := (U t x f).re
    let w (x : ℝ) := (deriv (fun r => U r x f) t).re
    ContDiffOn ℝ 2 u I ∧ EqOn (scalarDiffusionGenerator a b u) w I := by
  let r := (t/2).toNNReal
  have hr : 0 < r := Real.toNNReal_pos.mpr (by positivity)
  have hrR : (r : ℝ) = t/2 := Real.coe_toNNReal _ (by positivity)
  have hrt : (r : ℝ) < t := by rw [hrR]; linarith
  have hD (x : ℝ) := (F.dominatedKernelL2Action_hasDerivAt_fixed_anchor R D hNull L hb hρ hNoise
    hc hk C hDom hr hrt x f).deriv
  have hW : ContinuousOn (fun x => (deriv (fun s => U s x f) t).re) I := by
    simp_rw [hD]
    exact hCont r (NNReal.coe_pos.mpr hr) ((deriv T (t-(r : ℝ))) f)
  exact contDiffOn_of_weak_scalarGenerator R hc hk (hCont t ht f) hW
    (F.dominatedKernelL2Action_weak_backward R D hNull L hb hρ hNoise hc hk C hDom f ht)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
