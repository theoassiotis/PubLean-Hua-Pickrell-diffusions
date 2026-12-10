module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualOwnTraceGeometry
public import InterlacingDiffusions.Stochastic.LinearTraceOccupationUncappedVariation

/-! Zero time spent on an actual finite mixed moving contact, before any
earlier bounded stopping time. The localization retains the physical
lower push and requires no moment bound on the stage regulators. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2350000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.FiniteMixedEqualRawPrefixData

open LinearTraceOccupation

variable {Ω : Type*} {m : MeasurableSpace Ω} {n : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
  {B : (Fin (n+1) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} (E : ScalarTwoRegularExtension a b l u)
  {Z : ℝ≥0 → Ω → (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)}
  {pL pU : ℝ≥0 → Ω → Fin (n+1) → ℝ} {κ : ℕ → Ω → ℝ≥0} {τ : Ω → WithTop ℝ≥0}
  (C : FiniteMixedEqualRawPrefixData P ℱ B hB hBa hind a b E.dualDrift l u Z pL pU κ τ)

local notation "J" => Fin (n+1) ⊕ Fin (n+1)

/-- Only the two coordinates of the chosen gap contribute. -/
theorem abs_ownCoefficients (lower : Bool) (i j : Fin (n+1)) (k : J) :
    |ownCoefficients lower i j k| = (if k = Sum.inl i then 1 else 0) + (if k = Sum.inr j then 1 else 0) := by
  cases k with
  | inl p => by_cases h : p = i <;> cases lower <;> simp [ownCoefficients,differenceCoefficients,Pi.single_apply,h,eq_comm] <;> split <;> simp
  | inr p => by_cases h : p = j <;> cases lower <;> simp [ownCoefficients,differenceCoefficients,Pi.single_apply,h,eq_comm] <;> split <;> simp

private theorem sum_ownCoefficients_mul (lower : Bool) (i j : Fin (n+1)) (f : J → ℝ) :
    (∑ k, |ownCoefficients lower i j k| * f k) = f (.inl i) + f (.inr j) := by
  simp [abs_ownCoefficients,add_mul,Finset.sum_add_distrib,ite_mul]

variable
  (hcross : ∀ i k : Fin (n+1) ⊕ Fin (n+1), i ≠ k → ∀ s t, s ≤ t → IndepFun
    (fun ω => B i t ω-B i s ω) (fun ω => B k t ω-B k s ω) P)
  (hjoint : ∀ i k : Fin (n+1) ⊕ Fin (n+1), i ≠ k → ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B k t ω-B k s ω)) inferInstance) (ℱ s) P)

include E C hcross hjoint in
/-- Nondegenerate contact has zero actual elapsed Lebesgue time on any
bounded raw joint prefix. No compact separation from other walls and no
uniform moment estimate for a regulator are needed here. -/
theorem ae_ownTrace_ne_zero
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (k : ℕ) (T : ℝ≥0) (q : Ω → ℝ≥0)
    (hStop : IsStoppingTime ℱ (fun ω => (q ω : WithTop ℝ≥0)))
    (hq : ∀ ω, q ω ≤ min T (κ k ω)) (lower : Bool) (i j : Fin (n+1)) :
    let D := C.traceData hcross hjoint k T
    ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (q ω : ℝ)),
      trace (ownCoefficients lower i j) 0 (D.X r.toNNReal ω) ≠ 0 := by
  intro D
  let c := ownCoefficients lower i j
  let S := C.equation k T
  let V (t : ℝ≥0) (ω : Ω) := (S (.inl i)).lowerPush ω t + (S (.inl i)).upperPush ω t +
    ((S (.inr j)).lowerPush ω t-(S (.inr j)).upperPush ω t)
  have hVa : StronglyAdapted ℱ V :=
    ((C.upper_lowerPush_adapted k T i).add (C.upper_upperPush_adapted k T i)).add (S (.inr j)).regulator_adapted
  have hVc : ∀ᵐ ω ∂P, Continuous (fun t => V t ω) := by
    filter_upwards [(S (.inl i)).continuous_lower,(S (.inl i)).continuous_upper,
      (S (.inr j)).continuous_lower,(S (.inr j)).continuous_upper] with ω h₁ h₂ h₃ h₄
    exact (h₁.add h₂).add (h₃.sub h₄)
  have hV₀ : ∀ᵐ ω ∂P, V 0 ω ≤ 0 := by
    filter_upwards [(S (.inl i)).lower_zero,(S (.inl i)).upper_zero,
      (S (.inr j)).lower_zero,(S (.inr j)).upper_zero] with ω h₁ h₂ h₃ h₄
    simp only [V,h₁,h₂,h₃,h₄,add_zero,sub_zero,le_refl]
  have hV : ∀ᵐ ω ∂P, ∀ t ≤ q ω, (∑ p, |c p| * ((D.kL p ω t-D.kL p ω 0)+
      (D.kU p ω t-D.kU p ω 0))) ≤ V t ω := by
    filter_upwards [C.lower_inactive,(S (.inl i)).lower_zero,(S (.inl i)).upper_zero,
      (S (.inr j)).lower_zero,(S (.inr j)).upper_zero] with ω hIn h₁ h₂ h₃ h₄ t ht
    have hr : (S (.inr j)).upperPush ω t = 0 := (hIn k T t (ht.trans (hq ω)) j).1
    change (∑ p, |ownCoefficients lower i j p| * (((S p).lowerPush ω t-(S p).lowerPush ω 0)+
      ((S p).upperPush ω t-(S p).upperPush ω 0))) ≤ V t ω
    rw [sum_ownCoefficients_mul]
    simp only [V,h₁,h₂,h₃,h₄,hr,sub_zero,add_zero,le_refl]
  have hσ : ContinuousOn (fun z => Real.sqrt (2*a z)) (Icc l u) := by
    have he : ContinuousOn (fun z => (2 : ℝ)*E.diffusion z) (Icc l u) :=
      continuousOn_const.mul (E.regular.diffusion.continuousOn.mono (subset_univ _))
    refine (Real.continuous_sqrt.comp_continuousOn he).congr (fun z hz => ?_)
    change Real.sqrt (2*a z) = Real.sqrt (2*E.diffusion z)
    rw [E.diffusion_eq hz]
  have hb : ContinuousOn b (Icc l u) :=
    (E.regular.drift.mono (subset_univ _)).congr (fun z hz => (E.drift_eq hz).symm)
  have hd : ContinuousOn E.dualDrift (Icc l u) := E.regular.dual.drift.mono (subset_univ _)
  obtain ⟨Mσ,hMσ⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ
  obtain ⟨Mb,hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  obtain ⟨Md,hMd⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  let M : ℝ≥0 := (max Mb Md).toNNReal
  have hCoeff := C.traceData_eq_through hcross hjoint k T q (Eventually.of_forall hq)
  have hGap := C.traceData_ownGap_quadratic hcross hjoint E k T q (Eventually.of_forall hq) lower i j
  have hRange : ∀ᵐ ω ∂P, ∀ t ≤ q ω, ∀ p : J, Sum.elim (Z t ω).1 (Z t ω).2 p ∈ Icc l u := by
    filter_upwards [C.geometry] with ω hg t ht p
    have h := hg k t (ht.trans ((hq ω).trans (min_le_right _ _)))
    cases p with
    | inl i => exact h.2.1 i
    | inr i => exact Ico_subset_Icc_self (h.2.2.1 i)
  refine D.ae_trace_ne_zero_of_finiteVariation hNull c 0 q hStop T
    (fun ω => (hq ω).trans (min_le_left _ _)) (fun _ => Mσ.toNNReal) (u-l).toNNReal
    (2*M*T) ?_ ?_ ?_ V hVa hVc hV₀ hV ?_
  · filter_upwards [hCoeff,hRange] with ω he hx t ht p
    rw [(he t ht p).2.1]
    exact (hMσ _ (hx t ht p)).trans (Real.le_coe_toNNReal _)
  · filter_upwards [hGap,hRange] with ω he hx t ht
    rw [(he t ht).1]
    have hXi : (Z t ω).1 i ∈ Icc l u := hx t ht (.inl i)
    have hYj : (Z t ω).2 j ∈ Icc l u := hx t ht (.inr j)
    apply le_trans _ (Real.le_coe_toNNReal (u-l))
    cases lower <;> simp only [ownGap,Bool.false_eq_true,ite_false,ite_true] <;>
      apply abs_le.mpr <;> constructor <;> linarith [hXi.1,hXi.2,hYj.1,hYj.2]
  · filter_upwards [hCoeff,hRange] with ω he hx t ht
    have hA (s : ℝ≥0) (hs : s ≤ t) (p : J) : |D.a s ω p| ≤ (M : ℝ) := by
      rw [(he s (hs.trans ht) p).2.2]
      cases p with
      | inl p => exact ((hMb _ (hx s (hs.trans ht) (.inl p))).trans (le_max_left _ _)).trans (Real.le_coe_toNNReal _)
      | inr p => exact ((hMd _ (hx s (hs.trans ht) (.inr p))).trans (le_max_right _ _)).trans (Real.le_coe_toNNReal _)
    have hOne (p : J) : (∫ r in Ioc (0 : ℝ) (t : ℝ), |D.a r.toNNReal ω p|) ≤ (M : ℝ)*(T : ℝ) := by
      have hh := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) (t : ℝ))
        measure_Ioc_lt_top (C := (M : ℝ)) (f := fun r => |D.a r.toNNReal ω p|) (fun r hr => by
          simpa only [Real.norm_eq_abs,abs_abs] using hA r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2) p)
      rw [Real.volume_real_Ioc_of_le t.coe_nonneg,sub_zero] at hh
      exact (le_abs_self _).trans <| hh.trans <|
        mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (ht.trans ((hq ω).trans (min_le_left _ _)))) M.coe_nonneg
    simp only [abs_mul,integral_const_mul]
    change (∑ p, |ownCoefficients lower i j p| * _) ≤ _
    rw [sum_ownCoefficients_mul]
    push_cast
    linarith [hOne (.inl i),hOne (.inr j)]
  · filter_upwards [hGap,hRange] with ω he hx t ht _
    rw [(he t ht).2]
    have ha (z : ℝ) (hz : z ∈ Icc l u) : 0 < a z :=
      E.diffusion_eq hz ▸ E.regular.positive z (mem_univ z)
    linarith [ha ((Z t ω).1 i) (hx t ht (.inl i)),ha ((Z t ω).2 j) (hx t ht (.inr j))]

end InterlacingDiffusions.Stochastic.FiniteMixedEqualRawPrefixData
