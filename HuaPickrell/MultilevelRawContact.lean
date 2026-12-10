module

public import HuaPickrell.MultilevelContactOccupation
import HuaPickrell.MultilevelScalarEndpoints
public import InterlacingDiffusions.Stochastic.RandomInitialTwoLevelPrefixData
public import InterlacingDiffusions.Stochastic.C12CompactJoinedPrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualTraceData
import Mathlib.Tactic

/-! Contact occupation in the actual pre-killing two-level equations of
arXiv:1703.01813v3, §6.1. The raw lower wall has its original unreflected
equation, and the upper pushes retain their physical contact supports. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators ProbabilityTheory
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.LinearTraceOccupation
open LaguerreGeneral.Internal

namespace HuaPickrell.Multilevel

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {ℱ : Filtration Time m}
  {B : (ι ⊕ Fin (n + 1)) → Time → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {Z : Time → Ω → (ι → ℝ) × (Fin (n+1) → ℝ)}
  {pL pU : Time → Ω → ι → ℝ} {τ : Ω → WithTop Time}
  (A : TwoLevelInteriorPrefixData P ℱ
    (fun i => B (.inl i)) (fun i => hB (.inl i)) (fun i => hBa (.inl i)) (fun i => hind (.inl i))
    (fun k => B (.inr k)) (fun k => hB (.inr k)) (fun k => hBa (.inr k)) (fun k => hind (.inr k))
    a b I c w Z pL pU τ)

local notation "J" => ι ⊕ Fin (n + 1)

def rawEquations (j : ℕ) (k : J) :
    ReflectedPrefixEquation P (B k) (hB k) ℱ (hBa k) (hind k) sigma
      (Sum.elim (fun _ => b) (fun _ x => deriv a x - b x) k)
      (Sum.elim (A.lowerWall j) (fun k => (A.lowerEquation j k).selfLower) k)
      (Sum.elim (A.upperWall j) (fun k => (A.lowerEquation j k).selfUpper) k)
      (A.clock j) :=
  match k with
  | .inl i => A.upperEquation j i
  | .inr k => (A.lowerEquation j k).toReflectedSelf

variable [Fintype ι]
  (hcross : ∀ i k : ι ⊕ Fin (n + 1), i ≠ k → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B k t ω - B k s ω) P)
  (hjoint : ∀ i k : ι ⊕ Fin (n + 1), i ≠ k → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω, B k t ω-B k s ω))
      inferInstance) (ℱ s) P)

include hcross hjoint in
/-- Keep both physical rows on the same compact clock. The lower row is
unreflected, so its two auxiliary push measures are zero. -/
def rawTraceData (j : ℕ) : Data (ι := J) m P :=
  Data.of_reflectedPrefixes (rawEquations A j) hcross hjoint

theorem rawTraceData_readout (j : ℕ) (q : Ω → Time)
    (hq : ∀ᵐ ω ∂P, q ω ≤ A.clock j ω) :
    let D : Data (ι := J) m P := rawTraceData A hcross hjoint j
    ∀ᵐ ω ∂P, ∀ t ≤ q ω, ∀ k,
      let x := Sum.elim (Z t ω).1 (Z t ω).2 k
      D.X t ω k = x ∧
      D.K t ω k = sigma x ∧
      D.a t ω k = Sum.elim (fun _ => b) (fun _ x => deriv a x - b x) k x := by
  intro D
  filter_upwards [hq, A.upper_eq, A.lower_eq,
    Data.of_reflectedPrefixes_eq_of_le (rawEquations A j) hcross hjoint q hq]
    with ω hqω hX hY hEq t ht k
  have hh := hEq t ht k
  cases k with
  | inl i =>
      change _ = (A.upperEquation j i).path t ω ∧
        _ = sigma ((A.upperEquation j i).path t ω) ∧
        _ = b ((A.upperEquation j i).path t ω) at hh
      rwa [(hX j t (ht.trans hqω) i).1] at hh
  | inr i =>
      change _ = (A.lowerEquation j i).path t ω ∧
        _ = sigma ((A.lowerEquation j i).path t ω) ∧
        _ = deriv a ((A.lowerEquation j i).path t ω) - b ((A.lowerEquation j i).path t ω) at hh
      rwa [hY j t (ht.trans hqω) i] at hh

private theorem rawPush_support (j : ℕ) (q : Ω → Time) (i : ι) (k : Fin (n+1))
    (lower : Bool)
    (hw : (if lower then w.lower i else w.upper i) = some k)
    (hq : ∀ᵐ ω ∂P, q ω ≤ A.clock j ω) :
    let D : Data (ι := J) m P := rawTraceData A hcross hjoint j
    ∀ᵐ ω ∂P,
      (∀ᵐ t ∂((if lower then D.kL else D.kU) (.inl i) ω).measure.restrict (Icc 0 (q ω)),
        D.X t ω (.inl i) = D.X t ω (.inr k)) ∧
      (∀ᵐ t ∂((if lower then D.kU else D.kL) (.inl i) ω).measure.restrict (Icc 0 (q ω)),
        D.X t ω (.inl i) ≠ D.X t ω (.inr k)) := by
  intro D
  filter_upwards [hq, rawTraceData_readout A hcross hjoint j q hq,
    A.lower_strict, A.contact_lower, A.contact_upper]
    with ω hqω hx hstrict hL hU
  have hsub : Icc (0 : Time) (q ω) ⊆ Iic (A.clock j ω) := fun _ ht => ht.2.trans hqω
  have hCL := (hL j i).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hCU := (hU j i).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  cases lower
  · simp only [Bool.false_eq_true, ite_false] at hw
    refine ⟨?_, ?_⟩
    · change ∀ᵐ t ∂((A.upperEquation j i).upperPush ω).measure.restrict (Icc 0 (q ω)), _
      filter_upwards [hCU, ae_restrict_mem measurableSet_Icc] with t ht hmem
      obtain ⟨k', hk', ht⟩ := ht
      have he : k = k' := Option.some.inj (hw.symm.trans hk')
      have hXi : D.X t ω (.inl i) = (Z t ω).1 i := (hx t hmem.2 (.inl i)).1
      have hYk : D.X t ω (.inr k) = (Z t ω).2 k := (hx t hmem.2 (.inr k)).1
      rw [hXi, hYk, he]
      exact ht
    · change ∀ᵐ t ∂((A.upperEquation j i).lowerPush ω).measure.restrict (Icc 0 (q ω)), _
      filter_upwards [hCL, ae_restrict_mem measurableSet_Icc] with t ht hmem
      obtain ⟨k', hk', ht⟩ := ht
      have hlt := hstrict j t (hmem.2.trans hqω) (w.ordered i k' k hk' hw)
      have hXi : D.X t ω (.inl i) = (Z t ω).1 i := (hx t hmem.2 (.inl i)).1
      have hYk : D.X t ω (.inr k) = (Z t ω).2 k := (hx t hmem.2 (.inr k)).1
      rw [hXi, hYk, ht]
      exact hlt.ne
  · simp only [ite_true] at hw
    refine ⟨?_, ?_⟩
    · change ∀ᵐ t ∂((A.upperEquation j i).lowerPush ω).measure.restrict (Icc 0 (q ω)), _
      filter_upwards [hCL, ae_restrict_mem measurableSet_Icc] with t ht hmem
      obtain ⟨k', hk', ht⟩ := ht
      have he : k = k' := Option.some.inj (hw.symm.trans hk')
      have hXi : D.X t ω (.inl i) = (Z t ω).1 i := (hx t hmem.2 (.inl i)).1
      have hYk : D.X t ω (.inr k) = (Z t ω).2 k := (hx t hmem.2 (.inr k)).1
      rw [hXi, hYk, he]
      exact ht
    · change ∀ᵐ t ∂((A.upperEquation j i).upperPush ω).measure.restrict (Icc 0 (q ω)), _
      filter_upwards [hCU, ae_restrict_mem measurableSet_Icc] with t ht hmem
      obtain ⟨k', hk', ht⟩ := ht
      have hlt := hstrict j t (hmem.2.trans hqω) (w.ordered i k k' hw hk')
      have hXi : D.X t ω (.inl i) = (Z t ω).1 i := (hx t hmem.2 (.inl i)).1
      have hYk : D.X t ω (.inr k) = (Z t ω).2 k := (hx t hmem.2 (.inr k)).1
      rw [hXi, hYk, ht]
      exact hlt.ne'

variable [DecidableEq ι]

/-- The gap on an incident raw compact wall is nonnegative and every
contributing regulator other than the selected push gives no mass to its
zero set. Strict ordering excludes contact with the other moving wall. -/
theorem rawTraceData_contact (j : ℕ) (q : Ω → Time) (i : ι) (k : Fin (n+1))
    (lower : Bool)
    (hw : (if lower then w.lower i else w.upper i) = some k)
    (hq : ∀ᵐ ω ∂P, q ω ≤ A.clock j ω) :
    let D : Data (ι := J) m P := rawTraceData A hcross hjoint j
    let v : J → ℝ := orientedGapCoefficients lower (.inl i) (.inr k)
    (∀ᵐ ω ∂P, ∀ t ≤ q ω, 0 ≤ trace v 0 (D.X t ω)) ∧
      HasIsolatedContact D v 0 q (.inl i) lower := by
  intro D v
  constructor
  · filter_upwards [hq, A.incidence, rawTraceData_readout A hcross hjoint j q hq]
      with ω hqω hI hx t ht
    have h := hI j t (ht.trans hqω)
    rw [show v = orientedGapCoefficients lower (.inl i) (.inr k) by rfl,
      orientedGapCoefficients_trace, (hx t ht (.inl i)).1, (hx t ht (.inr k)).1]
    cases lower
    · exact sub_nonneg.mpr (h.2 i k hw)
    · exact sub_nonneg.mpr (h.1 i k hw)
  · apply hasIsolatedContact_of_unreflected_wall
    filter_upwards [rawPush_support A hcross hjoint j q i k lower hw hq] with ω h
    refine ⟨?_, ?_, h⟩
    · change ((A.lowerEquation j k).toReflectedSelf.lowerPush ω).measure.restrict _ = 0
      simp [UnreflectedPrefixEquation.toReflectedSelf_lowerPush, StieltjesFunction.measure_zero]
    · change ((A.lowerEquation j k).toReflectedSelf.upperPush ω).measure.restrict _ = 0
      simp [UnreflectedPrefixEquation.toReflectedSelf_upperPush, StieltjesFunction.measure_zero]


/-- The oriented gap and its bracket agree with the literal physical readout
through the raw compact cutoff. Both original drivers contribute. -/
theorem rawTraceData_gap_and_bracket (j : ℕ) (q : Ω → Time)
    (hq : ∀ᵐ ω ∂P, q ω ≤ A.clock j ω)
    (i : ι) (k : Fin (n+1)) (lower : Bool) :
    let D : Data (ι := J) m P := rawTraceData A hcross hjoint j
    let v : J → ℝ := orientedGapCoefficients lower (.inl i) (.inr k)
    ∀ᵐ ω ∂P, ∀ t ≤ q ω,
      trace v 0 (D.X t ω) =
        (if lower then (Z t ω).1 i - (Z t ω).2 k else (Z t ω).2 k - (Z t ω).1 i) ∧
      quadratic v (D.K t ω) = 2 * a ((Z t ω).1 i) + 2 * a ((Z t ω).2 k) := by
  intro D v
  filter_upwards [rawTraceData_readout A hcross hjoint j q hq] with ω hx t ht
  have hi : D.X t ω (.inl i) = (Z t ω).1 i := (hx t ht (.inl i)).1
  have hk : D.X t ω (.inr k) = (Z t ω).2 k := (hx t ht (.inr k)).1
  have hK : D.K t ω = fun l => sigma (D.X t ω l) := funext fun l =>
    (hx t ht l).2.1.trans (congrArg sigma (hx t ht l).1.symm)
  constructor
  · change trace (orientedGapCoefficients lower (Sum.inl i : J) (.inr k)) 0 (D.X t ω) = _
    rw [orientedGapCoefficients_trace, hi, hk]
  · change quadratic (orientedGapCoefficients lower (Sum.inl i : J) (.inr k)) (D.K t ω) = _
    rw [hK, orientedGapCoefficients_hp_quadratic lower (Sum.inl i : J) (Sum.inr k : J)
      Sum.inl_ne_inr (D.X t ω), hi, hk]
    rfl

omit [DecidableEq ι] in
/-- On the raw compact clock the selected regulator is the original
physical push from the upper reflected equation. -/
theorem rawTraceData_ae_selected_push_eq (j : ℕ) (q : Ω → Time)
    (hq : ∀ᵐ ω ∂P, q ω ≤ A.clock j ω) (i : ι) (lower : Bool) :
    let D : Data (ι := J) m P := rawTraceData A hcross hjoint j
    (fun ω => ((if lower then D.kL else D.kU) (.inl i) ω) (q ω)) =ᵐ[P]
      (fun ω => if lower then pL (q ω) ω i else pU (q ω) ω i) := by
  intro D
  filter_upwards [A.upper_eq, hq] with ω hx hqω
  have hE := hx j (q ω) hqω i
  cases lower
  · change (A.upperEquation j i).upperPush ω (q ω) = _
    exact hE.2.2
  · change (A.upperEquation j i).lowerPush ω (q ω) = _
    exact hE.2.1

/-- The raw compact trace spends zero Lebesgue time at the incident
face. Its smooth occupation limit recovers twice the selected original
push. The compact chart bounds and the actual adapted regulators supply
the required stochastic localization. -/
theorem rawTraceData_occupation_and_push (j : ℕ) (q : Ω → Time) (i : ι) (k : Fin (n+1))
    (lower : Bool)
    (hw : (if lower then w.lower i else w.upper i) = some k)
    (hq : ∀ᵐ ω ∂P, q ω ≤ A.clock j ω)
    (hstop : IsStoppingTime ℱ (fun ω => (q ω : WithTop Time)))
    (T : Time) (hT : ∀ ω, q ω ≤ T)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hb : Continuous b) :
    let D : Data (ι := J) m P := rawTraceData A hcross hjoint j
    let v : J → ℝ := orientedGapCoefficients lower (.inl i) (.inr k)
    (∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (q ω : ℝ)),
      trace v 0 (D.X r.toNNReal ω) ≠ 0) ∧
      TendstoInMeasure P (contactOccupationApprox D v 0 q) atTop
        (fun ω => 2 * ((if lower then D.kL else D.kU) (.inl i) ω) (q ω)) := by
  intro D v
  let S := Icc (A.chart.lower j) (A.chart.upper j)
  have hS : IsCompact S := isCompact_Icc
  have ha' : Continuous (deriv a) := by
    rw [show deriv a = fun x : ℝ => 2 * x from funext fun x =>
      (diffusion_hasDerivAt x).deriv]
    fun_prop
  have hs : Continuous sigma := by
    unfold sigma a
    fun_prop
  obtain ⟨KN, hKN⟩ := hS.exists_bound_of_continuousOn hs.continuousOn
  obtain ⟨R, hR⟩ := hS.exists_bound_of_continuousOn (continuous_id : Continuous (id : ℝ → ℝ)).continuousOn
  obtain ⟨M₁, hM₁⟩ := hS.exists_bound_of_continuousOn hb.continuousOn
  obtain ⟨M₂, hM₂⟩ := hS.exists_bound_of_continuousOn (ha'.sub hb).continuousOn
  let M : ℝ≥0 := (max M₁ M₂).toNNReal
  let qvar : Time → Ω → ℝ := fun t ω => ∑ l, |v l| *
    ((D.kL l ω t - D.kL l ω 0) + (D.kU l ω t - D.kU l ω 0))
  have hrng : ∀ᵐ ω ∂P, ∀ t ≤ q ω, ∀ l : J, Sum.elim (Z t ω).1 (Z t ω).2 l ∈ S := by
    filter_upwards [hq, A.upper_range, A.lower_range] with ω hqω hU hL t ht l
    cases l with
    | inl u => exact hU j t (ht.trans hqω) u
    | inr u => exact hL j t (ht.trans hqω) u
  have hx := rawTraceData_readout A hcross hjoint j q hq
  have hKb : ∀ᵐ ω ∂P, ∀ t ≤ q ω, ∀ l, ‖D.K t ω l‖ ≤ (KN.toNNReal : ℝ) := by
    filter_upwards [hx, hrng] with ω hxω hrngω t ht l
    rw [(hxω t ht l).2.1]
    exact (hKN _ (hrngω t ht l)).trans (Real.le_coe_toNNReal KN)
  have hRb : ∀ᵐ ω ∂P, ∀ t ≤ q ω, |trace v 0 (D.X t ω)| ≤
      ((2 * R.toNNReal : ℝ≥0) : ℝ) := by
    filter_upwards [hx, hrng] with ω hxω hrngω t ht
    have hbX (l : J) : |D.X t ω l| ≤ (R.toNNReal : ℝ) := by
      rw [(hxω t ht l).1]
      have hr := hR _ (hrngω t ht l)
      simp only [id_eq, Real.norm_eq_abs] at hr
      exact hr.trans (Real.le_coe_toNNReal R)
    rw [show v = orientedGapCoefficients lower (.inl i) (.inr k) by rfl,
      orientedGapCoefficients_trace]
    push_cast
    have hb' := add_le_add (hbX (.inl i)) (hbX (.inr k))
    rw [← two_mul] at hb'
    cases lower <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · have htri := abs_sub_le (D.X t ω (.inr k)) 0 (D.X t ω (.inl i))
      simp only [sub_zero, zero_sub, abs_neg] at htri
      rw [add_comm |D.X t ω (.inr k)| |D.X t ω (.inl i)|] at htri
      exact htri.trans hb'
    · have htri := abs_sub_le (D.X t ω (.inl i)) 0 (D.X t ω (.inr k))
      rw [sub_zero, zero_sub, abs_neg] at htri
      exact htri.trans hb'
  have haB : ∀ᵐ ω ∂P, ∀ t ≤ q ω, ∀ l, |D.a t ω l| ≤ (M : ℝ) := by
    filter_upwards [hx, hrng] with ω hxω hrngω t ht l
    have hr := hrngω t ht l
    rw [(hxω t ht l).2.2]
    cases l with
    | inl u =>
      change |b ((Z t ω).1 u)| ≤ (M : ℝ)
      have h := hM₁ _ hr
      rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_left _ _).trans (Real.le_coe_toNNReal _))
    | inr u =>
      change |deriv a ((Z t ω).2 u) - b ((Z t ω).2 u)| ≤ (M : ℝ)
      have h := hM₂ _ hr
      rw [Real.norm_eq_abs, Pi.sub_apply] at h
      exact h.trans ((le_max_right _ _).trans (Real.le_coe_toNNReal _))
  have hD : ∀ᵐ ω ∂P, ∀ t ≤ q ω,
      (∑ l, ∫ r in Ioc (0 : ℝ) (t : ℝ), |v l * D.a r.toNNReal ω l|) ≤
        ((∑ l, ‖v l‖₊ * M * T : ℝ≥0) : ℝ) := by
    filter_upwards [haB, ae_all_iff.mpr D.ha] with ω haBω hInt t ht
    push_cast
    apply Finset.sum_le_sum
    intro l _
    have hi := ((hInt l 0 (t : ℝ)).1.const_mul (v l)).abs
    have hm := setIntegral_mono_on hi
      (integrableOn_const (measure_Ioc_lt_top.ne)) measurableSet_Ioc
      (fun r hr => show |v l * D.a r.toNNReal ω l| ≤ |v l| * (M : ℝ) from by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (haBω r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht) l)
          (abs_nonneg _))
    have hm' : (∫ r in Ioc (0 : ℝ) (t : ℝ), |v l * D.a r.toNNReal ω l|) ≤
        |v l| * (M : ℝ) * (t : ℝ) := by
      simpa only [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
        sub_zero, ENNReal.toReal_ofReal t.coe_nonneg, smul_eq_mul, mul_comm (t : ℝ)] using hm
    simpa only [Real.norm_eq_abs] using hm'.trans (mul_le_mul_of_nonneg_left
      (NNReal.coe_le_coe.mpr (ht.trans (hT ω))) (mul_nonneg (abs_nonneg _) M.coe_nonneg))
  have hpLa (l : J) : StronglyAdapted ℱ (fun t ω => D.kL l ω t) := by
    cases l with
    | inl u => exact A.upper_lowerPush_adapted j u
    | inr u => exact fun _ => stronglyMeasurable_const
  have hpUa (l : J) : StronglyAdapted ℱ (fun t ω => D.kU l ω t) := by
    cases l with
    | inl u => exact A.upper_upperPush_adapted j u
    | inr u => exact fun _ => stronglyMeasurable_const
  have hqvara : StronglyAdapted ℱ qvar := by
    intro t
    exact Finset.stronglyMeasurable_fun_sum _ fun l _ =>
      (((hpLa l t).sub ((hpLa l 0).mono (ℱ.mono bot_le))).add
        ((hpUa l t).sub ((hpUa l 0).mono (ℱ.mono bot_le)))).const_mul _
  have hqvarc : ∀ᵐ ω ∂P, Continuous (fun t => qvar t ω) := by
    filter_upwards [ae_all_iff.mpr D.hkL, ae_all_iff.mpr D.hkU] with ω hL hU
    exact continuous_finsetSum _ fun l _ => continuous_const.mul
      (((hL l).sub continuous_const).add ((hU l).sub continuous_const))
  have hqvar0 : ∀ᵐ ω ∂P, qvar 0 ω ≤ 0 := Eventually.of_forall (fun _ => by simp [qvar])
  have hneq : (Sum.inl i : J) ≠ .inr k := Sum.inl_ne_inr
  have hpos : ∀ᵐ ω ∂P, ∀ t ≤ q ω, trace v 0 (D.X t ω) = 0 → 0 < quadratic v (D.K t ω) := by
    filter_upwards [hx] with ω hxω t ht _
    rw [show D.K t ω = fun l => sigma (D.X t ω l) from funext fun l =>
      (hxω t ht l).2.1.trans (congrArg sigma (hxω t ht l).1.symm)]
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4)
      (orientedGapCoefficients_hp_quadratic_ge_four lower
        (Sum.inl i : J) (Sum.inr k : J) hneq (D.X t ω))
  obtain ⟨hNonneg, hContact⟩ := rawTraceData_contact A hcross hjoint j q i k lower hw hq
  have hzero := D.ae_trace_ne_zero_of_finiteVariation hNull v 0 q hstop T hT
    (fun _ => KN.toNNReal) (2 * R.toNNReal) (∑ l, ‖v l‖₊ * M * T)
    hKb hRb hD qvar hqvara hqvarc hqvar0 (Eventually.of_forall fun _ _ _ => le_rfl) hpos
  exact ⟨hzero, contactOccupationApprox_tendsto_twice_push D v 0 T q hstop
    (Eventually.of_forall hT) hNonneg hzero (.inl i) lower
    (orientedGapCoefficients_own lower (Sum.inl i : J) (Sum.inr k : J) hneq) hContact⟩

/-- Literal bracket occupation of the two physical coordinates at a raw
moving wall. The bracket density is the sum of the two HP Brownian variances. -/
def rawContactOccupation (Z : Time → Ω → (ι → ℝ) × (Fin (n + 1) → ℝ))
    (q : Ω → Time) (i : ι) (k : Fin (n+1)) (m : ℕ) : Ω → ℝ :=
  curvatureIntegral (fun t ω => (Z t ω).1 i - (Z t ω).2 k)
    (fun t ω => 2 * a ((Z t ω).1 i) + 2 * a ((Z t ω).2 k)) q (1 / (m+1 : ℝ))

private theorem rawContactOccupation_ae_eq (j : ℕ) (q : Ω → Time)
    (hq : ∀ᵐ ω ∂P, q ω ≤ A.clock j ω)
    (i : ι) (k : Fin (n+1)) (lower : Bool) (r : ℕ) :
    let D : Data (ι := J) m P := rawTraceData A hcross hjoint j
    contactOccupationApprox D (orientedGapCoefficients lower (.inl i) (.inr k)) 0 q r =ᵐ[P]
      rawContactOccupation Z q i k r := by
  intro D
  filter_upwards [rawTraceData_gap_and_bracket A hcross hjoint j q hq i k lower] with ω hx
  unfold contactOccupationApprox rawContactOccupation curvatureIntegral
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  dsimp only
  have ht : r.toNNReal ≤ q ω := Real.toNNReal_le_iff_le_coe.mpr hr.2
  rw [(hx r.toNNReal ht).1, (hx r.toNNReal ht).2]
  cases lower
  · simp only [Bool.false_eq_true, ite_false, softAbsoluteCurvature, ← neg_sub
      ((Z r.toNNReal ω).1 i) ((Z r.toNNReal ω).2 k), neg_sq]
  · rfl

include hcross hjoint in
/-- The physical occupation approximation at a bounded raw prefix is
almost surely measurable on the original probability space. -/
theorem rawContactOccupation_aestronglyMeasurable (j : ℕ) (q : Ω → Time)
    (hq : ∀ᵐ ω ∂P, q ω ≤ A.clock j ω)
    (hstop : IsStoppingTime ℱ (fun ω => (q ω : WithTop Time)))
    (i : ι) (k : Fin (n+1)) (r : ℕ) :
    AEStronglyMeasurable (rawContactOccupation Z q i k r) P := by
  let D : Data (ι := J) m P := rawTraceData A hcross hjoint j
  let v : J → ℝ := orientedGapCoefficients true (.inl i) (.inr k)
  have h : AEStronglyMeasurable (contactOccupationApprox D v 0 q r) P :=
    D.curvatureIntegral_aestronglyMeasurable v 0 q hstop (1 / (r+1 : ℝ)) (by positivity)
  exact h.congr (rawContactOccupation_ae_eq A hcross hjoint j q hq i k true r)

include hcross hjoint in
/-- At any bounded stopping prefix lying inside a raw compact stage, the
literal bracket-weighted occupation of each incident moving wall converges
in probability to twice its original upper-row push. -/
theorem rawContactOccupation_tendsto_twice_push (j : ℕ) (q : Ω → Time)
    (i : ι) (k : Fin (n+1)) (lower : Bool)
    (hw : (if lower then w.lower i else w.upper i) = some k)
    (hq : ∀ᵐ ω ∂P, q ω ≤ A.clock j ω)
    (hstop : IsStoppingTime ℱ (fun ω => (q ω : WithTop Time)))
    (T : Time) (hT : ∀ ω, q ω ≤ T)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hb : Continuous b) :
    TendstoInMeasure P (rawContactOccupation Z q i k) atTop
      (fun ω => 2 * (if lower then pL (q ω) ω i else pU (q ω) ω i)) := by
  have h := (rawTraceData_occupation_and_push A hcross hjoint j q i k lower hw hq hstop T hT hNull hb).2
  exact h.congr (rawContactOccupation_ae_eq A hcross hjoint j q hq i k lower)
    ((rawTraceData_ae_selected_push_eq A hcross hjoint j q hq i lower).mono
      (fun _ he => congrArg (2 * ·) he))

end HuaPickrell.Multilevel
