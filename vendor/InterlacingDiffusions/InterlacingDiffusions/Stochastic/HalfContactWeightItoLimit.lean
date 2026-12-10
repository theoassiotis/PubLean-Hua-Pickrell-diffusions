module

public import InterlacingDiffusions.Stochastic.ContactWeightItoLimit
public import InterlacingDiffusions.Stochastic.LinearTraceOccupationFubini
public import InterlacingDiffusions.Analysis.DoobL2Continuous
public import MatrixBougerol.ContinuousPredictableL2
public import Mathlib.Probability.Process.Stopping

/-! Bounded continuous contact weights remove the actual stochastic integral,
including at bounded stopping times. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousPredictableL2
open MatrixBougerol.ContinuousLocalItoLocality (continuousLocalIto_prefix_locality)
open MatrixBougerol.CanonicalItoLeftSum (tendstoInMeasure_of_agreement_events)

namespace InterlacingDiffusions.Stochastic

section Sampling
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Terminal square-mean convergence controls every sample before a fixed
horizon. The sample itself need not be a stopping time. -/
theorem martingale_sample_tendstoInMeasure_of_terminal_sq
    (ℱ : Filtration ℝ≥0 mΩ) (M : ℕ → ℝ≥0 → Ω → ℝ)
    (hM : ∀ n, Martingale (M n) ℱ P)
    (h2 : ∀ n t, MemLp (M n t) 2 P)
    (hc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => M n t ω))
    (T : ℝ≥0) (ρ : Ω → ℝ≥0) (hρ : ∀ᵐ ω ∂P, ρ ω ≤ T)
    (hlim : Tendsto (fun n => ∫ ω, (M n T ω)^2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => M n (ρ ω) ω) atTop 0 := by
  choose V hVm hV2 hV0 hVbound hVsq using fun n =>
    exists_L2_maximal_dominator ℱ (M n) (hM n) (h2 n) (hc n) T
  let v (n : ℕ) := (hV2 n).toLp (V n)
  have heq (n : ℕ) : ‖v n‖^2 = ∫ ω, (V n ω)^2 ∂P := by
    rw [realL2_norm_sq_integral]
    exact integral_congr_ae ((hV2 n).coeFn_toLp.mono fun _ h => congrArg (fun x : ℝ => x^2) h)
  have hs : Tendsto (fun n => ‖v n‖^2) atTop (𝓝 0) :=
    squeeze_zero (g := fun n => 4 * ∫ ω, (M n T ω)^2 ∂P)
      (fun n => sq_nonneg _) (fun n => by rw [heq]; exact hVsq n)
      (by simpa using hlim.const_mul 4)
  have hn : Tendsto (fun n => ‖v n‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hs
  have hv : TendstoInMeasure P (fun n => (v n : Ω → ℝ)) atTop 0 :=
    (tendstoInMeasure_of_tendsto_Lp (tendsto_zero_iff_norm_tendsto_zero.mpr hn)).congr
      (fun _ => Filter.EventuallyEq.rfl) (Lp.coeFn_zero _ _ _)
  have hv' : TendstoInMeasure P V atTop 0 :=
    hv.congr (fun n => (hV2 n).coeFn_toLp) Filter.EventuallyEq.rfl
  rw [tendstoInMeasure_iff_dist] at hv' ⊢
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hv' ε hε)
    (fun _ => zero_le) (fun n => ?_)
  apply measure_mono_ae
  filter_upwards [hρ,hVbound n] with ω hρω hb
  simp only [Pi.zero_apply,dist_zero_right,Real.norm_eq_abs]
  intro h
  exact h.trans ((hb (ρ ω) hρω).trans (le_abs_self _))
end Sampling

section Weights
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}
  (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
  (hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
  (w : ℕ → ℝ → ℝ) (hw : ∀ n, Continuous (w n))
  (D K : ℝ≥0 → Ω → ℝ)
  (hDa : StronglyAdapted ℱ D) (hKa : StronglyAdapted ℱ K)
  (hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω))
  (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))

include hw hDa hKa in
theorem adapted_continuousWeight_mul (n : ℕ) :
    StronglyAdapted ℱ (fun t ω => w n (D t ω) * K t ω) :=
  fun t => ((hw n).comp_stronglyMeasurable (hDa t)).mul (hKa t)

omit [IsProbabilityMeasure P] in
include hw hDc hKc in
theorem ae_continuous_continuousWeight_mul (n : ℕ) :
    ∀ᵐ ω ∂P, Continuous (fun t => w n (D t ω) * K t ω) := by
  filter_upwards [hDc,hKc] with ω hd hk
  exact ((hw n).comp hd).mul hk

local notation "W" => fun (n : ℕ) (t : ℝ≥0) (ω : Ω) => w n (D t ω) * K t ω
local notation "hWa" => adapted_continuousWeight_mul ℱ w hw D K hDa hKa
local notation "hWc" => ae_continuous_continuousWeight_mul w hw D K hDc hKc
local notation "J" => fun n => continuousLocalIto hB ℱ hBa hind (W n) (hWa n) (hWc n)

include hDa hKa hDc hKc in
/-- Bounded weights and a bounded coefficient: dominated convergence of the
actual energy yields convergence at every sample before the horizon. -/
theorem continuousWeight_localIto_sample_tendsto_zero_bounded
    (M C T : ℝ≥0) (hwb : ∀ n x, ‖w n x‖ ≤ (M : ℝ))
    (hwl : ∀ x > 0, Tendsto (fun n => w n x) atTop (𝓝 0))
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ))
    (hPositive : ∀ᵐ z : ℝ × Ω ∂volume.prod P,
      z.1 ∈ Ioc (0 : ℝ) (T : ℝ) → 0 < D z.1.toNNReal z.2)
    (ρ : Ω → ℝ≥0) (hρ : ∀ᵐ ω ∂P, ρ ω ≤ T) :
    TendstoInMeasure P (fun n ω => J n (ρ ω) ω) atTop 0 := by
  have hb (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, ‖W n t ω‖ ≤ ((M*C : ℝ≥0) : ℝ) :=
    hKb.mono fun ω h t => by
      rw [norm_mul]
      exact mul_le_mul (hwb n _) (h t) (norm_nonneg _) M.coe_nonneg
  have hF (n : ℕ) (S : ℝ≥0) : MemLp (horizonIntegrand (W n) S) 2 (volume.prod P) :=
    horizonIntegrand_memLp_two ℱ _ (hWa n) (hWc n) (M*C) S (hb n)
  have hM (n : ℕ) : Martingale (J n) ℱ P :=
    continuousLocalIto_martingale_of_memLp hB ℱ hBa hind _ _ _ (hF n)
  have h2 (n : ℕ) (t : ℝ≥0) : MemLp (J n t) 2 P :=
    continuousLocalIto_memLp_of_memLp hB ℱ hBa hind _ _ _ t (hF n t)
  have hc (n : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => J n t ω) :=
    (continuousLocalIto_spec hB ℱ hBa hind _ _ _).2.1
  apply martingale_sample_tendstoInMeasure_of_terminal_sq ℱ J hM h2 hc T ρ hρ
  have hE (n : ℕ) : (∫ ω, (J n T ω)^2 ∂P) =
      ∫ z, (horizonIntegrand (W n) T z)^2 ∂volume.prod P :=
    continuousLocalIto_energy_of_memLp hB ℱ hBa hind _ _ _ T (hF n T)
  simp_rw [hE]
  let g : ℝ × Ω → ℝ := (itoTimeWindow T).indicator (fun _ => (((M*C : ℝ≥0) : ℝ))^2)
  have hgi : Integrable g (volume.prod P) :=
    (integrable_indicator_iff (itoTimeWindow_measurable T)).2
      (integrableOn_const (itoTimeWindow_measure_ne_top T))
  have hd (n : ℕ) : ∀ᵐ z ∂volume.prod P,
      ‖(horizonIntegrand (W n) T z)^2‖ ≤ g z := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume) (ν := P)).ae (hb n)] with z hz
    by_cases ht : z ∈ itoTimeWindow T
    · simp only [g,horizonIntegrand,indicator_of_mem ht,norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hz _) 2
    · simp only [g,horizonIntegrand,indicator_of_notMem ht,zero_pow (by decide : 2 ≠ 0),norm_zero,le_rfl]
  have hl : ∀ᵐ z : ℝ × Ω ∂volume.prod P,
      Tendsto (fun n => (horizonIntegrand (W n) T z)^2) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hPositive] with z hz
    by_cases ht : z ∈ itoTimeWindow T
    · simpa only [horizonIntegrand,indicator_of_mem ht,zero_mul,zero_pow (by decide : 2 ≠ 0)] using
        ((hwl _ (hz ht)).mul_const (K z.1.toNNReal z.2)).pow 2
    · simp only [horizonIntegrand,indicator_of_notMem ht,zero_pow (by decide : 2 ≠ 0)]
      exact tendsto_const_nhds
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (F := fun n z => (horizonIntegrand (W n) T z)^2) (f := fun _ => (0 : ℝ)) g
    (fun n => (hF n T).aestronglyMeasurable.pow 2) hgi hd hl

include hDa hKa hDc hKc in
/-- The coefficient needs no moment bound: localize its actual continuous paths. -/
theorem continuousWeight_localIto_sample_tendsto_zero
    (M T : ℝ≥0) (hwb : ∀ n x, ‖w n x‖ ≤ (M : ℝ))
    (hwl : ∀ x > 0, Tendsto (fun n => w n x) atTop (𝓝 0))
    (hPositive : ∀ᵐ z : ℝ × Ω ∂volume.prod P,
      z.1 ∈ Ioc (0 : ℝ) (T : ℝ) → 0 < D z.1.toNNReal z.2)
    (ρ : Ω → ℝ≥0) (hρm : Measurable ρ) (hρ : ∀ᵐ ω ∂P, ρ ω ≤ T) :
    TendstoInMeasure P (fun n ω => J n (ρ ω) ω) atTop 0 := by
  let Kb (r : ℕ) (t : ℝ≥0) (ω : Ω) := realAmplitudeClip r (K t ω)
  have hKba (r : ℕ) : StronglyAdapted ℱ (Kb r) := fun t =>
    (realAmplitudeClip_continuous r).comp_stronglyMeasurable (hKa t)
  have hKbc (r : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => Kb r t ω) :=
    hKc.mono fun _ h => (realAmplitudeClip_continuous r).comp h
  let Wb (r n : ℕ) (t : ℝ≥0) (ω : Ω) := w n (D t ω) * Kb r t ω
  let hbA (r n : ℕ) := adapted_continuousWeight_mul ℱ w hw D (Kb r) hDa (hKba r) n
  let hbC (r n : ℕ) := ae_continuous_continuousWeight_mul w hw D (Kb r) hDc (hKbc r) n
  let Jb (r n : ℕ) := continuousLocalIto hB ℱ hBa hind (Wb r n) (hbA r n) (hbC r n)
  have hMod (A : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ A)
      (hc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω)) :
      ∃ f : Ω → ℝ, Measurable f ∧ ∀ᵐ ω ∂P, f ω = A (ρ ω) ω := by
    obtain ⟨V,hVc,hVm,hVe⟩ := LinearTraceOccupation.exists_joint_measurable_continuous_modification
      A (fun t => (ha t).mono (ℱ.le t)) hc
    exact ⟨fun ω => V (ρ ω) ω, (hVm.comp_measurable (hρm.prodMk measurable_id)).measurable,
      hVe.mono fun ω h => h (ρ ω)⟩
  choose f hfm hfe using fun n => hMod (J n)
    (continuousLocalIto_spec hB ℱ hBa hind _ _ _).1
    (continuousLocalIto_spec hB ℱ hBa hind _ _ _).2.1
  choose fb hfbm hfbe using fun r n => hMod (Jb r n)
    (continuousLocalIto_spec hB ℱ hBa hind _ _ _).1
    (continuousLocalIto_spec hB ℱ hBa hind _ _ _).2.1
  let E (r : ℕ) := {ω | ∀ n, f n ω = fb r n ω}
  have hEm (r : ℕ) : MeasurableSet (E r) := by
    simpa only [E,ofPred_forall] using MeasurableSet.iInter
      fun n => measurableSet_eq_fun (hfm n) (hfbm r n)
  have hLoc (r n : ℕ) := continuousLocalIto_prefix_locality hB ℱ hBa hind (W n) (Wb r n)
    (hWa n) (hbA r n) (hWc n) (hbC r n)
  have hevent : ∀ᵐ ω ∂P, ∀ᶠ r in atTop, ω ∈ E r := by
    filter_upwards [hKc,hρ,ae_all_iff.mpr hfe,
      ae_all_iff.mpr (fun r => ae_all_iff.mpr (hfbe r)),
      ae_all_iff.mpr (fun r => ae_all_iff.mpr (hLoc r))] with ω hc hr hf hfb hl
    obtain ⟨d,hd⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hc.continuousOn
    refine eventually_atTop.2 ⟨⌈d⌉₊,fun r hrn n => ?_⟩
    rw [hf n,hfb r n]
    apply (hl r n) T (fun t ht => ?_) (ρ ω) hr
    have he : K t ω = Kb r t ω := (realAmplitudeClip_eq_of_bound r _
      ((hd t ⟨bot_le,ht⟩).trans ((Nat.le_ceil d).trans (by exact_mod_cast hrn)))).symm
    exact congrArg (fun x => w n (D t ω) * x) he
  have hfb (r : ℕ) : TendstoInMeasure P (fb r) atTop 0 := by
    apply TendstoInMeasure.congr (fun n => (show fb r n =ᵐ[P] (fun ω => Jb r n (ρ ω) ω) from hfbe r n).symm) Filter.EventuallyEq.rfl
    exact continuousWeight_localIto_sample_tendsto_zero_bounded hB ℱ hBa hind w hw D (Kb r)
      hDa (hKba r) hDc (hKbc r) M r T hwb hwl
      (Eventually.of_forall fun ω t => realAmplitudeClip_bound r (K t ω)) hPositive ρ hρ
  have hf : TendstoInMeasure P f atTop 0 :=
    tendstoInMeasure_of_agreement_events _ _ _ _ E hEm hevent (fun _ _ h => ⟨rfl,h⟩) hfb
  exact hf.congr hfe Filter.EventuallyEq.rfl

include hDa hKa hDc hKc in
/-- Zero occupation and nonnegativity are needed only on the actual stopped
window. All integrals are the original continuous canonical integrals. -/
theorem continuousWeight_localIto_stopped_tendsto_zero
    (M T : ℝ≥0) (hwb : ∀ n x, ‖w n x‖ ≤ (M : ℝ))
    (hwl : ∀ x > 0, Tendsto (fun n => w n x) atTop (𝓝 0))
    (ρ : Ω → ℝ≥0) (hρm : Measurable ρ)
    (hρstop : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (hρ : ∀ᵐ ω ∂P, ρ ω ≤ T)
    (hNonneg : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, 0 ≤ D t ω)
    (hNoContact : ∀ᵐ z : ℝ × Ω ∂volume.prod P,
      z.1 ∈ Ioc (0 : ℝ) (T : ℝ) → z.1.toNNReal ≤ ρ z.2 → D z.1.toNNReal z.2 ≠ 0) :
    TendstoInMeasure P (fun n ω => J n (ρ ω) ω) atTop 0 := by
  let E (t : ℝ≥0) (ω : Ω) := |D t ω| + ((t : ℝ) - ((min t (ρ ω) : ℝ≥0) : ℝ))
  have hclock : StronglyAdapted ℱ (fun t ω => ((min t (ρ ω) : ℝ≥0) : ℝ)) := by
    have ha : StronglyAdapted ℱ (fun (t : ℝ≥0) (_ : Ω) => (t : ℝ)) := fun _ => stronglyMeasurable_const
    have h := ha.stoppedProcess (fun _ => NNReal.continuous_coe) hρstop
    intro t
    convert h t using 1
    ext ω
    simp only [stoppedProcess,← WithTop.coe_min,WithTop.untopA,WithTop.untopD_coe]
  have hEa : StronglyAdapted ℱ E := fun t =>
    ((continuous_abs.comp_stronglyMeasurable (hDa t)).add
      (stronglyMeasurable_const.sub (hclock t)))
  have hEc : ∀ᵐ ω ∂P, Continuous (fun t => E t ω) := hDc.mono fun ω hc =>
    hc.abs.add (NNReal.continuous_coe.sub
      (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))
  have hPositive : ∀ᵐ z : ℝ × Ω ∂volume.prod P,
      z.1 ∈ Ioc (0 : ℝ) (T : ℝ) → 0 < E z.1.toNNReal z.2 := by
    filter_upwards [hNoContact,
      (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := P)).ae hNonneg] with z hz hn
    intro ht
    by_cases hs : z.1.toNNReal ≤ ρ z.2
    · have hp : 0 < D z.1.toNNReal z.2 := lt_of_le_of_ne (hn _ hs) (Ne.symm (hz ht hs))
      simpa only [E,min_eq_left hs,sub_self,add_zero,abs_of_pos hp] using hp
    · have hl : ((ρ z.2 : ℝ≥0) : ℝ) < (z.1.toNNReal : ℝ) := by exact_mod_cast lt_of_not_ge hs
      dsimp only [E]
      rw [min_eq_right (le_of_lt (lt_of_not_ge hs))]
      linarith [abs_nonneg (D z.1.toNNReal z.2)]
  have hconv := continuousWeight_localIto_sample_tendsto_zero hB ℱ hBa hind w hw E K
    hEa hKa hEc hKc M T hwb hwl hPositive ρ hρm hρ
  have hLoc (n : ℕ) := continuousLocalIto_prefix_locality hB ℱ hBa hind
    (W n) (fun t ω => w n (E t ω) * K t ω) (hWa n)
    (adapted_continuousWeight_mul ℱ w hw E K hEa hKa n) (hWc n)
    (ae_continuous_continuousWeight_mul w hw E K hEc hKc n)
  apply TendstoInMeasure.congr (fun n => ?_) Filter.EventuallyEq.rfl hconv
  filter_upwards [hLoc n,hNonneg] with ω hl hn
  symm
  apply hl (ρ ω) (fun t ht => ?_) (ρ ω) le_rfl
  have he : E t ω = D t ω := by
    simp only [E,min_eq_left ht,sub_self,add_zero,abs_of_nonneg (hn t ht)]
  rw [he]
end Weights
end InterlacingDiffusions.Stochastic
