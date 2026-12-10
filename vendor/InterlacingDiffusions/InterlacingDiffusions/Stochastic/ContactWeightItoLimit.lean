module

public import InterlacingDiffusions.Stochastic.ContinuousLocalItoWeightedMesh
public import InterlacingDiffusions.Stochastic.LinearTraceOccupationMeasure
public import LaguerreEvolution.Internal.RealL2DominatedConvergence

/-! For a trace whose zero set has zero time measure, continuous weights
concentrating on contact remove the stochastic integral. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
open MatrixBougerol.CanonicalItoLeftSum (tendstoInMeasure_of_agreement_events)
open MatrixBougerol.CanonicalItoTimeShift (continuousLocalIto_eq_bounded_terminal)
open MatrixBougerol.ContinuousLocalItoLocality (continuousLocalIto_prefix_locality)

namespace InterlacingDiffusions.Stochastic

/-- Smooth bounded weights converging to the indicator of exact contact. -/
def contactWeight (n : ℕ) (x : ℝ) : ℝ :=
  (1 / ((n:ℝ)+1)) * softAbsoluteCurvature (1 / ((n:ℝ)+1)) x

theorem continuous_contactWeight (n : ℕ) : Continuous (contactWeight n) :=
  continuous_const.mul (LinearTraceOccupation.continuous_curvature _ (by positivity))

theorem contactWeight_nonneg_le_one (n : ℕ) (x : ℝ) :
    0 ≤ contactWeight n x ∧ contactWeight n x ≤ 1 :=
  LinearTraceOccupation.scaled_curvature_bound _ x (by positivity)

theorem contactWeight_tendsto (x : ℝ) :
    Tendsto (fun n => contactWeight n x) atTop (𝓝 (if x = 0 then 1 else 0)) :=
  LinearTraceOccupation.scaled_curvature_tendsto x

section Ito

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}
  (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
  (hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
  (D K : ℝ≥0 → Ω → ℝ)
  (hDa : StronglyAdapted ℱ D) (hKa : StronglyAdapted ℱ K)
  (hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω))
  (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))

local notation "W" => fun (n : ℕ) (t : ℝ≥0) (ω : Ω) => contactWeight n (D t ω) * K t ω

include hDa hKa in
theorem adapted_contactWeight_mul (n : ℕ) : StronglyAdapted ℱ (W n) :=
  fun t => ((continuous_contactWeight n).comp_stronglyMeasurable (hDa t)).mul (hKa t)

omit [IsProbabilityMeasure P] in
include hDc hKc in
theorem ae_continuous_contactWeight_mul (n : ℕ) :
    ∀ᵐ ω ∂P, Continuous (fun t => W n t ω) := by
  filter_upwards [hDc,hKc] with ω hD hK
  exact ((continuous_contactWeight n).comp hD).mul hK

local notation "J" => fun (n : ℕ) =>
  continuousLocalIto hB ℱ hBa hind (W n) (adapted_contactWeight_mul ℱ D K hDa hKa n)
    (ae_continuous_contactWeight_mul D K hDc hKc n)

include hDa hKa hDc hKc in
private theorem contactWeight_localIto_tendsto_zero_bounded (C T : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ))
    (hNoContact : ∀ᵐ z : ℝ × Ω ∂volume.prod P, z.1 ∈ Ioc (0 : ℝ) (T : ℝ) →
      D z.1.toNNReal z.2 ≠ 0) :
    TendstoInMeasure P (fun n => J n T) atTop 0 := by
  have hb (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, ‖W n t ω‖ ≤ (C : ℝ) := hKb.mono fun ω h t => by
    change ‖contactWeight n (D t ω) * K t ω‖ ≤ (C : ℝ)
    rw [norm_mul,Real.norm_of_nonneg (contactWeight_nonneg_le_one n _).1]
    exact (mul_le_mul (contactWeight_nonneg_le_one n _).2 (h t) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  let F (n : ℕ) := horizonIntegrand (W n) T
  let H (n : ℕ) := continuousAdaptedInput ℱ (W n) (adapted_contactWeight_mul ℱ D K hDa hKa n)
    (ae_continuous_contactWeight_mul D K hDc hKc n) C T (hb n)
  have hF (n : ℕ) : MemLp (F n) 2 (volume.prod P) :=
    horizonIntegrand_memLp_two ℱ _ (adapted_contactWeight_mul ℱ D K hDa hKa n)
      (ae_continuous_contactWeight_mul D K hDc hKc n) C T (hb n)
  have hdom (n : ℕ) : ∀ᵐ z ∂volume.prod P,
      ‖F n z‖ ≤ ‖(itoTimeWindow T).indicator (fun _ => (C : ℝ)) z‖ := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume) (ν := P)).ae (hb n)] with z hz
    by_cases hT : z ∈ itoTimeWindow T
    · simpa only [F,horizonIntegrand,indicator_of_mem hT,Real.norm_of_nonneg C.coe_nonneg] using hz z.1.toNNReal
    · simp only [F,horizonIntegrand,indicator_of_notMem hT,le_rfl]
  have hlim : ∀ᵐ z : ℝ × Ω ∂volume.prod P, Tendsto (fun n => F n z) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hNoContact] with z hz
    by_cases hT : z ∈ itoTimeWindow T
    · have h := (contactWeight_tendsto (D z.1.toNNReal z.2)).mul_const (K z.1.toNNReal z.2)
      simpa only [F,horizonIntegrand,indicator_of_mem hT,ite_eq_right (hz hT),zero_mul] using h
    · simpa only [F,horizonIntegrand,indicator_of_notMem hT] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  obtain ⟨hzero,hconv⟩ := realL2_dominated_limit F 0
    ((itoTimeWindow T).indicator (fun _ => (C : ℝ))) hF (horizonBound_memLp_two T C) hdom hlim
  have hH (n : ℕ) : (hF n).toLp (F n) = (H n).val := by
    apply Lp.ext
    exact ((hF n).coeFn_toLp).trans
      (continuousAdaptedInput_coeFn ℱ _ (adapted_contactWeight_mul ℱ D K hDa hKa n)
        (ae_continuous_contactWeight_mul D K hDc hKc n) C T (hb n)).symm
  have h0 : hzero.toLp 0 = 0 := by
    apply Lp.ext
    exact hzero.coeFn_toLp.trans (Lp.coeFn_zero _ _ _).symm
  simp only [hH,h0] at hconv
  have hHlim : Tendsto H atTop (𝓝 0) := tendsto_subtype_rng.mpr hconv
  have hI := itoTerminalIsometry_tendsto hB.toIsPreBrownianReal ℱ hBa hind atTop H 0 hHlim
  have hP := tendstoInMeasure_of_tendsto_Lp hI
  rw [map_zero] at hP
  apply TendstoInMeasure.congr (fun n => ?_) (Lp.coeFn_zero _ _ _) hP
  exact (continuousLocalIto_eq_bounded_terminal hB ℱ hBa hind _ _ _ C (hb n) T).symm

include hDa hKa hDc hKc in
/-- A trace with zero Lebesgue contact time contributes no stochastic
integral in the cutoff limit, for any continuous adapted coefficient. -/
theorem contactWeight_localIto_tendsto_zero (T : ℝ≥0)
    (hNoContact : ∀ᵐ z : ℝ × Ω ∂volume.prod P, z.1 ∈ Ioc (0 : ℝ) (T : ℝ) →
      D z.1.toNNReal z.2 ≠ 0) :
    TendstoInMeasure P (fun n => J n T) atTop 0 := by
  let Kb (r : ℕ) (t : ℝ≥0) (ω : Ω) := realAmplitudeClip r (K t ω)
  have hKba (r : ℕ) : StronglyAdapted ℱ (Kb r) := fun t =>
    (realAmplitudeClip_continuous r).comp_stronglyMeasurable (hKa t)
  have hKbc (r : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => Kb r t ω) :=
    hKc.mono fun _ h => (realAmplitudeClip_continuous r).comp h
  let Wb (r n : ℕ) (t : ℝ≥0) (ω : Ω) := contactWeight n (D t ω) * Kb r t ω
  let hbA (r n : ℕ) := adapted_contactWeight_mul ℱ D (Kb r) hDa (hKba r) n
  let hbC (r n : ℕ) := ae_continuous_contactWeight_mul D (Kb r) hDc (hKbc r) n
  let Jb (r n : ℕ) := continuousLocalIto hB ℱ hBa hind (Wb r n) (hbA r n) (hbC r n)
  let E (r : ℕ) := {ω | ∀ n, J n T ω = Jb r n T ω}
  have hM (n : ℕ) : Measurable (J n T) :=
    (((continuousLocalIto_spec hB ℱ hBa hind _ _ _).1 T).mono (ℱ.le T)).measurable
  have hMr (r n : ℕ) : Measurable (Jb r n T) :=
    (((continuousLocalIto_spec hB ℱ hBa hind _ _ _).1 T).mono (ℱ.le T)).measurable
  have hEm (r : ℕ) : MeasurableSet (E r) := by
    simpa only [E,ofPred_forall] using MeasurableSet.iInter
      fun n => measurableSet_eq_fun (hM n) (hMr r n)
  have hLoc (r n : ℕ) := continuousLocalIto_prefix_locality hB ℱ hBa hind (W n) (Wb r n)
    (adapted_contactWeight_mul ℱ D K hDa hKa n) (hbA r n)
    (ae_continuous_contactWeight_mul D K hDc hKc n) (hbC r n)
  have hevent : ∀ᵐ ω ∂P, ∀ᶠ r in atTop, ω ∈ E r := by
    filter_upwards [hKc,ae_all_iff.mpr (fun r => ae_all_iff.mpr (hLoc r))] with ω hc hl
    obtain ⟨d,hd⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hc.continuousOn
    refine eventually_atTop.2 ⟨⌈d⌉₊,fun r hr n => (hl r n) T (fun t ht => ?_) T le_rfl⟩
    have he : K t ω = Kb r t ω := (realAmplitudeClip_eq_of_bound r _
      ((hd t ⟨bot_le,ht⟩).trans ((Nat.le_ceil d).trans (by exact_mod_cast hr)))).symm
    exact congrArg (fun x => contactWeight n (D t ω) * x) he
  exact tendstoInMeasure_of_agreement_events _ _ _ _ E hEm hevent
    (fun _ _ h => ⟨rfl,h⟩) fun r => contactWeight_localIto_tendsto_zero_bounded hB ℱ hBa hind
      D (Kb r) hDa (hKba r) hDc (hKbc r) r T
      (Eventually.of_forall fun ω t => realAmplitudeClip_bound r (K t ω)) hNoContact

end Ito

end InterlacingDiffusions.Stochastic
