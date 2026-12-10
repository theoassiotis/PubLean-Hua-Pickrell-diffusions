module

public import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartClock

/-! Fixed-time position readouts suffice to recover the actual history
event of staying in a chart from the initial time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

/-- The event of surviving a chart from time zero through a strictly positive
cut has a representative in the typed positive-time history. The readout
need only be correct almost surely at each fixed time. A uniform positive
margin on a countable dense set recovers the closed initial prefix. -/
theorem exists_entranceHistory_event_ae_eq_chart_survival_of_fixedTime
    {Ω A E : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) (Z : ℝ≥0 → Ω → A) (F : Ω → C(ℝ≥0,E))
    (decode : A → E) (hDecode : Measurable decode)
    (sensor : C(E,ℝ)) (T : ℝ≥0) (s : PositiveTime) (hs : s.val < T)
    (hRead : ∀ r : PositiveTime, r.val ≤ s.val →
      ∀ᵐ ω ∂μ, decode (Z r.val ω) = F ω r.val) :
    ∃ D : Set Ω, MeasurableSet[entranceHistorySpace Z s.val] D ∧
      D =ᵐ[μ] {ω | s.val < continuousChartExit sensor T (F ω)} := by
  obtain ⟨K,hKSub,hKCount,hDense⟩ := (IsSeparable.of_separableSpace
    (Ioc (0 : ℝ≥0) s.val)).exists_countable_dense_subset
  let : Countable K := hKCount.to_subtype
  have hs0 : (0 : ℝ≥0) < s.val := s.property
  have hClosure : Icc (0 : ℝ≥0) s.val ⊆ closure K := by
    rw [← closure_Ioc (ne_of_lt hs0)]
    exact closure_minimal hDense isClosed_closure
  let D : Set Ω := ⋃ q : {q : ℚ // 0 < q}, ⋂ r : K,
    {ω | (q.val : ℝ) ≤ sensor (decode (Z r.val ω))}
  have hD : MeasurableSet[entranceHistorySpace Z s.val] D := by
    rw [entranceHistorySpace_eq_comap]
    apply MeasurableSet.iUnion
    intro q
    apply MeasurableSet.iInter
    intro r
    let t : Ioc (0 : ℝ≥0) s.val := ⟨r.val,hKSub r.property⟩
    let hist (ω : Ω) (t : Ioc (0 : ℝ≥0) s.val) := Z t.val ω
    have hZ : Measurable[MeasurableSpace.comap hist inferInstance] (Z r.val) :=
      (measurable_pi_apply t).comp (@comap_measurable _ _ inferInstance hist)
    exact measurableSet_le measurable_const (sensor.continuous.measurable.comp (hDecode.comp hZ))
  refine ⟨D,hD,?_⟩
  have hEq (r : K) : ∀ᵐ ω ∂μ, decode (Z r.val ω) = F ω r.val :=
    hRead ⟨r.val,(hKSub r.property).1⟩ (hKSub r.property).2
  filter_upwards [ae_all_iff.mpr hEq] with ω hω
  apply propext
  rw [continuousChartExit_survives_iff sensor hs]
  constructor
  · intro hm
    obtain ⟨q,hq⟩ := mem_iUnion.mp hm
    have hq' (r : K) : (q.val : ℝ) ≤ sensor (F ω r.val) := by
      have h := mem_iInter.mp hq r
      change (q.val : ℝ) ≤ sensor (decode (Z r.val ω)) at h
      rwa [hω r] at h
    have hqpos : (0 : ℝ) < (q.val : ℝ) := by exact_mod_cast q.property
    have hSet : IsClosed {t : ℝ≥0 | (q.val : ℝ) ≤ sensor (F ω t)} :=
      isClosed_le continuous_const (sensor.continuous.comp (F ω).continuous)
    have hKle : K ⊆ {t : ℝ≥0 | (q.val : ℝ) ≤ sensor (F ω t)} :=
      fun r hr => hq' ⟨r,hr⟩
    intro r hr
    exact hqpos.trans_le (closure_minimal hKle hSet (hClosure ⟨zero_le,hr⟩))
  · intro hp
    obtain ⟨t,ht,hmin⟩ := (isCompact_Icc : IsCompact (Icc 0 s.val)).exists_isMinOn
      ⟨0,le_rfl,zero_le⟩ (sensor.continuous.comp (F ω).continuous).continuousOn
    obtain ⟨q,hq,hqt⟩ := exists_rat_btwn (hp t ht.2)
    refine mem_iUnion.mpr ⟨⟨q,by exact_mod_cast hq⟩,mem_iInter.mpr fun r => ?_⟩
    change (q : ℝ) ≤ sensor (decode (Z r.val ω))
    rw [hω r]
    exact hqt.le.trans ((isMinOn_iff.mp hmin) r.val (Ioc_subset_Icc_self (hKSub r.property)))

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
