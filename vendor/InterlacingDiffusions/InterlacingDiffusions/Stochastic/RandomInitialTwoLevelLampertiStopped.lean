module

public import InterlacingDiffusions.Stochastic.RandomInitialTwoLevelLampertiPrefix

/-! Exact stopped consequences of the actual two-level unit-noise equations. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic.TwoLevelLampertiStageData

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {n : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {Z : ℝ≥0 → Ω → (ι → ℝ) × (Fin (n+1) → ℝ)}
  {pL pU : ℝ≥0 → Ω → ι → ℝ}
  {C : TwoLevelPhysicalPrefixData P ℱ XB hXB hXBa hindX YB hYB hYBa hindY a b I c w Z pL pU}
  (D : TwoLevelLampertiStageData C)

local notation "J" => (ι ⊕ Fin (n+1))
local notation "κ" => C.clock
local notation "B" => Sum.elim XB YB

theorem path_progressive : IsStronglyProgressive ℱ D.path :=
  D.path_adapted.isStronglyProgressive_of_continuous D.path_continuous

theorem drift_progressive : IsStronglyProgressive ℱ D.drift :=
  D.drift_adapted.isStronglyProgressive_of_continuous D.drift_continuous

omit [Fintype ι] in
theorem lower_progressive (i : J) : IsStronglyProgressive ℱ (fun t ω => D.lowerPush i ω t) :=
  (D.lower_adapted i).isStronglyProgressive_of_continuous (D.lower_continuous i)

omit [Fintype ι] in
theorem upper_progressive (i : J) : IsStronglyProgressive ℱ (fun t ω => D.upperPush i ω t) :=
  (D.upper_adapted i).isStronglyProgressive_of_continuous (D.upper_continuous i)

variable {ρ : Ω → ℝ≥0}

omit [Fintype ι] in
theorem stopped_path_continuous :
    ∀ ω, Continuous (fun t => D.path (min t (ρ ω)) ω) :=
  fun ω => (D.path_continuous ω).comp (continuous_id.min continuous_const)

omit [Fintype ι] in
theorem stopped_regulator_adapted (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0))) (i : J) :
    StronglyAdapted ℱ (fun t ω => D.lowerPush i ω (min t (ρ ω))-D.upperPush i ω (min t (ρ ω))) := by
  have hAdapt (f : ℝ≥0 → Ω → ℝ) (hf : StronglyAdapted ℱ f)
      (hc : ∀ ω, Continuous (fun t => f t ω)) :
      StronglyAdapted ℱ (fun t ω => f (min t (ρ ω)) ω) := by
    have hEq : stoppedProcess f (fun ω => (ρ ω : WithTop ℝ≥0)) =
        (fun t ω => f (min t (ρ ω)) ω) := by
      funext t ω
      simp only [stoppedProcess,← WithTop.coe_min,WithTop.untopA,WithTop.untopD_coe]
    rw [← hEq]
    exact hf.stoppedProcess hc hρ
  exact (hAdapt _ (D.lower_adapted i) (D.lower_continuous i)).sub
    (hAdapt _ (D.upper_adapted i) (D.upper_continuous i))

omit [Fintype ι] in
theorem drift_integrableOn (i : J) (ω : Ω) :
    IntegrableOn (fun r : ℝ => D.drift r.toNNReal ω i) (Ioc 0 (ρ ω : ℝ)) volume := by
  have hc : Continuous (fun r : ℝ => D.drift r.toNNReal ω i) :=
    ((continuous_apply i).comp (D.drift_continuous ω)).comp continuous_real_toNNReal
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

omit [Fintype ι] in
theorem stopped_equation (hCut : ∀ᵐ ω ∂P, ρ ω ≤ κ ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i,
      D.path t ω i-D.path 0 ω i-(∫ r in Ioc (0 : ℝ) (t : ℝ), D.drift r.toNNReal ω i)-
        (D.lowerPush i ω t-D.upperPush i ω t)=B i t ω-B i 0 ω := by
  filter_upwards [D.equation,hCut] with ω he hc t ht
  exact he t (ht.trans hc)

/-- Keep a fixed physical lower bound on the Lamperti slope when removing
the auxiliary compact-stage cutoff. The bound need not hold in the rest
of that stage's chart. -/
theorem physical_push_increment_le_of_slope_bound
    (R : ScalarDiffusionRegularOn a b I) (hCut : ∀ᵐ ω ∂P, ρ ω ≤ κ ω)
    (m₀ : ℝ) (hSlope : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i, m₀ ≤ scalarLampertiSlope a ((Z t ω).1 i)) :
    ∀ᵐ ω ∂P, ∀ s t, s ≤ t → t ≤ ρ ω → ∀ i,
      m₀*(pL t ω i-pL s ω i) ≤ D.lowerPush (.inl i) ω t-D.lowerPush (.inl i) ω s ∧
      m₀*(pU t ω i-pU s ω i) ≤ D.upperPush (.inl i) ω t-D.upperPush (.inl i) ω s := by
  filter_upwards [D.physical_push,C.upper_eq,C.upper_range,ae_all_iff.mpr fun i =>
    (C.upperEquation i).continuous_path,hCut,hSlope] with ω hPush heq hRange hc hCut hSlope s t hst ht i
  have htκ := ht.trans hCut
  have hsκ := hst.trans htκ
  have hPhysicalC : ContinuousOn (fun r => (Z r ω).1 i) (Icc 0 t) :=
    (hc i).continuousOn.congr fun r hr => (heq r (hr.2.trans htκ) i).1.symm
  have hSlopeC : ContinuousOn (fun r => scalarLampertiSlope a ((Z r ω).1 i)) (Icc 0 t) :=
    R.lampertiSlope_contDiffOn.continuousOn.comp hPhysicalC
      (fun r hr => C.inside (hRange r (hr.2.trans htκ) i))
  have compare (k : StieltjesFunction ℝ≥0) := stieltjesPrimitive_increment_ge_of_weight_lower k
    hst hSlopeC (fun r hr => hSlope r (hr.2.trans ht) i)
  constructor
  · rw [(hPush t htκ i).1,(hPush s hsκ i).1,← (heq t htκ i).2.1,← (heq s hsκ i).2.1]
    exact compare ((C.upperEquation i).lowerPush ω)
  · rw [(hPush t htκ i).2,(hPush s hsκ i).2,← (heq t htκ i).2.2,← (heq s hsκ i).2.2]
    exact compare ((C.upperEquation i).upperPush ω)

omit [Fintype ι] in
theorem lower_contact_of_wall (hCut : ∀ᵐ ω ∂P, ρ ω ≤ κ ω) {i : ι} {k : Fin (n+1)}
    (hw : w.lower i = some k) :
    ∀ᵐ ω ∂P, (fun t => D.path t ω (.inl i))
      =ᵐ[(D.lowerPush (.inl i) ω).measure.restrict (Icc 0 (ρ ω))]
        (fun t => D.path t ω (.inr k)) := by
  filter_upwards [D.contact_lower,hCut] with ω hc ht
  apply ae_restrict_of_ae_restrict_of_subset (fun _ hr => hr.2.trans ht)
  filter_upwards [hc i] with t h
  obtain ⟨k',hk',he⟩ := h
  rwa [Option.some.inj (hk'.symm.trans hw)] at he

omit [Fintype ι] in
theorem upper_contact_of_wall (hCut : ∀ᵐ ω ∂P, ρ ω ≤ κ ω) {i : ι} {k : Fin (n+1)}
    (hw : w.upper i = some k) :
    ∀ᵐ ω ∂P, (fun t => D.path t ω (.inl i))
      =ᵐ[(D.upperPush (.inl i) ω).measure.restrict (Icc 0 (ρ ω))]
        (fun t => D.path t ω (.inr k)) := by
  filter_upwards [D.contact_upper,hCut] with ω hc ht
  apply ae_restrict_of_ae_restrict_of_subset (fun _ hr => hr.2.trans ht)
  filter_upwards [hc i] with t h
  obtain ⟨k',hk',he⟩ := h
  rwa [Option.some.inj (hk'.symm.trans hw)] at he

omit [Fintype ι] in
/-- On the nonregular side with no actual lower wall there is no lower
push in the closed prefix, including its endpoint. -/
theorem lower_measure_zero_of_no_wall (hCut : ∀ᵐ ω ∂P, ρ ω ≤ κ ω) {i : ι}
    (hw : w.lower i = none) :
    ∀ᵐ ω ∂P, (D.lowerPush (.inl i) ω).measure.restrict (Icc 0 (ρ ω)) = 0 := by
  filter_upwards [D.contact_lower,hCut] with ω hc ht
  apply ae_eq_bot.mp
  apply eventually_false_iff_eq_bot.mp
  apply ae_restrict_of_ae_restrict_of_subset (fun _ hr => hr.2.trans ht)
  filter_upwards [hc i] with t h
  obtain ⟨k,hk,_⟩ := h
  have hbad : (none : Option (Fin (n+1))) = some k := hw.symm.trans hk
  cases hbad

omit [Fintype ι] in
/-- On the nonregular side with no actual upper wall there is no upper
push in the closed prefix, including its endpoint. -/
theorem upper_measure_zero_of_no_wall (hCut : ∀ᵐ ω ∂P, ρ ω ≤ κ ω) {i : ι}
    (hw : w.upper i = none) :
    ∀ᵐ ω ∂P, (D.upperPush (.inl i) ω).measure.restrict (Icc 0 (ρ ω)) = 0 := by
  filter_upwards [D.contact_upper,hCut] with ω hc ht
  apply ae_eq_bot.mp
  apply eventually_false_iff_eq_bot.mp
  apply ae_restrict_of_ae_restrict_of_subset (fun _ hr => hr.2.trans ht)
  filter_upwards [hc i] with t h
  obtain ⟨k,hk,_⟩ := h
  have hbad : (none : Option (Fin (n+1))) = some k := hw.symm.trans hk
  cases hbad

end InterlacingDiffusions.Stochastic.TwoLevelLampertiStageData
