module

public import InterlacingDiffusions.Stochastic.WeightedIntervalPush
public import InterlacingDiffusions.Stochastic.RandomInitialTwoLevelLampertiStopped
public import InterlacingDiffusions.Stochastic.CompleteFiltrationContinuousVersion
public import InterlacingDiffusions.Stochastic.LowerDiscountWeight
public import InterlacingDiffusions.Analysis.ScalarLampertiLipschitz

/-! The weighted interval test on the actual two-level physical chart,
in the original joint filtration with its original terminal density. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic

private def middleIntervalIndices {ι J : Type*} (i : ι) (l r : J) (h : l ≠ r) :
    Fin 3 ↪ (ι ⊕ J) where
  toFun := ![Sum.inr l, Sum.inl i, Sum.inr r]
  inj' := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [h.symm]

/-- Occupation cost for the specified upper coordinate and its two lower walls. -/
def unitMiddlePushCost {Ω ι J : Type*} (i : ι) (l r : J)
    (X γ : ℝ≥0 → Ω → (ι ⊕ J) → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  3 / (X t ω (.inr r) - X t ω (.inr l)) +
    (|γ t ω (.inr l)| + |γ t ω (.inl i)| + |γ t ω (.inr r)|)

theorem unitMiddlePushCost_stronglyProgressive {Ω ι J : Type*} [Fintype ι] [Fintype J]
    {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m}
    (i : ι) (l r : J) (hlr : l ≠ r) {X γ : ℝ≥0 → Ω → (ι ⊕ J) → ℝ}
    (hX : IsStronglyProgressive ℱ X) (hγ : IsStronglyProgressive ℱ γ) :
    IsStronglyProgressive ℱ (unitMiddlePushCost i l r X γ) := by
  let e := middleIntervalIndices i l r hlr
  have he0 : e 0 = Sum.inr l := rfl
  have he1 : e 1 = Sum.inl i := rfl
  have he2 : e 2 = Sum.inr r := rfl
  have he : unitIntervalPushCost e X γ = unitMiddlePushCost i l r X γ := by
    funext t ω
    simp only [unitIntervalPushCost,unitMiddlePushCost,Fin.sum_univ_three,he0,he1,he2]
  rw [← he]
  exact unitIntervalPushCost_stronglyProgressive e hX hγ

namespace TwoLevelLampertiStageData

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {m : MeasurableSpace Ω} {n : ℕ}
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
  (L : TwoLevelLampertiStageData C)

local notation "J" => (ι ⊕ Fin (n+1))
local notation "κ" => C.clock
local notation "B" => Sum.elim XB YB
local notation "φ" => scalarLampertiPrimitive a c

omit [DecidableEq ι] in
theorem exists_compact_path_bound (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) :
    ∃ R₀ : ℝ≥0, ∀ᵐ ω ∂P, ∀ t ≤ κ ω, ‖L.path t ω‖ ≤ (R₀ : ℝ) := by
  let l := C.chartLower
  let u := C.chartUpper
  let M : ℝ≥0 := ⟨max |φ l| |φ u|, (abs_nonneg _).trans (le_max_left _ _)⟩
  have hlu : l ≤ u := C.ordered
  have hI (z : ℝ) (hz : z ∈ Icc l u) : z ∈ I := C.inside hz
  have hMono := (R.lampertiPrimitive_strictMonoOn hc).monotoneOn
  have hAbs (z : ℝ) (hz : z ∈ Icc l u) : ‖φ z‖ ≤ (M : ℝ) := by
    rw [Real.norm_eq_abs,abs_le]
    refine ⟨?_,?_⟩
    · exact (neg_le_neg (le_max_left _ _)).trans
        ((neg_abs_le (φ l)).trans (hMono (hI l ⟨le_rfl,hlu⟩) (hI z hz) hz.1))
    · exact (hMono (hI z hz) (hI u ⟨hlu,le_rfl⟩) hz.2).trans
        ((le_abs_self (φ u)).trans (le_max_right _ _))
  refine ⟨M,?_⟩
  filter_upwards [L.physical_path,C.upper_range,C.lower_range] with ω hL hX hY t ht
  apply (pi_norm_le_iff_of_nonneg M.coe_nonneg).mpr
  intro i
  rw [hL t ht]
  cases i with
  | inl i => exact hAbs _ (hX t ht i)
  | inr k => exact hAbs _ (hY t ht k)

omit [DecidableEq ι] in
/-- Both original physical coefficients yield bounded unit drifts on
the fixed actual compact prefix. -/
theorem exists_compact_drift_bound (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) :
    ∃ B₀ : ℝ≥0, ∀ᵐ ω ∂P, ∀ t ≤ κ ω, ‖L.drift t ω‖ ≤ (B₀ : ℝ) := by
  let l := C.chartLower
  let u := C.chartUpper
  let d₁ := scalarDiffusionGenerator a b φ
  let d₂ := scalarDiffusionGenerator a (fun z => deriv a z-b z) φ
  have hcont {b' : ℝ → ℝ} (R' : ScalarDiffusionRegularOn a b' I) :
      ContinuousOn (scalarDiffusionGenerator a b' φ) I := by
    apply ((R'.drift.sub ((R'.diffusion.continuousOn_deriv_of_isOpen R'.isOpen le_rfl).div_const 2)).mul
      R'.lampertiSlope_contDiffOn.continuousOn).congr
    intro z hz
    exact R'.lamperti_generator_eq hc hz
  obtain ⟨M₁,hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hcont R : ContinuousOn d₁ I).mono (C.inside))
  obtain ⟨M₂,hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hcont R.dual : ContinuousOn d₂ I).mono (C.inside))
  let M : ℝ≥0 := ⟨max (max M₁ M₂) 0,le_max_right _ _⟩
  refine ⟨M,?_⟩
  filter_upwards [L.physical_drift,C.upper_range,C.lower_range] with ω hL hX hY t ht
  apply (pi_norm_le_iff_of_nonneg M.coe_nonneg).mpr
  intro i
  rw [hL t ht]
  cases i with
  | inl i => exact ((hM₁ _ (hX t ht i)).trans (le_max_left _ _)).trans (le_max_left _ _)
  | inr k => exact ((hM₂ _ (hY t ht k)).trans (le_max_right _ _)).trans (le_max_left _ _)

set_option maxHeartbeats 2000000 in
/-- The two actual unit-noise pushes of an interior upper particle are
bounded under the original terminal lower-row tilt. The moving walls,
contact measures, and Brownian increments all come from the same stage. -/
theorem integral_middle_unitPushes_le_under_terminalDensity
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hcross : ∀ i k : J, i ≠ k → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B k t ω-B k s ω) P)
    (hjoint : ∀ i k : J, i ≠ k → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B k t ω-B k s ω))
        inferInstance) (ℱ s) P)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T) (hCut : ∀ᵐ ω ∂P, ρ ω ≤ κ ω)
    (i : ι) {l r : Fin (n+1)} (hlr : l < r)
    (hLower : w.lower i = some l) (hUpper : w.upper i = some r)
    (D : ℝ≥0 → Ω → ℝ) (hDM : Martingale D ℱ P) (hDp : IsStronglyProgressive ℱ D)
    (hDT : 0 ≤ᵐ[P] D T)
    (hDr : ∀ᵐ ω ∂P, ContinuousWithinAt (fun s => D s ω) (Ici (ρ ω)) (ρ ω))
    (g : ℝ → ℝ) (H : (Fin (n+1) → ℝ) → ℝ)
    (hg : ContDiff ℝ 2 g) (hH : ContDiff ℝ 2 H) (rate h₀ : ℝ)
    (hMatch : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω,
      lowerDiscountWeight g H rate h₀ (timeSpaceState L.path t ω) = D t ω)
    (hPositive : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω,
      0 < lowerDiscountWeight g H rate h₀ (timeSpaceState L.path t ω))
    (hHarmonic : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω,
      unitItoGenerator (L.drift t ω) (lowerDiscountWeight g H rate h₀) (timeSpaceState L.path t ω) = 0)
    (δ : ℝ) (hδ : 0 < δ)
    (hGap : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, δ ≤ L.path t ω (.inr r) - L.path t ω (.inr l))
    (K A : ℝ≥0)
    (hK : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω,
      ‖unitDensityShiftedDrift (lowerDiscountWeight g H rate h₀) L.drift L.path t ω‖ ≤ (K : ℝ))
    (hAL : ∀ᵐ ω ∂P, L.lowerPush (.inl i) ω (ρ ω) ≤ (A : ℝ))
    (hAU : ∀ᵐ ω ∂P, L.upperPush (.inl i) ω (ρ ω) ≤ (A : ℝ)) :
    let Q := P.withDensity (fun ω => ENNReal.ofReal (D T ω))
    let γ := unitDensityShiftedDrift (lowerDiscountWeight g H rate h₀) L.drift L.path
    let gap (ω : Ω) := (L.path (ρ ω) ω (.inr r) - L.path (ρ ω) ω (.inr l)) / 4
    let pushes (ω : Ω) := L.lowerPush (.inl i) ω (ρ ω) + L.upperPush (.inl i) ω (ρ ω)
    let occupation (ω : Ω) :=
      ∫ s in Ioc (0 : ℝ) (ρ ω : ℝ), unitMiddlePushCost i l r L.path γ s.toNNReal ω
    Integrable pushes Q ∧ Integrable gap Q ∧ Integrable occupation Q ∧
      (∫ ω, pushes ω ∂Q) ≤ (∫ ω, gap ω ∂Q) + ∫ ω, occupation ω ∂Q := by
  let e := middleIntervalIndices i l r hlr.ne
  let W := lowerDiscountWeight (X := ι) g H rate h₀
  have he0 : e 0 = Sum.inr l := rfl
  have he1 : e 1 = Sum.inl i := rfl
  have he2 : e 2 = Sum.inr r := rfl
  have hB (k : J) : IsBrownianReal (B k) P := by
    cases k with
    | inl k => exact hXB k
    | inr k => exact hYB k
  have hBa (k : J) : StronglyAdapted ℱ (B k) := by
    cases k with
    | inl k => exact hXBa k
    | inr k => exact hYBa k
  have hind (k : J) (s t : ℝ≥0) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω => B k t ω-B k s ω) inferInstance) (ℱ s) P := by
    cases k with
    | inl k => exact hindX k s t hst
    | inr k => exact hindY k s t hst
  have hBstop (k : J) : StronglyAdapted ℱ (fun t ω => B k (min t (ρ ω)) ω) :=
    stronglyAdapted_min_stop_of_ae_continuous hNull (hBa k) (hB k).cont 0 ρ hρ
  have hLc (k : J) : ∀ᵐ ω ∂P, Continuous (stoppedStieltjes (L.lowerPush k ω) (ρ ω)) :=
    ae_of_all _ fun ω => continuous_stoppedStieltjes _ (L.lower_continuous k ω) _
  have hUc (k : J) : ∀ᵐ ω ∂P, Continuous (stoppedStieltjes (L.upperPush k ω) (ρ ω)) :=
    ae_of_all _ fun ω => continuous_stoppedStieltjes _ (L.upper_continuous k ω) _
  have hLwall : ∀ᵐ ω ∂P, (fun t => L.path t ω (e 1))
      =ᵐ[(L.lowerPush (e 1) ω).measure.restrict (Icc 0 (ρ ω))]
        (fun t => L.path t ω (e 0)) := by
    simpa only [he1,he0] using L.lower_contact_of_wall hCut hLower
  have hUwall : ∀ᵐ ω ∂P, (fun t => L.path t ω (e 1))
      =ᵐ[(L.upperPush (e 1) ω).measure.restrict (Icc 0 (ρ ω))]
        (fun t => L.path t ω (e 2)) := by
    simpa only [he1,he2] using L.upper_contact_of_wall hCut hUpper
  have hWallsZero : ∀ᵐ ω ∂P, ∀ q : Fin 3, q ≠ 1 →
      (L.lowerPush (e q) ω).measure.restrict (Icc 0 (ρ ω)) = 0 ∧
      (L.upperPush (e q) ω).measure.restrict (Icc 0 (ρ ω)) = 0 := by
    apply ae_of_all _
    intro ω q hq
    have hZ (k : Fin (n+1)) :
        (L.lowerPush (.inr k) ω).measure.restrict (Icc 0 (ρ ω)) = 0 ∧
        (L.upperPush (.inr k) ω).measure.restrict (Icc 0 (ρ ω)) = 0 := by
      rw [(L.lowerRow_pushes_zero k ω).1,(L.lowerRow_pushes_zero k ω).2,
        StieltjesFunction.measure_zero,Measure.restrict_zero]
      exact ⟨rfl,rfl⟩
    fin_cases q
    · exact hZ l
    · exact (hq rfl).elim
    · exact hZ r
  have hNoContact : ∀ᵐ ω ∂P, ∀ k,
      (fun t => vectorPartial W (Sum.inr k) (timeSpaceState L.path t ω))
        =ᵐ[(L.lowerPush k ω).measure.restrict (Icc 0 (ρ ω))] (fun _ => 0) ∧
      (fun t => vectorPartial W (Sum.inr k) (timeSpaceState L.path t ω))
        =ᵐ[(L.upperPush k ω).measure.restrict (Icc 0 (ρ ω))] (fun _ => 0) := by
    apply ae_of_all _
    intro ω k
    cases k with
    | inl k =>
      have he (t : ℝ≥0) := (lowerDiscountWeight_upper_partials hg hH rate h₀
        (timeSpaceState L.path t ω) k).1
      exact ⟨ae_of_all _ he,ae_of_all _ he⟩
    | inr k =>
      rw [(L.lowerRow_pushes_zero k ω).1,(L.lowerRow_pushes_zero k ω).2,
        StieltjesFunction.measure_zero,Measure.restrict_zero,ae_zero]
      exact ⟨eventually_bot,eventually_bot⟩
  have hOrder : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω,
      L.path t ω (e 0) ≤ L.path t ω (e 1) ∧ L.path t ω (e 1) ≤ L.path t ω (e 2) := by
    filter_upwards [L.incidence,hCut] with ω hw hCutω t ht
    have h := hw t (ht.trans hCutω)
    exact ⟨h.1 i l hLower,h.2 i r hUpper⟩
  obtain ⟨M,hM⟩ := L.exists_compact_path_bound R hc
  have hR : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ‖L.path t ω‖ ≤ (M : ℝ) := by
    filter_upwards [hM,hCut] with ω hω hCutω t ht
    exact hω t (ht.trans hCutω)
  let d : ℝ := max δ (2 * (M : ℝ))
  have hGapBounds : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω,
      L.path t ω (e 2) - L.path t ω (e 0) ∈ Icc δ d := by
    filter_upwards [hGap,hR] with ω hGω hRω t ht
    refine ⟨hGω t ht,?_⟩
    have hi (k : J) : |L.path t ω k| ≤ (M : ℝ) := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (L.path t ω) k).trans (hRω t ht)
    have hd : L.path t ω (e 2) - L.path t ω (e 0) ≤ 2 * (M : ℝ) := by
      have h0 := (abs_le.mp (hi (e 0))).1
      have h2 := (abs_le.mp (hi (e 2))).2
      linarith only [h0,h2]
    exact hd.trans (le_max_right _ _)
  have h := integral_unitIntervalPushes_le_under_terminalDensity e B hB hBa hind hcross hjoint
    ρ hρ T hρT L.path L.drift L.path_progressive L.drift_progressive
    (ae_of_all _ L.stopped_path_continuous) hBstop
    (fun k => ae_of_all _ (L.drift_integrableOn k))
    L.lowerPush L.upperPush hLc hUc (fun k => ae_of_all _ (L.lower_zero k))
    (fun k => ae_of_all _ (L.upper_zero k)) (L.stopped_regulator_adapted hρ)
    (L.lower_progressive (e 1)) (L.upper_progressive (e 1))
    (ae_of_all _ (L.lower_continuous (e 1))) (ae_of_all _ (L.upper_continuous (e 1)))
    (L.stopped_equation hCut) hWallsZero hLwall hUwall D hDM hDp hDT hDr W
    (contDiff_lowerDiscountWeight hg hH rate h₀) hMatch hPositive hHarmonic hNoContact δ d hδ
    (le_max_left _ _) hGapBounds hOrder M K A hR hK hAL hAU
  simpa only [unitIntervalPushCost,unitMiddlePushCost,Fin.sum_univ_three,he0,he1,he2] using h

omit [DecidableEq ι] in
/-- A fixed positive lower bound for the Lamperti slope transfers any
unit-push expectation bound to the original total physical push increment.
The target measure may be the original terminal Doob tilt. -/
theorem integral_physicalPushIncrement_le_unitPushes
    (R : ScalarDiffusionRegularOn a b I)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hρT : ∀ ω, ρ ω ≤ T) (hCut : ∀ᵐ ω ∂P, ρ ω ≤ κ ω)
    (i : ι) (m₀ : ℝ) (hm : 0 < m₀)
    (hSlope : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ k, m₀ ≤ scalarLampertiSlope a ((Z t ω).1 k))
    (Q : Measure Ω) (hQabs : Q ≪ P)
    (hUnit : Integrable (fun ω => L.lowerPush (.inl i) ω (ρ ω) + L.upperPush (.inl i) ω (ρ ω)) Q) :
    let f (ω : Ω) := (pL (ρ ω) ω i - pL 0 ω i) + (pU (ρ ω) ω i - pU 0 ω i)
    Integrable f Q ∧
      (∫ ω, f ω ∂Q) ≤ m₀⁻¹ *
        ∫ ω, (L.lowerPush (.inl i) ω (ρ ω) + L.upperPush (.inl i) ω (ρ ω)) ∂Q := by
  let f (ω : Ω) := (pL (ρ ω) ω i - pL 0 ω i) + (pU (ρ ω) ω i - pU 0 ω i)
  let kL := (C.upperEquation i).lowerPush
  let kU := (C.upperEquation i).upperPush
  have hEval (k : Ω → StieltjesFunction ℝ≥0)
      (hka : StronglyAdapted ℱ (fun t ω => k ω t)) (hkc : ∀ᵐ ω ∂P, Continuous (k ω)) :
      StronglyMeasurable (fun ω => k ω (ρ ω) - k ω 0) := by
    have hs := stronglyAdapted_min_stop_of_ae_continuous hNull hka hkc 0 ρ hρ
    have hsρ : StronglyMeasurable (fun ω => k ω (ρ ω)) := by
      simpa only [min_eq_right (hρT _)] using (hs T).mono (ℱ.le T)
    exact hsρ.sub ((hka 0).mono (ℱ.le 0))
  have hL := hEval kL (C.upper_lowerPush_adapted i) (C.upperEquation i).continuous_lower
  have hU := hEval kU (C.upper_upperPush_adapted i) (C.upperEquation i).continuous_upper
  have he : (fun ω => (kL ω (ρ ω) - kL ω 0) + (kU ω (ρ ω) - kU ω 0)) =ᵐ[Q] f := by
    apply hQabs.ae_le
    filter_upwards [C.upper_eq,hCut] with ω hω hρω
    rw [(hω (ρ ω) hρω i).2.1,(hω 0 (zero_le.trans hρω) i).2.1,
      (hω (ρ ω) hρω i).2.2,(hω 0 (zero_le.trans hρω) i).2.2]
  have hfm : AEStronglyMeasurable f Q := ((hL.add hU).aestronglyMeasurable).congr he
  have hpos : 0 ≤ᵐ[Q] f := by
    filter_upwards [he] with ω hω
    exact hω ▸ add_nonneg (sub_nonneg.mpr ((kL ω).mono zero_le))
      (sub_nonneg.mpr ((kU ω).mono zero_le))
  have hLe : f ≤ᵐ[Q] (fun ω => m₀⁻¹ *
      (L.lowerPush (.inl i) ω (ρ ω) + L.upperPush (.inl i) ω (ρ ω))) := by
    apply hQabs.ae_le
    filter_upwards [L.physical_push_increment_le_of_slope_bound R hCut m₀ hSlope] with ω hω
    have h := hω 0 (ρ ω) zero_le le_rfl i
    change f ω ≤ m₀⁻¹ * (L.lowerPush (.inl i) ω (ρ ω) + L.upperPush (.inl i) ω (ρ ω))
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hm).2
    rw [mul_comm]
    dsimp only [f]
    rw [mul_add]
    simpa only [L.lower_zero,L.upper_zero,sub_zero] using add_le_add h.1 h.2
  have hScaled := hUnit.const_mul m₀⁻¹
  have hInt : Integrable f Q := hScaled.mono_nonneg hfm hpos hLe
  refine ⟨hInt,?_⟩
  exact (integral_mono_ae hInt hScaled hLe).trans_eq (integral_const_mul _ _)

end TwoLevelLampertiStageData

end InterlacingDiffusions.Stochastic
