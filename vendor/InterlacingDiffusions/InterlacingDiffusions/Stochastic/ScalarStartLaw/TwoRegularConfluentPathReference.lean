module

public import InterlacingDiffusions.Kernel.KilledDoobPhysicalUpper
public import InterlacingDiffusions.Stochastic.RandomInitialJointMarkov
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularConfluentEntrance
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUpperClock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUpperRestart

/-! The original independently reflected two-wall row, with the exact
terminal Doob tilt and deterministic-time interior observations. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2000000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {ℱ₀ : Filtration ℝ≥0 mΩ₀} {hB₀ : IsBrownianReal B₀ P₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω - B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hBa₀ hind₀ E)
  (hlu : l < u) (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {n : ℕ}

local notation "Xi" => interiorStrictChamber (Ioo l u) (n+1)
local notation "Xw" => interiorStrictChamber (Icc l u) (n+1)
local notation "X" => (Fin (n+1) → ℝ)
local notation "KInterior" => F.twoRegularConfluentKilledKernel (n := n) hlu hNull₀ L hb R
local notation "KPhysical" => F.actualTwoRegularUpperKernel (m := n+1) hlu hNull₀ L hb R
local notation "KAmbient" => F.actualTwoRegularUpperAmbientKernel (m := n+1) hlu hNull₀ L hb R
local notation "incl" => physicalInteriorChamberInclusion (Ioo_subset_Icc_self (a := l) (b := u))

theorem map_twoRegularConfluentKilledKernel_eq_ambient
    {t : ℝ≥0} (ht : 0 < t) (x : Xi) :
    (KInterior t x).map Subtype.val = KAmbient t x.val := by
  let e := measurableEmbedding_physicalInteriorChamberInclusion (n := n+1)
    isOpen_Ioo measurableSet_Icc (Ioo_subset_Icc_self (a := l) (b := u))
  have hSupp : ∀ᵐ y ∂KPhysical t (incl x), y ∈ range (incl : Xi → Xw) :=
    (F.actualTwoRegularUpperKernel_ae_terminalInterior hlu hNull₀ L hb R ht (incl x)).mono
      fun y hy => ⟨⟨y.val,hy⟩,Subtype.ext rfl⟩
  change (kernelOnEmbeddedCarrier e (KPhysical t) x).map ((Subtype.val : Xw → X) ∘ incl) = _
  rw [← Measure.map_map measurable_subtype_coe e.measurable,
    map_kernelOnEmbeddedCarrier e (KPhysical t) x hSupp]
  exact F.map_actualTwoRegularUpperKernel_eq_ambient hlu hNull₀ L hb R ht (incl x)

private theorem twoRegularConfluentKilledKernel_semigroup :
    KInterior 0 = Kernel.id ∧ ∀ s t, KInterior (s+t) = KInterior t ∘ₖ KInterior s := by
  let f (t : ℝ≥0) (z : Xi) (y : X) :=
    ENNReal.ofReal (determinantKernel (F.reflectedLebesgueDensity hlu hNull₀ L hb R t) z.val y)
  exact physicalInteriorChamberKernel_semigroup isOpen_Ioo measurableSet_Icc Ioo_subset_Icc_self KPhysical
    (F.actualTwoRegularUpperKernel_zero hlu hNull₀ L hb R)
    (F.actualTwoRegularUpperKernel_add (n := n) hlu hNull₀ L hb R) f
    (fun t ht x => F.map_actualTwoRegularUpperKernel_pos hlu hNull₀ L hb R ht (incl x))

/-- Doob transform of the actual strict interior observations of the
independently reflected two-wall row. -/
def twoRegularConfluentDoobKernel (t : ℝ≥0) (η : ℝ≥0∞) (H : Xi → ℝ≥0∞) : Kernel Xi Xi :=
  letI : IsFiniteKernel (KPhysical t) := F.actualTwoRegularUpperKernel_isFinite hlu hNull₀ L hb R t
  letI : IsFiniteKernel (KInterior t) := physicalInteriorChamberKernel_isFinite
    isOpen_Ioo measurableSet_Icc Ioo_subset_Icc_self (KPhysical t)
  hTransform (KInterior t) η H

/-- The exact physical killed reference. The interior carrier applies at
fixed observation times and the closed physical carrier applies to paths. -/
structure TwoRegularUpperKilledCarrierReference {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (x : Xi) (K : ℝ≥0 → Kernel Xi Xi)
    (U : ℝ≥0 → Ω → X) (τ : Ω → WithTop ℝ≥0) : Prop where
  path_measurable : ∀ t, Measurable (U t)
  path_initial : ∀ ω, U 0 ω = x.val
  collision_clock : IsStoppingTime ℱ τ
  survival_iff : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω ↔ ω ∉ collisionEvent U t
  survival_measurable : ∀ t : ℝ≥0, MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω}
  survival_positive : ∀ᵐ ω ∂P, 0 < τ ω
  observation_adapted : ∀ t : ℝ≥0, Measurable[ℱ t] (liveCarrierPath x U t)
  fixedTime_interior : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω → U t ω ∈ Xi
  continuous_physical : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ ω →
    Continuous (fun t => U (min t T) ω) ∧ ∀ t ≤ T, U t ω ∈ Xw
  transitions : ∀ s t : ℝ≥0, s < t → ∀ A, MeasurableSet[ℱ s] A →
    nnrealKilledCarrierMeasure (P.restrict A) x U τ t =
      (nnrealKilledCarrierMeasure (P.restrict A) x U τ s).bind (K (t-s))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  (V : ∀ i, ScalarTwoRegularSiegmundFamily P (B i) (hB i) ℱ (hBa i) (hind i) E)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hPaths : iIndepFun (fun i ω t => B i t ω) P)
  (hVector : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω i => B i t ω-B i s ω) inferInstance) (ℱ s) P)

include hNull hPaths hVector in
/-- The actual two-wall independent vector supplies the killed restart
identity against every event in the earlier original filtration. -/
theorem twoRegularUpperKilledCarrierReference_of_reflectedFamilies (x : Xi) :
    let z (i : Fin (n+1)) : Icc l u := ⟨x.val i,Ioo_subset_Icc_self (x.property.2 i)⟩
    let U := twoRegularUpperPath V z
    TwoRegularUpperKilledCarrierReference P ℱ x KInterior U (reflectedFirstCollisionTime U) := by
  classical
  intro z U
  let τ := reflectedFirstCollisionTime U
  let alive (t : ℝ≥0) := (collisionEvent U t)ᶜ
  let xw : Xw := incl x
  have hUa := twoRegularUpperPath_adapted V z
  have hUc := (ae_twoRegularUpperPath_continuous_mem V z hlu).mono fun _ h => h.1
  have hInit (ω : Ω) : U 0 ω = x.val := twoRegularUpperPath_initial V z ω
  have hStop := reflectedFirstCollisionTime_isStoppingTime U hUa hUc hNull
  have hτ (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} :=
    ℱ.le t _ (hStop.measurableSet_gt t)
  have hIff := ae_lt_reflectedFirstCollisionTime_iff U hUc
  have hEv (t : ℝ≥0) : {ω | (t : WithTop ℝ≥0) < τ ω} =ᵐ[P] alive t :=
    hIff.mono fun _ h => propext (h t)
  have hAlive : ∀ᵐ ω ∂P, 0 < τ ω := by
    filter_upwards [hIff] with ω hω
    rw [← WithTop.coe_zero]
    apply (hω 0).mpr
    rintro ⟨s,hs,hColl⟩
    have he : s = 0 := le_antisymm hs bot_le
    change ¬ Function.Injective (U s ω) at hColl
    rw [he,hInit] at hColl
    exact hColl x.property.1.injective
  have hXm (t : ℝ≥0) : Measurable (U t) := ((hUa t).mono (ℱ.le t)).measurable
  have hXi : MeasurableSet (Xi : Set X) := (isOpen_interiorStrictChamber isOpen_Ioo (n+1)).measurableSet
  have hXa (t : ℝ≥0) : Measurable[ℱ t] (liveCarrierPath x U t) :=
    @liveCarrierPath_measurable_at Ω X (ℱ t) _ Xi hXi x U t (hUa t).measurable
  have hObs (t : ℝ≥0) : Measurable (liveCarrierPath x U t) := (hXa t).mono (ℱ.le t) le_rfl
  have hLive (T : ℝ≥0) : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ ω →
      Continuous (fun t => U (min t T) ω) ∧ ∀ t ≤ T, U t ω ∈ Xw := by
    filter_upwards [hEv T, ae_twoRegularUpperSurvival_continuous_strict V hlu xw T] with ω he hω hT
    have ha : ω ∈ alive T := he ▸ hT
    exact ⟨(hω ha).1.comp (continuous_id.min continuous_const), (hω ha).2⟩
  have hAt (t : ℝ≥0) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω → U t ω ∈ Xi := by
    rcases eq_zero_or_pos t with rfl | ht
    · exact ae_of_all _ fun ω _ => hInit ω ▸ x.property
    · apply (ae_restrict_iff' (hτ t)).mp
      apply (ae_map_iff (hXm t).aemeasurable hXi).mp
      rw [Measure.restrict_congr_set (hEv t)]
      change ∀ᵐ y ∂twoRegularUpperCollisionKilledLaw V z t, y ∈ (Xi : Set X)
      have he : (KPhysical t xw).map Subtype.val = twoRegularUpperCollisionKilledLaw V z t :=
        F.map_actualTwoRegularUpperKernel_eq_collisionKilledLaw hlu hNull₀ L hb R
          hNull hPaths hVector V ht xw
      rw [← he, F.map_actualTwoRegularUpperKernel_pos hlu hNull₀ L hb R ht xw]
      exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hXi)
  have hCaught (A : Set Ω) (t : ℝ≥0) :
      (nnrealKilledCarrierMeasure (P.restrict A) x U τ t).map Subtype.val =
        Measure.map (U t) (P.restrict (A ∩ alive t)) := by
    rw [nnrealKilledCarrierMeasure, Measure.map_map measurable_subtype_coe (hObs t), Real.toNNReal_coe]
    have hEvents : A ∩ {ω | (t : WithTop ℝ≥0) < τ ω} =ᵐ[P] A ∩ alive t :=
      (hEv t).mono fun _ he => propext (and_congr_right' (Iff.of_eq he))
    rw [Measure.restrict_restrict (hτ t), inter_comm, Measure.restrict_congr_set hEvents]
    apply Measure.map_congr
    have hGood : ∀ᵐ ω ∂P.restrict (A ∩ alive t), (t : WithTop ℝ≥0) < τ ω ∧ U t ω ∈ Xi := by
      rw [← Measure.restrict_congr_set hEvents, inter_comm, ← Measure.restrict_restrict (hτ t)]
      filter_upwards [ae_restrict_mem (hτ t), ae_restrict_of_ae (ae_restrict_of_ae (hAt t))]
        with ω ht ho using ⟨ht,ho ht⟩
    exact hGood.mono fun ω hω => by
      simpa only [Function.comp_apply,Real.toNNReal_coe] using
        liveCarrierPath_coe_of_mem x U t ω (by simpa only [Real.toNNReal_coe] using hω.2)
  refine ⟨hXm,hInit,hStop,hIff,hτ,hAlive,hXa,hAt,hLive,?_⟩
  intro s t hst A hA
  let J := (Xw : Set X).piecewise (KAmbient (t-s)) (fun _ => 0)
  have hXw : MeasurableSet (Xw : Set X) := measurableSet_twoRegularUpperState
  have hJ : Measurable J := (KAmbient (t-s)).measurable.piecewise hXw measurable_const
  apply (MeasurableEmbedding.subtype_coe hXi).map_injective
  rw [hCaught A t, Measure.map_comp _ _ measurable_subtype_coe]
  have hStep := F.twoRegularUpperCollisionKilledLaw_eq_bind V hlu hNull₀ L hb R
    hNull hPaths hVector xw s (tsub_pos_of_lt hst) A hA
  change Measure.map (U (s+(t-s))) (P.restrict (A ∩ alive (s+(t-s)))) =
    (Measure.map (U s) (P.restrict (A ∩ alive s))).bind J at hStep
  rw [add_tsub_cancel_of_le hst.le, ← hCaught A s,
    Measure.bind_map measurable_subtype_coe.aemeasurable hJ.aemeasurable] at hStep
  rw [hStep]
  apply Measure.bind_congr_right
  exact ae_of_all _ fun y => by
    rw [Kernel.map_apply _ measurable_subtype_coe]
    change J y.val = Measure.map (Subtype.val : Xi → X) (KInterior (t-s) y)
    rw [F.map_twoRegularConfluentKilledKernel_eq_ambient hlu hNull₀ L hb R (tsub_pos_of_lt hst)]
    exact piecewise_eq_of_mem _ _ _ (incl y).property

include hNull hPaths hVector in
/-- The actual finite terminal tilt has the strict interior Markov
observations and a continuous raw path on the strict closed chamber. -/
theorem twoRegularKMDoob_strictReference_of_reflectedFamilies
    (x : Xi) (H : Xi → ℝ≥0∞) (hH : Measurable H) (hPos : ∀ z, 0 < H z ∧ H z < ∞)
    (η : ℝ≥0 → ℝ≥0∞) (hη₀ : η 0 = 1) (hη : ∀ t, 0 < η t ∧ η t < ∞)
    (hηAdd : ∀ s t, η (s+t) = η t * η s)
    (hEig : ∀ t z, ∫⁻ y, H y ∂(KInterior t z) = η t * H z) (T : ℝ≥0) :
    let z (i : Fin (n+1)) : Icc l u := ⟨x.val i,Ioo_subset_Icc_self (x.property.2 i)⟩
    let U := twoRegularUpperPath V z
    let τ := reflectedFirstCollisionTime U
    let Q := nnrealKilledRandomInitialDoobMeasure P x U τ H η T
    let Z (t : ℝ≥0) (ω : Ω) := liveCarrierPath x U (min t T : ℝ≥0) ω
    let raw (t : ℝ≥0) (ω : Ω) := U (min t T) ω
    ∃ (M : MarkovTransitionFamily Xi) (hZ : ∀ t, StronglyMeasurable (Z t)),
      IsProbabilityMeasure Q ∧ Q.map (Z 0) = Measure.dirac x ∧
      (∀ s t, M.kernel s t = F.twoRegularConfluentDoobKernel hlu hNull₀ L hb R
        (min t T-min s T) (η (min t T-min s T)) H) ∧
      HasNaturalMarkovProperty Q Z hZ M ∧
      (∀ t, Measurable (raw t)) ∧
      (∀ t, raw t =ᵐ[Q] fun ω => (Z t ω).val) ∧
      (∀ᵐ ω ∂Q, Continuous (fun t => raw t ω) ∧ ∀ t, raw t ω ∈ Xw) := by
  intro z U τ Q Z raw
  have C := F.twoRegularUpperKilledCarrierReference_of_reflectedFamilies hlu hNull₀ L hb R
    V hNull hPaths hVector x
  obtain ⟨hK₀,hKAdd⟩ := F.twoRegularConfluentKilledKernel_semigroup (n := n) hlu hNull₀ L hb R
  let (t : ℝ≥0) : IsFiniteKernel (KPhysical t) := F.actualTwoRegularUpperKernel_isFinite hlu hNull₀ L hb R t
  let (t : ℝ≥0) : IsFiniteKernel (KInterior t) := physicalInteriorChamberKernel_isFinite
    isOpen_Ioo measurableSet_Icc Ioo_subset_Icc_self (KPhysical t)
  obtain ⟨hQ,hStart,M,hZ,hMk,hMarkov⟩ := nnrealKilledRandomInitialDoobMeasure_joint_natural_markov
    P x U τ ℱ C.survival_measurable C.observation_adapted KInterior hK₀ hKAdd
    H hH hPos η hη₀ hη hηAdd hEig C.transitions C.survival_positive T
  have hObs₀ (ω : Ω) : liveCarrierPath x U 0 ω = x := by
    apply Subtype.ext
    have hi : U 0 ω = x.val := C.path_initial ω
    rw [liveCarrierPath_coe_of_mem x U 0 ω (by
      simpa only [Real.toNNReal_zero,hi] using x.property), Real.toNNReal_zero,hi]
  have hInitial : Q.map (Z 0) = Measure.dirac x := by
    rw [show Q.map (Z 0) = P.map (liveCarrierPath x U 0) from hStart,
      show liveCarrierPath x U 0 = fun _ => x from funext hObs₀]
    simp only [Measure.map_const, measure_univ, one_smul]
  have hAC : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hSurv := ae_survives_under_nnrealKilledRandomInitialDoobMeasure P x U τ H η T (C.survival_measurable T)
  have hFixed (t : ℝ≥0) : raw t =ᵐ[Q] fun ω => (Z t ω).val := by
    filter_upwards [hSurv, hAC.ae_le (C.fixedTime_interior (min t T))] with ω hω hI
    have he := liveCarrierPath_coe_of_mem x U (min t T : ℝ≥0) ω (by
      simpa only [Real.toNNReal_coe] using hI (hω _ (min_le_right _ _)))
    simpa only [raw,Z,Real.toNNReal_coe] using he.symm
  refine ⟨M,hZ,hQ,hInitial,hMk,hMarkov,fun t => C.path_measurable (min t T),hFixed,?_⟩
  filter_upwards [hSurv, hAC.ae_le (C.continuous_physical T)] with ω hω hPath
  exact ⟨(hPath (hω T le_rfl)).1, fun t => (hPath (hω T le_rfl)).2 _ (min_le_right _ _)⟩

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
