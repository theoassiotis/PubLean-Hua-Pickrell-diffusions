module

public import InterlacingDiffusions.Stochastic.WeightedIntervalPushCanonical
public import InterlacingDiffusions.Stochastic.TwoRegularCanonicalPushReadout
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalJointStateFullKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallInteriorChartMiddlePush
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularKilledChartDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMiddleChartWeight
public import InterlacingDiffusions.Stochastic.RandomInitialConstructedBrownianCouplings

/-! Stopped moving-wall regulator estimates on the actual strict joint
restart rows, for either orientation of a regular reflecting endpoint. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
open ScalarStartLaw ScalarTwoRegularSiegmundFamily ContinuousPathHorizon PositiveTimePathLaw
open TwoRegularJointStage (isLocallyClosed_twoRegularUnequalBlockLiveSet)

/-- Exact joint FDD and the original reflected equations identify the law of the
full restart, including the two individual pushes and the upper drivers. -/
theorem TwoRegularUnequalJointRestartRow.law_eq_of_jointFDD
    {lo hi : ℝ} {n : ℕ} {a b : ℝ → ℝ}
    (E : ScalarTwoRegularExtension a b lo hi) (hlu : lo < hi)
    {z₀ z : twoRegularUnequalBlockLiveSet lo hi (n+1)}
    {M : MarkovTransitionFamily (twoRegularUnequalBlockLiveSet lo hi (n+1))}
    {ν ν' : Measure C(ℝ≥0,ReflectedPathValues (Fin (n+2)) (Fin (n+1)))}
    (H : TwoRegularUnequalJointRestartRow a b z₀ z M ν)
    [IsProbabilityMeasure ν']
    (hSDER : HasCanonicalTwoRegularReflectedSDER ν' a b lo hi (InterlacingWallIndices.unequal (n+1)))
    (hPhys : ∀ᵐ p ∂ν', ∀ t : ℝ≥0, (p t).1 ∈ twoRegularUnequalBlockLiveSet lo hi (n+1))
    (hJoint : HasMarkovFiniteDimensionalLaws ν' (fun t p => observationIn z₀ id (p t).1)
      (Measure.dirac z) M) : ν = ν' := by
  let : IsProbabilityMeasure ν := H.probability
  let Pair := (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
  let V := ReflectedPathValues (Fin (n+2)) (Fin (n+1))
  let S := twoRegularUnequalBlockLiveSet lo hi (n+1)
  let obs := canonicalReflectedPositions (ι := Fin (n+2)) (κ := Fin (n+1))
  have hm : Measurable obs := measurable_canonicalReflectedPositions
  have hS : MeasurableSet (S : Set Pair) :=
    measurableSet_twoRegularBlockLiveCarrier (l := lo) (u := hi)
      (unequalInitialWeak (n+1)) (isClosed_unequalInterlacing (n+1))
  let O (t : ℝ≥0) (p : C(ℝ≥0,Pair)) := observationIn z₀ id (p t)
  have hO (t : ℝ≥0) : Measurable (O t) :=
    (measurable_observationIn hS z₀ measurable_id).comp (ContinuousMap.measurable_eval t)
  have hO' (t : ℝ≥0) : Measurable (fun p : C(ℝ≥0,V) => observationIn z₀ id (p t).1) :=
    (measurable_observationIn hS z₀ continuous_fst.measurable).comp (ContinuousMap.measurable_eval t)
  have hSupport {ν₁ : Measure C(ℝ≥0,V)} (h : ∀ᵐ p ∂ν₁, ∀ t : ℝ≥0, (p t).1 ∈ S)
      (t : ℝ≥0) : ∀ᵐ p ∂ν₁.map obs, (O t p).val = p t := by
    have he : MeasurableSet {p | (O t p).val = p t} :=
      measurableSet_eq_fun (measurable_subtype_coe.comp (hO t)) (ContinuousMap.measurable_eval t)
    exact (ae_map_iff hm.aemeasurable he).2
      (h.mono fun p hp => observationIn_coe_of_mem z₀ id _ (hp t))
  let : IsProbabilityMeasure (ν.map obs) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (ν'.map obs) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have he : ν.map obs = ν'.map obs :=
    measure_eq_of_common_markovFDD_readout _ _ O O hO hO Subtype.val measurable_subtype_coe
      (hSupport H.physical) (hSupport hPhys) (Measure.dirac z) M
      (H.jointFDD.map_base obs hm hO' hO (fun _ _ => rfl))
      (hJoint.map_base obs hm hO' hO (fun _ _ => rfl))
  have hTransfer (t : ℝ≥0) (A : Set Pair) (hA : MeasurableSet A)
      (h : ∀ᵐ p ∂ν, (p t).1 ∈ A) : ∀ᵐ p ∂ν', (p t).1 ∈ A := by
    have hmA := (ContinuousMap.measurable_eval t) hA
    exact (ae_map_iff hm.aemeasurable hmA).1 (he ▸ (ae_map_iff hm.aemeasurable hmA).2 h)
  have hNoContact (t : ℝ≥0) (ht : 0 < t) (i : Fin (n+2)) (j : Fin (n+1)) :
      ∀ᵐ p ∂ν', (p t).1.1 i ≠ (p t).1.2 j :=
    hTransfer t {q | q.1 i ≠ q.2 j} ((measurableSet_eq_fun
      ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply j).comp measurable_snd)).compl)
      (H.noContact t ht i j)
  have hNoWall (t : ℝ≥0) (ht : 0 < t) (i : Fin (n+2)) :
      ∀ᵐ p ∂ν', (p t).1.1 i ≠ lo ∧ (p t).1.1 i ≠ hi := by
    have hX : Measurable (fun q : Pair => q.1 i) := (measurable_pi_apply i).comp measurable_fst
    exact hTransfer t {q | q.1 i ≠ lo ∧ q.1 i ≠ hi}
      ((measurableSet_eq_fun hX measurable_const).compl.inter
        (measurableSet_eq_fun hX measurable_const).compl) (H.noWall t ht i)
  exact canonicalTwoRegularReflectedSDER_law_eq_of_position_law E hlu (InterlacingWallIndices.unequal (n+1))
    ν ν' H.sder hSDER (H.physical.mono fun p hp t => ⟨(hp t).2.1,(hp t).2.2.2⟩)
    (hPhys.mono fun p hp t => ⟨(hp t).2.1,(hp t).2.2.2⟩) H.noContact hNoContact H.noWall hNoWall he

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {lo hi : ℝ} {W : ScalarTwoRegularExtension a b lo hi}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind W) (hInterval : lo < hi)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo lo hi))
  (R : ScalarDiffusionRegularOn a b (Ioo lo hi))
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo lo hi) lo)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo lo hi) hi)
  {c : ℝ} {E : ScalarInteriorExhaustion (Ioo lo hi) c}
  (G : LifetimeScalarKernelFamily W.diffusion W.dualDrift E hB ℱ hBa hind) (hc : c ∈ Ioo lo hi)
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo lo hi, ∀ y ∈ Ioo lo hi, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  {n : ℕ}

local notation "I" => Ioo lo hi
local notation "Xi" => interiorStrictChamber I (n+2)
local notation "Y" => interiorStrictChamber I (n+1)
local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "Live" => twoRegularUnequalBlockLiveSet lo hi (n+1)
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "Path" => C(ℝ≥0,V)
local notation "η" => fellerDoobEigenvalue
local notation "φ" => scalarLampertiPrimitive a c
local notation "d" => (fun z => deriv a z-b z)
local notation "Kdual" => actualFellerKMKernel (n := n+1) G (dualInteriorRegular (E := W)) hNull hc
  (one_div_pos.mpr (mul_pos (W.regular.positive c (mem_univ c)) one_pos))
local notation "Qh" => F.actualTwoRegularUnequalYDoobKernel (n := n+1) hInterval hNull L hb R G hc
local notation "pKilled" => F.actualTwoRegularUnequalSemigroupKernel (n := n+1) hInterval hNull L hb R G hc

include Dₗ Dᵤ hρ hNoise in
/-- Each physical moving-wall regulator of the interior coordinate is
bounded on the common stopped chart of the genuine strict joint row. -/
theorem twoRegularJointRestartRow_lintegral_stoppedMiddlePush_le
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly d I)
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t * h y)
    {z₀ z : Live} (hz : z ∈ twoRegularUnequalStrictStates lo hi n) {ν : Measure Path}
    {M : MarkovTransitionFamily Live} (hM : ∀ s t, M.kernel s t = Qh (t-s) (η rate (t-s)) h)
    (hRow : TwoRegularUnequalJointRestartRow a b z₀ z M ν)
    (T : ℝ≥0) (l u : ℝ) (hlu : l ≤ u) (hSeg : Icc l u ⊆ I)
    (H : (Fin (n+1) → ℝ) → ℝ) (hH : ContDiff ℝ 2 H)
    (O : Set (Fin (n+1) → ℝ)) (hO : IsOpen O)
    (hBox : ∀ v : Fin (n+1) → ℝ, (∀ j, v j ∈ Icc l u) → v ∈ O)
    (hRep : ∀ v : interiorStrictChamber I (n+1), v.val ∈ O → (h v).toReal = H v.val)
    (hGen : ∀ v : interiorStrictChamber I (n+1), (∀ j, v.val j ∈ Icc l u) →
      (∑ j, (a (v.val j)*vectorSecondPartial H j j v.val + d (v.val j)*vectorPartial H j v.val)) =
        rate*H v.val)
    (Dx Dy Kg m : ℝ≥0)
    (hDx : ∀ z ∈ Icc l u, |scalarDiffusionGenerator a b φ z| ≤ (Dx : ℝ))
    (hDy : ∀ z ∈ Icc l u, |scalarDiffusionGenerator a d φ z| ≤ (Dy : ℝ))
    (hKg : ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, x < y → (φ y-φ x)⁻¹ ≤ (Kg : ℝ)*(y-x)⁻¹)
    (hm : 0 < m) (hSlope : ∀ x ∈ Icc l u, (m : ℝ) ≤ scalarLampertiSlope a x)
    (i : Fin (n+2)) (j : Fin n)
    (hLowerWall : (InterlacingWallIndices.unequal (n+1)).lower i = some j.castSucc)
    (hUpperWall : (InterlacingWallIndices.unequal (n+1)).upper i = some j.succ)
    (lower : Bool) :
    (∫⁻ p, coincidenceStoppedPushPayoff (jointIntervalChartSensor l u) T lower i
      (canonicalReflectedPositionPushPaths p) ∂ν) ≤
        ENNReal.ofReal ((↑(m⁻¹) : ℝ)*((φ u-φ l)/4)) +
        ∫⁻ p, coincidenceStoppedOccupationPayoff (jointIntervalChartSensor l u) T
          (fun z : Pair => ENNReal.ofReal ((↑(m⁻¹) : ℝ)*physicalChartPushCost a l u H (Dx+2*Dy) Kg z.2))
          (canonicalReflectedPositionPushPaths p) ∂ν := by
  classical
  let : IsProbabilityMeasure ν := hRow.probability
  let sensor : C(Pair,ℝ) := jointIntervalChartSensor l u
  by_cases hGood : 0 < T ∧ ∀ i, z.val.1 i ∈ Ioo l u
  swap
  · have hZero : ∀ᵐ p ∂ν, coincidenceStoppedPushPayoff sensor T lower i
        (canonicalReflectedPositionPushPaths p) = 0 := by
      obtain ⟨_,_,_,_,_,_,hL,hU⟩ := hRow.sder i
      filter_upwards [hRow.initial,hL,hU] with p hp hl hu
      let p₀ := canonicalReflectedPositions p
      have he : continuousChartExit sensor T p₀ = 0 := by
        apply le_antisymm _ zero_le
        by_contra! hx
        have hT : 0 < T := hx.trans_le (continuousChartExit_le sensor T p₀)
        have hPos₀ := (continuousChartExit_survives_iff sensor hT p₀).1 hx 0 le_rfl
        change 0 < sensor (p 0).1 at hPos₀
        have hPos : 0 < jointIntervalChartSensor l u z.val := by simpa only [hp] using hPos₀
        exact hGood ⟨hT,((jointIntervalChartSensor_pos_iff l u z.val).1 hPos).1⟩
      rw [coincidenceStoppedPushPayoff_canonicalReflectedPositionPushPaths,he]
      have hl0 : (p 0).2.1 i = 0 := hl.2.1
      have hu0 : (p 0).2.2.1 i = 0 := hu.2.1
      cases lower
      · simp [physicalPushValue,physicalPushCoordinate,hu0]
      · simp [physicalPushValue,physicalPushCoordinate,hl0]
    change (∫⁻ p, coincidenceStoppedPushPayoff sensor T lower i (canonicalReflectedPositionPushPaths p) ∂ν) ≤ _
    rw [lintegral_congr_ae hZero,lintegral_zero]
    exact zero_le
  obtain ⟨hT,hOpen⟩ := hGood
  obtain ⟨x,y,hz'⟩ := exists_twoRegularStrictFibrePair_eq_of_mem hz
  let IX := Fin (n+2) ⊕ Fin (n+1)
  let P₁ := constructedBrownianDriverMeasure IX
  let B₁ := constructedBrownianDriver IX
  let _ : IsProbabilityMeasure P₁ := constructedBrownianDriverMeasure_probability IX
  let hB₁ := (constructedBrownianDrivers_contract IX).1
  let hB₁m := constructedCouplingDriver_measurable IX
  let hB₁i := constructedBrownianDrivers_iIndepFun_paths IX
  obtain ⟨C,ν',Aread,hν',hSDER,_,_,_,hPhys,_,_,_,hF,hWindow,hLaw,hHorizon,hStart,_,_,
      ⟨hBorig,hBorigA,hBorigInd,κ,hCharts⟩,M',hM',hJoint⟩ :=
    exists_actualTwoRegularUnequalJointStartFullLaw F hInterval hNull L hb R Dₗ Dᵤ G hc
      P₁ B₁ hB₁ hB₁m hB₁i x rate h hρ hNoise y z₀ Ly hyb hh hPos hEigen
  have hx : ∀ i, x.val i ∈ Ioo l u := by
    intro i
    have he := congrArg (fun r : Live => r.val.1 i) hz'
    change x.val i = z.val.1 i at he
    rw [he]
    exact hOpen i
  obtain ⟨A⟩ := hCharts hSeg hx hT
  have hMeq : M' = M := by
    have he : M'.kernel = M.kernel := funext fun s => funext fun t => (hM' s t).trans (hM s t).symm
    cases M'
    generalize M = M₀ at *
    cases M₀
    cases he
    rfl
  let : IsProbabilityMeasure ν' := hν'
  have hJoint' : HasMarkovFiniteDimensionalLaws ν'
      (fun t p => observationIn z₀ id (p t).1) (Measure.dirac z) M := by
    rw [hz',hMeq] at hJoint
    exact hJoint
  rw [hRow.law_eq_of_jointFDD W hInterval hSDER hPhys hJoint']
  let q := ⌈T⌉₊
  have hTq : T ≤ (q : ℝ≥0) := Nat.le_ceil _
  let μ : Measure (StrictUnequalInitialFibre x) := Measure.dirac y
  let _ : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  let Pj := (μ.prod P₁).completion
  let _ : IsProbabilityMeasure Pj := completion_probability _
  let Ω := InitialProductSpace μ P₁
  let ℱj := initialProductCompleteFiltration μ P₁ (driverVectorNaturalFiltration B₁ hB₁m)
  let y₀ := liveYProjection z
  let Q := nnrealKilledRandomInitialDoobMeasure Pj z₀ C.observation C.lifetime
    (fun z : Live => h (liveYProjection z)) (η rate) (q : ℝ≥0)
  let _ : IsProbabilityMeasure Q := (hHorizon q).1
  have htB := (hHorizon q).2.1
  have hAlive := (hHorizon q).2.2
  have hFRead := Filter.Eventually.mono
    (Filter.Eventually.and (htB.absolutelyContinuous.ae_le hWindow) hAlive) fun _ he => he.1 q he.2
  have hFm := (hF q).mono (Filtration.le _ _) le_rfl
  let p (ω : Ω) := canonicalReflectedPositions (extendByConstant (q : ℝ≥0) (Aread q ω))
  have hp : Measurable p := measurable_canonicalReflectedPositions.comp
    ((measurable_extendByConstant _).comp hFm)
  have hpRead : ∀ᵐ ω ∂Q, ∀ t ≤ T, p ω t = C.observation t ω := by
    filter_upwards [hFRead] with ω hf t ht
    have he := hf ⟨t,ht.trans hTq⟩
    change (extendByConstant (q : ℝ≥0) (Aread q ω) t).1 = _
    rw [extendByConstant_apply_of_le _ (ht.trans hTq)]
    exact congrArg Prod.fst he
  have hInitY : ∀ᵐ ω ∂Pj, (C.observation 0 ω).2 = y₀.val :=
    hStart.mono fun _ he => congrArg Prod.snd (he.trans (congrArg Subtype.val hz'))
  have hNullJ (N : Set Ω) (hN : Pj N = 0) : MeasurableSet[ℱj 0] N :=
    initialProductCompleteFiltration_null_initial μ P₁ _ N hN
  let π : Live → Y := liveYProjection
  have hπ : Measurable π := measurable_liveYProjection
  have hProjection (t : ℝ≥0) : Kernel.deterministic π hπ ∘ₖ pKilled t =
      Kdual t ∘ₖ Kernel.deterministic π hπ :=
    F.actualTwoRegularUnequalSemigroupKernel_project_y hInterval hNull L hb R G hc t
  have hPair (t : ℝ≥0) (zLive : Live) :
      (∫⁻ z', h (π z') ∂((pKilled t) zLive)) = η rate t * h (π zLive) :=
    @eigen_comp_projection Live Y _ _ π hπ h (pKilled t) (Kdual t)
      (hProjection t) hh (η rate t) (hEigen t) zLive
  obtain ⟨δ,hδp,hδM,hδ0,hδA,hδMeasure⟩ :=
    exists_progressive_twoRegularLowerDoobDensity C z₀ rate h hNullJ hh hPos hPair
  have hQ : Q = Pj.withDensity (fun ω => ENNReal.ofReal (δ (q : ℝ≥0) ω)) := (hδMeasure q).symm
  have hδNonneg : 0 ≤ᵐ[Pj] δ (q : ℝ≥0) := by
    filter_upwards [hδA] with ω he
    rw [he]
    exact nnrealKilledRandomInitialDoobDensity_nonneg z₀ C.observation C.lifetime
      (fun z : Live => h (liveYProjection z)) (η rate) q ω
  have hAliveT := hAlive.mono fun _ he => (WithTop.coe_le_coe.mpr hTq).trans_lt he
  obtain ⟨g,hg,_,hgEq⟩ := R.exists_lampertiInverse_C2_extension hc hlu hSeg
  let cost (p : Pair) := physicalChartPushCost a l u H (Dx+2*Dy) Kg p.2
  have hCost : Measurable cost := (measurable_physicalChartPushCost R hlu hSeg H hH (Dx+2*Dy) Kg).comp measurable_snd
  have hCost₀ (p : Pair) : 0 ≤ cost p := physicalChartPushCost_nonneg a l u H _ _ p.2
  have hGap₀ : 0 < φ (y₀.val j.succ) - φ (y₀.val j.castSucc) :=
    sub_pos.mpr (R.lampertiPrimitive_strictMonoOn hc (y₀.property.2 _) (y₀.property.2 _)
      (y₀.property.1 j.castSucc_lt_succ))
  let ε := min (φ (y₀.val j.succ)-φ (y₀.val j.castSucc)) 1
  have hε : 0 < ε := lt_min hGap₀ zero_lt_one
  have hInitialGap : ∀ᵐ ω ∂Pj, ε ≤ φ ((C.observation 0 ω).2 j.succ)-φ ((C.observation 0 ω).2 j.castSucc) :=
    hInitY.mono fun ω he => by rw [he]; exact min_le_left _ _
  obtain ⟨_,_,_,hcross,hjoint⟩ := initialProductComplete_driverVector_contract μ P₁ B₁
    hB₁ hB₁m hB₁i
  have hOriginal := A.lintegral_middle_stoppedChartPush_le R hc hNullJ hcross hjoint
    δ hδM hδp hδ0 q hTq hδNonneg Q hQ hAliveT p hp hpRead hlu hSeg
    i j.castSucc_lt_succ hLowerWall hUpperWall g H hg hH rate (h y₀).toReal
    ε hε (min_le_right _ _) hInitialGap (m : ℝ) (by exact_mod_cast hm) hSlope cost hCost hCost₀
    (actualTwoRegularMiddleChartWeight_prefix_spec C R hc z₀ y₀ rate h hPos hInitY δ hδA
      g hg H hH O hO hRep hSeg hBox hgEq hGen Dx Dy Kg hDx hDy hKg i j) lower
  have hZero : ∀ᵐ ω ∂Q, C.lowerPush 0 ω i = 0 ∧ C.upperPush 0 ω i = 0 := by
    apply htB.absolutelyContinuous.ae_le
    filter_upwards [A.upper_eq,(A.upperEquation 0 i).lower_zero,(A.upperEquation 0 i).upper_zero]
      with ω he hL hU
    exact ⟨((he 0 0 bot_le i).2.1).symm.trans hL,((he 0 0 bot_le i).2.2).symm.trans hU⟩
  have hCanonical := lintegral_canonicalChartMiddlePush_le_of_horizonLaw ν' Q q (Aread q) hFm (hLaw q)
    T hTq (jointIntervalChartSensor l u) C.observation C.lowerPush C.upperPush _
    hFRead lower i hZero (fun p => ENNReal.ofReal (cost p)) hCost.ennreal_ofReal
    (ENNReal.ofReal ((m : ℝ)⁻¹*((φ u-φ l)/4))) (ENNReal.ofReal (m : ℝ)⁻¹) hOriginal
  have hScale (p : Pair) : ENNReal.ofReal (m : ℝ)⁻¹ * ENNReal.ofReal (cost p) =
      ENNReal.ofReal ((↑(m⁻¹) : ℝ)*physicalChartPushCost a l u H (Dx+2*Dy) Kg p.2) := by
    rw [NNReal.coe_inv,ENNReal.ofReal_mul (inv_nonneg.mpr m.coe_nonneg)]
  simp only [NNReal.coe_inv, hScale] at hCanonical ⊢
  exact hCanonical

end InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
