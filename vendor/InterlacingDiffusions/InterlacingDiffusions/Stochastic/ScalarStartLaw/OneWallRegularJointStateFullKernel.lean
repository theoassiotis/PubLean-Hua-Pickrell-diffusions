module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularJointStateEdgePush
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularJointStateSupport
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixturePathKernel
public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalPushReadout

/-! Borel original-driver restart laws at a single regular reflecting endpoint. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw ContinuousPathHorizon PositiveTimePathLaw

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω - B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion I isLower wall} {E₀ : ScalarInteriorExhaustion I c}
  (X₀ : OneWallLifetimeKernelFamily a b W hB₀ ℱ₀ hB₀a hind₀)
  (Y₀ : LifetimeScalarKernelFamily a (fun r => deriv a r-b r) E₀ hB₀ ℱ₀ hB₀a hind₀)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
    else scalarFellerLowerSigma a b I c k q₀.val = ⊤)
  {n : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
  (B : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hB : ∀ i, IsBrownianReal (B i) P) (hBm : ∀ i t, Measurable (B i t))
  (hBi : iIndepFun (fun i ω t => B i t ω) P)
  (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞)

local notation "Y" => interiorStrictChamber I (n+1)
local notation "Live" => interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I
local notation "η" => fellerDoobEigenvalue rate
local notation "Kdual" => actualFellerKMKernel (n := n+1) Y₀ R.dual hNull₀ hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "Qh" => X₀.actualOneWallUnequalYDoobKernel (n := n) Y₀ R D hNull₀ hc hk
  L hb hρ hNoise q₀ u v huv hSigma

local notation "Path" => C(ℝ≥0,V)

/-- The actual strict joint row at one regular wall with its separate
physical pushes and explicit interior stopped edge estimates. -/
structure OneWallUnequalJointRestartRow {I : Set ℝ} {wall : ℝ} {n : ℕ}
    (a b : ℝ → ℝ) (isLower : Bool)
    (z₀ z : interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I)
    (M : MarkovTransitionFamily (interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I))
    (ν : Measure C(ℝ≥0,ReflectedPathValues (Fin (n+2)) (Fin (n+1)))) : Prop where
  probability : IsProbabilityMeasure ν
  sder : letI := probability
    HasCanonicalOneWallReflectedSDER ν a b I (InterlacingWallIndices.unequal (n+1)) isLower wall
  vectorIndependent : ∀ s t : ℝ≥0, s ≤ t → Indep
    (MeasurableSpace.comap (fun p : C(ℝ≥0,ReflectedPathValues (Fin (n+2)) (Fin (n+1))) =>
      (p t).2.2.2-(p s).2.2.2) inferInstance) (canonicalFiltration s) ν
  driversIndependent : iIndepFun (fun (i : Fin (n+2))
    (p : C(ℝ≥0,ReflectedPathValues (Fin (n+2)) (Fin (n+1)))) => (canonicalReflectedDriver i).comp p) ν
  lowerIndependent : IndepFun (fun p : C(ℝ≥0,ReflectedPathValues (Fin (n+2)) (Fin (n+1))) =>
    canonicalReflectedDriverVector.comp p) (fun p => canonicalReflectedLowerRow.comp p) ν
  physical : ∀ᵐ p ∂ν, ∀ t : ℝ≥0,
    (p t).1 ∈ interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I
  initial : ∀ᵐ p ∂ν, (p 0).1 = z.val
  jointFDD : HasMarkovFiniteDimensionalLaws ν (fun t p => observationIn z₀ id (p t).1) (Measure.dirac z) M
  noContact : ∀ t : ℝ≥0, 0 < t → ∀ (i : Fin (n+2)) (j : Fin (n+1)),
    ∀ᵐ p ∂ν, (p t).1.1 i ≠ (p t).1.2 j
  noWall : ∀ t : ℝ≥0, 0 < t → ∀ (i : Fin (n+2)), ∀ᵐ p ∂ν, (p t).1.1 i ≠ wall
  edgeBound : ∀ {l u : ℝ}, Icc l u ⊆ I → (∀ i, z.val.1 i ∈ Ioo l u) →
    ∀ {T : ℝ≥0}, 0 < T → ∀ D : ℝ≥0, (∀ x ∈ Icc l u, ‖b x‖ ≤ (D : ℝ)) →
      ∀ i, ((InterlacingWallIndices.unequal (n+1)).lower i = none ∨
        (InterlacingWallIndices.unequal (n+1)).upper i = none) → ∀ lower : Bool,
      (∫⁻ p, coincidenceStoppedPushPayoff (jointIntervalChartSensor l u) T lower i
        (canonicalReflectedPositionPushPaths p) ∂ν) ≤ ENNReal.ofReal (u-l+(T : ℝ)*(D : ℝ))

include hB hBm hBi q₀ huv hSigma in
/-- The actual strict starts at one regular wall form a Borel family of
full continuous laws, including both physical pushes and the drivers. -/
theorem exists_actualOneWallUnequalJointStartFullKernel
    (z₀ : Live) (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η t * h y) :
    ∃ (M : MarkovTransitionFamily Live)
      (Q : Kernel ↥(oneWallUnequalStrictStates I wall n) Path), IsMarkovKernel Q ∧
      (∀ s t, M.kernel s t = Qh (t-s) (η (t-s)) h) ∧
      ∀ z, OneWallUnequalJointRestartRow a b isLower z₀ z.val M (Q z) := by
  classical
  let A := ↥(oneWallUnequalStrictStates I wall n)
  let T : ℝ≥0 → Kernel Live Live := fun t => Qh t (η t) h
  let M := elapsedTransitionFamily T (X₀.actualOneWallUnequalYDoobKernel_semigroup Y₀ R D hNull₀ hc hk
    L hb hρ hNoise q₀ u v huv hSigma rate h hh hPos hEigen)
  have hM (s t : ℝ≥0) : M.kernel s t = T (t-s) := rfl
  have hSm : MeasurableSet (Live : Set ((Fin (n+2) → ℝ) × (Fin (n+1) → ℝ))) :=
    OneWallLifetimeKernelFamily.measurableSet_oneWallBlockLiveCarrier (wall := wall)
      (unequalInitialWeak (n+1)) R.isOpen (isClosed_unequalInterlacing (n+1))
  let Obs (t : ℝ≥0) (p : Path) := observationIn z₀ id (p t).1
  have hObs (t : ℝ≥0) : Measurable (Obs t) :=
    (measurable_observationIn hSm z₀ continuous_fst.measurable).comp (ContinuousMap.measurable_eval t)
  have hRow (z : A) : ∃ ν : Measure Path, OneWallUnequalJointRestartRow a b isLower z₀ z.val M ν := by
    obtain ⟨x,y,hz⟩ := exists_regularStrictFibrePair_eq_of_mem R.ordConnected z.property
    obtain ⟨ν,hν,hSDER,hVector,hDrivers,hLower,hLive,hInit,⟨M',hM',hLaw⟩,hEdge⟩ :=
      exists_actualOneWallUnequalJointStartFullLaw_withInteriorEdgeBounds X₀ Y₀ R D hNull₀ hc hk
        L hb hρ hNoise q₀ u v huv hSigma P B hB hBm hBi x rate h y z₀ Ly hyb hh hPos hEigen
    let : IsProbabilityMeasure ν := hν
    have hMeq : M' = M := by
      have he : M'.kernel = M.kernel := funext fun s => funext fun t => (hM' s t).trans (hM s t).symm
      cases M'
      generalize M = M₀ at *
      cases M₀
      cases he
      rfl
    have hFDD : HasMarkovFiniteDimensionalLaws ν Obs (Measure.dirac z.val) M := by
      rw [hz,hMeq] at hLaw
      exact hLaw
    have hRaw (t : ℝ≥0) : ∀ᵐ p ∂ν, (Obs t p).val = (p t).1 :=
      hLive.mono fun p hp => observationIn_coe_of_mem z₀ id (p t).1 (hp t)
    have hEval (t : ℝ≥0) : ν.map (Obs t) = T t z.val := by
      have he : ν.map (Obs t) = M.kernel 0 t ∘ₘ Measure.dirac z.val := by
        simpa [markovCylinder,markovFiniteObservationKernel,markovTimePairs,markovLastTime,observedChain]
          using hFDD [] (by simp) t (by simp) (fun _ => univ) (fun _ => MeasurableSet.univ)
      rw [he,hM,tsub_zero]
      exact Measure.dirac_bind (T t).measurable z.val
    refine ⟨ν,hν,hSDER,hVector,hDrivers,hLower,hLive,?_,hFDD,?_,?_,?_⟩
    · simpa only [hz] using hInit
    · intro t ht i j
      have hn := actualOneWallUnequalYDoobKernel_ae_unequalCrossCoordinates X₀ Y₀ R D hNull₀ hc hk
        L hb hρ hNoise q₀ u v huv hSigma rate h hh ht z.val i j
      filter_upwards [ae_of_ae_map (hObs t).aemeasurable ((hEval t).symm ▸ hn),hRaw t] with p hp he
      simpa only [← he] using hp
    · intro t ht i
      have hm := X₀.actualOneWallUnequalYDoobKernel_ae_upper_strictInterior Y₀ R D hNull₀ hc hk L hb hρ hNoise
        q₀ u v huv hSigma ht rate h hh z.val
      filter_upwards [ae_of_ae_map (hObs t).aemeasurable ((hEval t).symm ▸ hm),hRaw t] with p hp he
      have hi : (p t).1.1 i ∈ I := by
        rw [← he]
        exact hp.2 i
      exact fun hw => D.endpoint_outside (hw ▸ hi)
    · intro l u hSeg hX t ht D₀ hD i hi lower
      have hzX : x.val = z.val.val.1 := congrArg (fun v : Live => v.val.1) hz
      exact hEdge hSeg (by rwa [hzX]) ht D₀ hD i hi lower
  choose ν hν using hRow
  let (z : A) : IsProbabilityMeasure (ν z) := (hν z).probability
  let read := canonicalReflectedPositions (ι := Fin (n+2)) (κ := Fin (n+1))
  have hRead : Measurable read := measurable_canonicalReflectedPositions
  let μ (z : A) := (ν z).map read
  let (z : A) : IsProbabilityMeasure (μ z) :=
    (Measure.isProbabilityMeasure_map_iff hRead.aemeasurable).2 (hν z).probability
  let initial := Kernel.deterministic (Subtype.val : A → Live) measurable_subtype_coe
  have hPhys (z : A) (t : ℝ≥0) : ∀ᵐ p ∂μ z, p t ∈ Live :=
    (ae_map_iff hRead.aemeasurable ((ContinuousMap.measurable_eval t) hSm)).2
      ((hν z).physical.mono fun p hp => hp t)
  have hLaw (z : A) : HasMarkovFiniteDimensionalLaws (μ z)
      (fun t p => observationIn z₀ id (p t)) (initial z) M :=
    (hν z).jointFDD.map_base read hRead hObs
      (fun t => (measurable_observationIn hSm z₀ measurable_id).comp (ContinuousMap.measurable_eval t))
      (fun _ _ => rfl)
  have hMeas : Measurable μ := measurable_continuousPathLaw_of_initialKernel hSm z₀ μ initial M hPhys hLaw
  have hBorel : Measurable ν := measurable_oneWallCanonicalReflectedLaw_of_position_law R w D ν
    (fun z => (hν z).sder) (fun z => (hν z).physical.mono fun _ hp t => ⟨(hp t).2.1,(hp t).2.2.2⟩)
    (fun z => (hν z).noContact) (fun z => (hν z).noWall) hMeas
  let Q : Kernel A Path := ⟨ν,hBorel⟩
  exact ⟨M,Q,⟨fun z => (hν z).probability⟩,hM,hν⟩

include hB hBm hBi q₀ huv hSigma in
/-- Extend the actual strict-start law measurably to the full live
carrier by using one genuine fixed strict row on the other states. -/
theorem exists_actualOneWallUnequalJointStartFullKernel_total
    (z₀ : Live) (zRef : ↥(oneWallUnequalStrictStates I wall n))
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η t * h y) :
    ∃ (M : MarkovTransitionFamily Live) (Q : Kernel Live Path), IsMarkovKernel Q ∧
      (∀ s t, M.kernel s t = Qh (t-s) (η (t-s)) h) ∧
      (∀ z ∈ oneWallUnequalStrictStates I wall n, OneWallUnequalJointRestartRow a b isLower z₀ z M (Q z)) ∧
      (∀ z, ∃ q : ↥(oneWallUnequalStrictStates I wall n),
        OneWallUnequalJointRestartRow a b isLower z₀ q.val M (Q z)) := by
  classical
  let A := ↥(oneWallUnequalStrictStates I wall n)
  obtain ⟨M,Q,hQ,hM,hRow⟩ := exists_actualOneWallUnequalJointStartFullKernel X₀ Y₀ R D hNull₀ hc hk
    L hb hρ hNoise q₀ u v huv hSigma P B hB hBm hBi rate h z₀ Ly hyb hh hPos hEigen
  let : IsMarkovKernel Q := hQ
  let pick (z : Live) : A := if hz : z ∈ oneWallUnequalStrictStates I wall n then ⟨z,hz⟩ else zRef
  have hPick : Measurable pick :=
    (measurable_id : Measurable (id : A → A)).dite measurable_const
      (measurableSet_oneWallUnequalStrictStates R.isOpen wall n)
  let Q' := Q.comap pick hPick
  refine ⟨M,Q',inferInstance,hM,?_,fun z => ⟨pick z,hRow (pick z)⟩⟩
  intro z hz
  rw [show Q' z = Q (pick z) from rfl,show pick z = ⟨z,hz⟩ by exact dite_eq_left hz]
  exact hRow ⟨z,hz⟩

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
