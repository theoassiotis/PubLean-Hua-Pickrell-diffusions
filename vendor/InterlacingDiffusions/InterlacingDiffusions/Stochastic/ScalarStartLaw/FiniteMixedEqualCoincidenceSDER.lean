module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualContinuousJointEntrance
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualAttach
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualMiddleInitialPush

/-! The original finite mixed equal-size SDER starts at a general finite-rank
upper coincidence and its genuine random first lower point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 150000
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis
open InterlacingDiffusions.Reflection (initialContactTime initialContactTime_pos)

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw ContinuousPathHorizon PositiveTimePathLaw

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {A : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P) (hB := hB) (ℱ := ℱ) (hBa := hBa)
    (hind := hind) A)
  {E₁ : ScalarOneWallExhaustion (Ioo l u) false u}
  {E₂ : ScalarOneWallExhaustion (Ioo l u) true l}
  (X : OneWallLifetimeKernelFamily a b E₁ hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a A.dualDrift E₂ hB ℱ hBa hind)
  (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (Y₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind (A.swap Dₗ Dᵤ hlu))
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (RY : ScalarDiffusionRegularOn a A.dualDrift (Ioo l u))
  (DY : ScalarRegularEndpointLimits a A.dualDrift (Ioo l u) l)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (LY : ℝ≥0) (hbY : LipschitzOnWith LY A.dualDrift (Ioo l u))
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (X₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  {n : ℕ}

local notation "I" => Ioo l u
local notation "Row" => Fin (n+2) → ℝ
local notation "Pair" => Row × Row
local notation "Live" => interlacingLiveSet {z : Pair | equalInterlaces z.1 z.2} I I
local notation "Xi" => interiorStrictChamber I (n+2)
local notation "Kdual" => Y.actualFiniteMixedUpperInteriorKernel (m := n+2)
  Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "H" => actualFiniteMixedEqualNormalizer (n := n+1) R
local notation "Λ" => actualFiniteMixedEqualNormalizedLink (n := n+1) R
local notation "J" => actualFiniteMixedEqualJointDoobKernel (n := n+1)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "η" => fellerDoobEigenvalue
local notation "PositionPath" => C(ℝ≥0,Pair)
local notation "PositionTail" => C(PositiveTime,Pair)
local notation "Physical" => interlacingLiveSet {z : Pair | equalInterlaces z.1 z.2} (Icc l u) (Ico l u)
local notation "UpperPhysical" => interiorStrictChamber (Ioc l u) (n+2)
local notation "scalarP" => X.actualFiniteMixedDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "density" => X.finiteMixedConfluentScalarDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "ref" => interiorChamberReferenceMeasure (n := n+2) volume I


local notation "Values" => ReflectedPathValues (Fin (n+2)) (Fin (n+2))
local notation "FullPath" => C(ℝ≥0,Values)
local notation "wall" => InterlacingWallIndices.equal (n+2)

include F in
/-- The mixed finite determinant entrance gives the original
upper SDER at a common upper start, with both regulators starting at zero.
The lower first coordinate has the genuine continuous Wronskian cut law. -/
theorem exists_actualFiniteMixedEqual_coincidence_SDER
    {Cd : ℝ≥0} (hDual : LipschitzOnWith Cd (fun z => deriv a z-b z) I)
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ∞)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) (g : Fin (n+2) → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+2)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ ((n+2)-1 : ℕ) (fun z => scalarP t z y) x₀)
    (hDet : ∀ x : Xi, ENNReal.ofReal (evaluationDeterminant g x.val) = H h x)
    (xRef : Xi) (zRef : Live) :
    let ν := confluentDoobDeterminantMeasure ref density g rate x₀
    (∀ t > 0, IsProbabilityMeasure (ν t)) ∧
    ∃ (P : Measure FullPath) (K : Kernel Xi FullPath) (M : MarkovTransitionFamily Live)
      (q : ProbabilityMeasure ℝ) (hP : IsProbabilityMeasure P) (hK : IsMarkovKernel K),
      letI := hP
      letI := hK
      HasCanonicalTwoRegularReflectedSDER P a b l u wall ∧
      (∀ᵐ p ∂P, p 0 = (((fun _ => x₀),Fin.cases ((p 0).1.2 0) (fun _ => x₀)),0)) ∧
      (∀ᵐ p ∂P, (p 0).1.2 0 ∈ Ioo l x₀) ∧
      (∀ᵐ p ∂P, ∀ t : PositiveTime, (p t.val).1 ∈ Physical ∧ (p t.val).1.1 ∈ UpperPhysical) ∧
      P.map (fun p : FullPath => (p 0).1.2 0) = (q : Measure ℝ) ∧
      (q : Measure ℝ) ≪ volume ∧
      (∀ z ∈ Ioo l x₀, (q : Measure ℝ) (Iic z) =
        ENNReal.ofReal (firstLowerConfluentWronskianRatio g x₀ z)) ∧
      iIndepFun (fun i (p : FullPath) => (canonicalReflectedDriver i).comp p) P ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun p : FullPath => (p t).2.2.2-(p s).2.2.2) inferInstance)
        (canonicalFiltration s) P) ∧
      IndepFun (fun p : FullPath => canonicalReflectedDriverVector.comp p)
        (fun p : FullPath => canonicalReflectedLowerRow.comp p) P ∧
      (∀ s t, M.kernel s t = J rate h (t-s)) ∧
      HasEntranceFiniteDimensionalLaws (P.map (fun p : FullPath => puncture (canonicalReflectedPair.comp p)))
        (observe (observationIn zRef id) zRef) (fun t => Λ h ∘ₘ ν t) M ∧
      (∀ x, FiniteMixedEqualRestartRow a b zRef x (Λ h) M (K x)) ∧
      (∀ t : PositiveTime, P.map (shiftCentered t.val) = K ∘ₘ ν t.val) := by
  intro ν
  obtain ⟨hν,κ,joint,Q,M,q,hκ,hJoint,hQ,hM,hRows,hReadRows,hPuncture,hRestart,hQRestart,
    hFDD,hRead,hShape,hOpen,hGeo,hLaw,hAC,hCDF⟩ :=
    F.exists_actualFiniteMixedEqualDoob_continuous_joint_entrance (n := n)
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ hDual
      rate h hh hPos hEigen hH hx₀ g hg hW hJet hDet xRef zRef
  let := hκ
  let := hJoint
  obtain ⟨K,N,hK,hN,hKView,hKRows,hAnchor,hTails,hView⟩ :=
    F.exists_actualFiniteMixedEqualDoobPositiveTimeFullLift_of_positionRestarts (n := n+1)
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
      rate h hh hPos hEigen hH zRef κ M hM hReadRows hRows joint ν hν hRestart
  let := hK
  let := hN
  have hViewQ : N.map positiveTimeReflectedPositions = Q.map puncture :=
    hView.trans hPuncture.symm
  obtain ⟨C,hC,hCQ,hCeq⟩ := exists_measurable_attach_random_positiveTimeReflectedPositions N Q hViewQ
  have hStart (p : PositionPath) (hp : p 0 = ((fun _ => x₀),Fin.cases ((p 0).2 0) (fun _ => x₀))) :
      (p 0).1 = (fun _ => x₀) := congrArg Prod.fst hp
  have hInitial : ∀ᵐ p ∂Q, ∀ (i : Fin (n+2)), (p 0).1 i ∈ Icc l u := by
    filter_upwards [hShape] with p hp i
    rw [hStart p hp]
    exact Ioo_subset_Icc_self hx₀
  have hInitialShape : ∀ᵐ p : PositionPath ∂Q, (p 0).1 = (fun _ => x₀) ∧ (p 0).2 0 < x₀ :=
    (hShape.and hOpen).mono fun p hp => ⟨hStart p hp.1,hp.2.2⟩
  have hShapeN : ∀ᵐ p ∂N, (C p 0).1 = (fun _ => x₀) ∧ (C p 0).2 0 < x₀ :=
    ae_of_ae_map hC.aemeasurable (hCQ.symm ▸ hInitialShape)
  have hLimit : ∀ᵐ p ∂N, Tendsto (fun t : PositiveTime => (p t).1) zeroGerm (𝓝 (C p 0)) := by
    filter_upwards [hCeq] with p hp
    have hc := ((C p).continuous.continuousAt (x := 0)).tendsto.comp
      (tendsto_comap : Tendsto (fun t : PositiveTime => t.val) zeroGerm (𝓝 (0 : ℝ≥0)))
    exact hc.congr (fun t => hp t)
  have hStrictN : ∀ᵐ p ∂N, ∀ t : PositiveTime, StrictMono (p t).1.1 := by
    have h := ae_of_ae_map hC.aemeasurable (hCQ.symm ▸ hGeo)
    filter_upwards [h,hCeq] with p hp he t
    rw [← he t]
    exact (hp t).2.1
  have hStartN : ∀ᵐ p ∂N, ∃ z ∈ Ioo l x₀,
      C p 0 = ((fun _ => x₀),Fin.cases z (fun _ => x₀)) := by
    have hInitQ : ∀ᵐ p ∂Q, ∃ z ∈ Ioo l x₀,
        p 0 = ((fun _ => x₀),Fin.cases z (fun _ => x₀)) :=
      (hShape.and hOpen).mono fun p hp => ⟨(p 0).2 0,hp.2,hp.1⟩
    exact ae_of_ae_map hC.aemeasurable (hCQ.symm ▸ hInitQ)
  have hMiddle := F.finiteMixedEqual_tail_movingPushes_finite
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ hDual rate h hh
    hPos hEigen hH hx₀ g hg hW hJet hDet xRef zRef ν rfl hν joint N hView M hM hFDD hRead
    K hKRows hTails C hC hCeq hStrictN hStartN
  have hEdge (i : Fin (n+2)) (hi : i = 0 ∨ i = Fin.last (n+1)) :
      ∀ᵐ p ∂N, BddBelow (range (fun j => (p ⟨initialContactTime j,initialContactTime_pos j⟩).2.1 i)) ∧
        BddBelow (range (fun j => (p ⟨initialContactTime j,initialContactTime_pos j⟩).2.2.1 i)) :=
    finiteMixedEqual_edge_pushes_bddBelow A hlu hx₀.2 N (fun p => C p 0)
      hShapeN hLimit (fun j => finiteMixedEqual_sder_of_full_restarts A ν hν K
        (fun x => (hKRows x).continuation) hTails ⟨initialContactTime j,initialContactTime_pos j⟩) i hi
  have hFiniteL (i : Fin (n+2)) :
      ∀ᵐ p ∂N, BddBelow (range (fun j => (p ⟨initialContactTime j,initialContactTime_pos j⟩).2.1 i)) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (hEdge 0 (Or.inl rfl)).mono fun _ hp => hp.1
    · exact hMiddle j true
  have hFiniteU (i : Fin (n+2)) :
      ∀ᵐ p ∂N, BddBelow (range (fun j => (p ⟨initialContactTime j,initialContactTime_pos j⟩).2.2.1 i)) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (hEdge (Fin.last (n+1)) (Or.inr rfl)).mono fun _ hp => hp.2
    · exact hMiddle j false
  obtain ⟨P,hP,hSDE,hZero,hInd,hVec,hLower,hPView,hRest⟩ :=
    exists_finiteMixedEqualFullLaw_of_finite_pushes A zRef xRef (Λ h) M ν hν Q N K hKRows
      hAnchor hTails C hC hCQ hCeq hInitial hFiniteL hFiniteU
  let := hP
  have hPShape : ∀ᵐ p ∂P, p 0 = (((fun _ => x₀),Fin.cases ((p 0).1.2 0) (fun _ => x₀)),0) := by
    filter_upwards [hZero,ae_of_ae_map measurable_canonicalReflectedPositions.aemeasurable
      (hPView.symm ▸ hShape)] with p hp hEq
    exact Prod.ext hEq hp
  have hPOpen : ∀ᵐ p ∂P, (p 0).1.2 0 ∈ Ioo l x₀ :=
    ae_of_ae_map measurable_canonicalReflectedPositions.aemeasurable (hPView.symm ▸ hOpen)
  have hPPhysical : ∀ᵐ p ∂P, ∀ t : PositiveTime,
      (p t.val).1 ∈ Physical ∧ (p t.val).1.1 ∈ UpperPhysical :=
    ae_of_ae_map measurable_canonicalReflectedPositions.aemeasurable (hPView.symm ▸ hGeo)
  have hPLaw : P.map (fun p : FullPath => (p 0).1.2 0) = (q : Measure ℝ) := by
    let read (p : PositionPath) := (p 0).2 0
    have hread : Measurable read :=
      (measurable_pi_apply 0).comp (ContinuousMap.measurable_eval 0).snd
    change P.map (read ∘ canonicalReflectedPositions) = _
    rw [← Measure.map_map hread measurable_canonicalReflectedPositions,hPView]
    exact hLaw
  have hPFDD : HasEntranceFiniteDimensionalLaws
      (P.map (fun p : FullPath => puncture (canonicalReflectedPair.comp p)))
      (observe (observationIn zRef id) zRef) (fun t => Λ h ∘ₘ ν t) M := by
    change HasEntranceFiniteDimensionalLaws (P.map (puncture ∘ canonicalReflectedPositions)) _ _ _
    rwa [← Measure.map_map measurable_puncture measurable_canonicalReflectedPositions,hPView,hPuncture]
  exact ⟨hν,P,K,M,q,hP,hK,hSDE,hPShape,hPOpen,hPPhysical,hPLaw,hAC,hCDF,hInd,hVec,hLower,hM,hPFDD,hKRows,hRest⟩

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
