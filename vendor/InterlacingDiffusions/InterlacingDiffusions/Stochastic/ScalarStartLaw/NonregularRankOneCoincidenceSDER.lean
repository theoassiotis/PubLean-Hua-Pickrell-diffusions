module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularCoincidencePushCriterion
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularCoincidenceEdgeBound
public import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartLowerChart

/-! The actual nonregular unequal (2,1) coincidence entrance solves the
original reflected SDE from time zero. Both upper coordinates are edges,
so the physical push bound uses only the original upper equations. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1900000

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon PositiveTimePathLaw
open Reflection (initialContactTime initialContactTime_pos)

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "Xi" => interiorStrictChamber I 2
local notation "Y" => interiorStrictChamber I 1
local notation "S" => UnequalInitialLive I 1
local notation "V" => ReflectedPathValues (Fin 2) (Fin 1)
local notation "Path" => C(ℝ≥0,V)
local notation "Tail" => C(PositiveTime,V)
local notation "Pair" => (Fin 2 → ℝ) × (Fin 1 → ℝ)
local notation "speed" => actualPhysicalDualSpeed I a b c k
local notation "hfSpeed" => actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
local notation "L" => physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing 1) speed
variable (rate : ℝ) (h : interiorStrictChamber I 1 → ℝ≥0∞)
local notation "hPair" => h ∘ (liveYProjection : S → ↥Y)
local notation "H" => kernelNormalizer L hPair
local notation "Λ" => @normalizedLink (↥Xi) S _ _ L
  (physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing 1) hfSpeed) hPair

variable {v : ℝ} (hv : v ∈ I)
  (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
  (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
  (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
  (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
    (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
  (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
  (hEigen : ∀ t y, ∫⁻ y', h y' ∂actualFellerKMKernel (n := 1) G₀ R.dual hNull hc
    (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) t y = fellerDoobEigenvalue rate t * h y)
  (hNorm : ∀ x : interiorStrictChamber I 2,
    0 < kernelNormalizer
      (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing 1)
        (actualPhysicalDualSpeed I a b c k)) (h ∘ liveYProjection) x ∧
    kernelNormalizer
      (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing 1)
        (actualPhysicalDualSpeed I a b c k)) (h ∘ liveYProjection) x < ∞)

local notation "M" =>
  actualNonregularJointDoobTransitionFamily F₀ G₀ R hNull hc hk rate h hv hLower hUpper
    Lb K hb hρ hNoise hh hPos hEigen

local notation "scalarDensity" => actualLifetimeRegularDensity F₀ R hNull hc hk

include hyb hNorm in
/-- The rank-one lower row requires no differentiability of its positive
killed eigenfunction for the two physical regulator estimates. The actual
coincidence law retains its determinant entrance and joint finite-dimensional
laws, the original upper Brownian drivers and their independence of Y. -/
theorem exists_nonregularUnequalRankOneDoob_actualSDER_from_coincidence
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) (g : Fin 2 → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ 1 (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ 1 (fun z => scalarDensity t z y) x₀)
    (hDet : ∀ x : Xi, ENNReal.ofReal (evaluationDeterminant g x.val) = H x)
    (z₀ : S) :
    let ν := confluentDoobDeterminantMeasure (interiorChamberReferenceMeasure volume I) scalarDensity g rate x₀
    ∃ (P : Measure Path) (Q : Kernel Xi Path) (hP : IsProbabilityMeasure P) (hQ : IsMarkovKernel Q),
      letI := hP
      letI := hQ
      HasCanonicalReflectedSDER P a b I (InterlacingWallIndices.unequal 1) ∧
      (∀ᵐ p ∂P, p 0 = (((fun _ => x₀),(fun _ => x₀)),0)) ∧
      iIndepFun (fun (i : Fin 2) (p : Path) => (canonicalReflectedDriver i).comp p) P ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun p : Path => (p t).2.2.2-(p s).2.2.2) inferInstance)
        (canonicalFiltration (E := ReflectedPathValues (Fin 2) (Fin 1)) s) P) ∧
      IndepFun (fun p : Path => canonicalReflectedDriverVector.comp p)
        (fun p : Path => canonicalReflectedLowerRow.comp p) P ∧
      (∀ᵐ p ∂P, ∀ t : PositiveTime, (p t.val).1 ∈ interlacingLiveSet (unequalInitialWeak 1) I I) ∧
      HasEntranceFiniteDimensionalLaws
        (P.map (fun p : Path => puncture (canonicalReflectedPair.comp p)))
        (observe (observationIn z₀ id) z₀) (fun t => Λ ∘ₘ ν t) M ∧
      (∀ x : Xi, letI : IsProbabilityMeasure (Q x) := hQ.isProbabilityMeasure x
        HasCanonicalReflectedSDER (Q x) a b I (InterlacingWallIndices.unequal 1)) ∧
      (∀ j, P.map (shiftCentered (initialContactTime j)) = Q ∘ₘ ν (initialContactTime j)) := by
  intro ν
  obtain ⟨N,Q,Ptail,Ppos,hN,hQ,hPtail,hPpos,hν,hEntrance,hSame,hZero,hQSDER,hTail,hProject,
    hFDD,hPhysical,hLimit,hAttach⟩ :=
    exists_nonregularUnequalDoob_coincidencePushCriterion_withAnchoredInputs (n := 0)
      F₀ G₀ R hNull hc hk rate h hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen
      hNorm hx₀ g hg hW hJet hDet z₀
  let _ := hN
  let _ := hQ
  let _ := hPtail
  let _ := hPpos
  let x : Pair := ((fun _ => x₀),(fun _ => x₀))
  obtain ⟨A,hA,hA0,hAeq⟩ := exists_measurable_attach_positiveTimeReflectedPositions N Ppos x
    (hProject.trans hSame.symm) hZero
  obtain ⟨q,hq⟩ := E.covers x₀ hx₀
  let l := E.lower q
  let u := E.upper q
  have hSeg : Icc l u ⊆ I := E.inside q
  let sensor : C(Pair,ℝ) := jointIntervalChartSensor l u
  have hInit (p : Tail) : 0 < sensor (A p 0) := by
    rw [hA0 p]
    exact (jointIntervalChartSensor_pos_iff l u x).mpr ⟨fun _ => hq,fun _ => hq⟩
  obtain ⟨d,hd⟩ := isCompact_Icc.exists_bound_of_continuousOn (R.drift.mono hSeg)
  let D : ℝ≥0 := ⟨max d 0,le_max_right _ _⟩
  have hD (z : ℝ) (hz : z ∈ Icc l u) : ‖b z‖ ≤ (D : ℝ) :=
    (hd z hz).trans (le_max_left _ _)
  let _ := hν 1 zero_lt_one
  let xRef : Xi := (nonempty_of_isProbabilityMeasure (ν 1)).some
  let zRef : NonregularUnequalStrictState I 1 := NonregularUnequalStrictState.ofUpper R.ordConnected xRef
  obtain ⟨J,hJ,hRows,hAllRows⟩ := exists_actualNonregularUnequalJointStartFullKernel_total (n := 0)
    F₀ G₀ R hNull hc hk rate h hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen z₀ zRef
  let _ := hJ
  let T : ℝ≥0 := 1
  have hT : 0 < T := zero_lt_one
  let Bnd := ENNReal.ofReal (u-l+(T : ℝ)*(D : ℝ))
  let terminal (lower : Bool) (i : Fin 2) (p : Tail) :=
    physicalPushValue lower i (p (coincidenceChartTerminalTime sensor T hT A hInit p))
  have hTerminal (lower : Bool) (i : Fin 2) : Measurable (terminal lower i) :=
    measurable_physicalPush_coincidenceChartTerminal sensor T hT A hA hInit lower i
  have hWall (i : Fin 2) :
      (InterlacingWallIndices.unequal 1).lower i = none ∨
        (InterlacingWallIndices.unequal 1).upper i = none := by
    fin_cases i
    · exact Or.inl (InterlacingWallIndices.unequal_lower_zero 1)
    · exact Or.inr (InterlacingWallIndices.unequal_upper_last 1)
  have hBound (s : PositiveTime) (lower : Bool) (i : Fin 2) :
      (∫⁻ p, ENNReal.ofReal (terminal lower i p - physicalPushValue lower i (p s)) ∂N) ≤ Bnd := by
    exact nonregularPositiveTimeFull_chartTerminal_edgePushBound (n := 0)
      F₀ G₀ R hNull hc hk rate h hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen hNorm
      z₀ ν hν Q Ptail N hQSDER hTail hProject hFDD hPhysical J hRows hAllRows
      l u hSeg D hD T hT A hA hInit hAeq s lower i (hWall i)
  obtain ⟨F,hF,hFSder,hF0,hCoordInd,hVector,hInd,hRestart⟩ := hAttach (terminal true) (terminal false)
    (hTerminal true) (hTerminal false) (fun _ => Bnd) (fun _ => ENNReal.ofReal_lt_top)
    (fun i j => by
      simpa only [physicalPushValue,physicalPushCoordinate,ite_true,ContinuousMap.coe_mk] using
        hBound ⟨initialContactTime j,initialContactTime_pos j⟩ true i)
    (fun i j => by
      simpa only [physicalPushValue,physicalPushCoordinate,Bool.false_eq_true,ite_false,ContinuousMap.coe_mk] using
        hBound ⟨initialContactTime j,initialContactTime_pos j⟩ false i)
  let P := N.map F
  have hP : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  let Read (p : Path) := puncture (canonicalReflectedPair.comp p)
  have hRead : Measurable Read := measurable_puncture.comp measurable_canonicalReflectedPositions
  have hPView : P.map Read = Ptail := by
    rw [show P = N.map F from rfl,Measure.map_map hRead hF,← hProject]
    apply Measure.map_congr
    filter_upwards [hF0] with p hp
    apply ContinuousMap.ext
    intro t
    exact hp.2 t
  refine ⟨P,Q,hP,hQ,hFSder,?_,hCoordInd,hVector,hInd,?_,?_,hQSDER,hRestart⟩
  · apply (ae_map_iff hF.aemeasurable (measurableSet_eq_fun
      (ContinuousMap.measurable_eval 0) measurable_const)).2
    exact hF0.mono fun _ hp => hp.1
  · exact ae_of_ae_map hRead.aemeasurable (hPView.symm ▸ hPhysical)
  · change HasEntranceFiniteDimensionalLaws (P.map Read) _ _ _
    rwa [hPView]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
