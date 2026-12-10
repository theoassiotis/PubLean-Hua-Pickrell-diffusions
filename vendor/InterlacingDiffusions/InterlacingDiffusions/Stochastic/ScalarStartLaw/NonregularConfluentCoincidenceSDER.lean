module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularCoincidencePushCriterion
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularCoincidenceEdgeBound
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularConfluentPushChart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularJointRestartMiddlePush
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualRankTwoKilledWeakGenerator

/-! The actual nonregular unequal determinant coincidence law solves
the original two-level reflected equation from the common interior start. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 3500000

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators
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
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k) {n : ℕ}

local notation "Xi" => interiorStrictChamber I (n+2)
local notation "Y" => interiorStrictChamber I (n+1)
local notation "S" => UnequalInitialLive I (n+1)
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "Path" => C(ℝ≥0,V)
local notation "Tail" => C(PositiveTime,V)
local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "speed" => actualPhysicalDualSpeed I a b c k
local notation "hfSpeed" => actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
local notation "L" => physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1)) speed
variable (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
local notation "hPair" => h ∘ (liveYProjection : S → ↥Y)
local notation "H" => kernelNormalizer L hPair
local notation "Λ" => @normalizedLink (↥Xi) S _ _ L
  (physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n+1)) hfSpeed) hPair

variable {v : ℝ} (hv : v ∈ I)
  (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
  (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
  (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
  (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
    (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
  (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
  (hEigen : ∀ t y, ∫⁻ y', h y' ∂actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc
    (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) t y = fellerDoobEigenvalue rate t * h y)
  (hNorm : ∀ x : interiorStrictChamber I (n+2),
    0 < kernelNormalizer
      (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1))
        (actualPhysicalDualSpeed I a b c k)) (h ∘ liveYProjection) x ∧
    kernelNormalizer
      (physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1))
        (actualPhysicalDualSpeed I a b c k)) (h ∘ liveYProjection) x < ∞)

local notation "M" =>
  actualNonregularJointDoobTransitionFamily F₀ G₀ R hNull hc hk rate h hv hLower hUpper
    Lb K hb hρ hNoise hh hPos hEigen

local notation "scalarDensity" => actualLifetimeRegularDensity F₀ R hNull hc hk

local notation "φ" => scalarLampertiPrimitive a c

private theorem unequal_coordinate_wall_cases (i : Fin (n+2)) :
    ((InterlacingWallIndices.unequal (n+1)).lower i = none ∨
      (InterlacingWallIndices.unequal (n+1)).upper i = none) ∨
    ∃ j : Fin n, (InterlacingWallIndices.unequal (n+1)).lower i = some j.castSucc ∧
      (InterlacingWallIndices.unequal (n+1)).upper i = some j.succ := by
  refine Fin.cases (Or.inl (Or.inl (InterlacingWallIndices.unequal_lower_zero _))) ?_ i
  intro k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · exact Or.inl (Or.inr (InterlacingWallIndices.unequal_upper_last _))
  · refine Or.inr ⟨j,InterlacingWallIndices.unequal_lower_succ j.castSucc,?_⟩
    rw [← Fin.castSucc_succ]
    exact InterlacingWallIndices.unequal_upper_castSucc j.succ

include hyb hNorm in
/-- For the actual unequal determinant entrances, local lower C²
allows the stopped moving-wall estimate to attach the original SDER.
The pointwise eigen-identity is derived from the killed relation. -/
theorem exists_nonregularUnequalDeterminantDoob_actualSDER_from_coincidence_of_lower_C2
    (hn : 2 ≤ n+1)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) (gX : Fin (n+2) → ℝ → ℝ)
    (hgX : ∀ j, ContDiffAt ℝ ((n+2)-1 : ℕ) (gX j) x₀)
    (hWX : derivativeDeterminant gX x₀ ≠ 0)
    (hJetX : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ ((n+2)-1 : ℕ) (fun z => scalarDensity t z y) x₀)
    (hDetX : ∀ x : Xi, ENNReal.ofReal (evaluationDeterminant gX x.val) = H x)
    (gY : Fin (n+1) → ℝ → ℝ)
    (hgY : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (gY j) x₀)
    (hgY2 : ∀ j, ContDiffAt ℝ 2 (gY j) x₀)
    (hWY : derivativeDeterminant gY x₀ ≠ 0)
    (hJetY : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ ((n+1)-1 : ℕ)
      (fun z => actualLifetimeRegularDensity G₀ R.dual hNull hc
        (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) t z y) x₀)
    (hDetY : ∀ y : Y, ENNReal.ofReal (evaluationDeterminant gY y.val) = h y)
    (z₀ : S) :
    let ν := confluentDoobDeterminantMeasure (interiorChamberReferenceMeasure volume I) scalarDensity gX rate x₀
    ∃ (P : Measure Path) (Q : Kernel Xi Path) (hP : IsProbabilityMeasure P) (hQ : IsMarkovKernel Q),
      letI := hP
      letI := hQ
      HasCanonicalReflectedSDER P a b I (InterlacingWallIndices.unequal (n+1)) ∧
      (∀ᵐ p ∂P, p 0 = (((fun _ => x₀),(fun _ => x₀)),0)) ∧
      iIndepFun (fun (i : Fin (n+2)) (p : Path) => (canonicalReflectedDriver i).comp p) P ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun p : Path => (p t).2.2.2-(p s).2.2.2) inferInstance)
        (canonicalFiltration (E := ReflectedPathValues (Fin (n+2)) (Fin (n+1))) s) P) ∧
      IndepFun (fun p : Path => canonicalReflectedDriverVector.comp p)
        (fun p : Path => canonicalReflectedLowerRow.comp p) P ∧
      (∀ᵐ p ∂P, ∀ t : PositiveTime, (p t.val).1 ∈ interlacingLiveSet (unequalInitialWeak (n+1)) I I) ∧
      HasEntranceFiniteDimensionalLaws
        (P.map (fun p : Path => puncture (canonicalReflectedPair.comp p)))
        (observe (observationIn z₀ id) z₀) (fun t => Λ ∘ₘ ν t) M ∧
      (∀ x, HasCanonicalReflectedSDER (Q x) a b I (InterlacingWallIndices.unequal (n+1))) ∧
      (∀ j, P.map (shiftCentered (initialContactTime j)) = Q ∘ₘ ν (initialContactTime j)) := by
  intro ν
  obtain ⟨N,Q,Ptail,Ppos,hN,hQ,hPtail,hPpos,hν,hEntrance,hSame,hZero,hQSDER,hTail,hProject,
    hFDD,hPhysical,hLimit,hAttach⟩ :=
    exists_nonregularUnequalDoob_coincidencePushCriterion_withAnchoredInputs
      F₀ G₀ R hNull hc hk rate h hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen
      hNorm hx₀ gX hgX hWX hJetX hDetX z₀
  let _ := hN
  let _ := hQ
  let _ := hPtail
  let _ := hPpos
  let x : Pair := ((fun _ => x₀),(fun _ => x₀))
  have hProj : N.map positiveTimeReflectedPositions = Ppos.map puncture := hProject.trans hSame.symm
  obtain ⟨A,hA,hA0,hAeq⟩ := exists_measurable_attach_positiveTimeReflectedPositions N Ppos x hProj hZero
  let T : ℝ≥0 := 1/2
  have hT : 0 < T := by norm_num [T]
  have hT₁ : T < 1 := by norm_num [T]
  have hEnt : IsKernelEntranceLaw
      (fun t => actualFellerKMDoobKernel F₀ R hNull hc hk t (fellerDoobEigenvalue rate t) H) ν := by
    intro s t hs ht
    simpa only [actualNonregularUpperDoobTransitionFamily,OneWallRegularTwoLevelStage.elapsedTransitionFamily,
      tsub_zero] using hEntrance s t hs ht
  have hPPhys : ∀ᵐ p ∂Ppos.map puncture, ∀ t : PositiveTime,
      p t ∈ interlacingLiveSet (unequalInitialWeak (n+1)) I I := by rwa [hSame]
  obtain ⟨L₁,l,u,U,Hloc,Dx,Dy,Kg,m,hLl,hlx,hxu,huU,hBig,hHloc,hRep,hGen,hDx,hDy,hKg,hm,hSlope,
    G,hG,hGfinite,hMajor⟩ :=
    exists_nonregularConfluent_lowerDeterminantPushChart
      F₀ G₀ R hNull hc hk rate h hn hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen hNorm
      hx₀ gY hgY hgY2 hWY hDetY hJetY ν hν hEnt z₀ Ppos hZero hPPhys M (fun _ _ => rfl)
      (hSame.symm ▸ hFDD) N hProj A hAeq T hT hT₁
  have hlu := hlx.le.trans hxu.le
  have hSeg : Icc l u ⊆ I := (Icc_subset_Icc hLl.le huU.le).trans hBig
  let O : Set (Fin (n+1) → ℝ) := ⋂ j, (fun r => r j) ⁻¹' Ioo L₁ U
  have hO : IsOpen O := isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (continuous_apply j)
  have hOBox (r : Fin (n+1) → ℝ) (hr : ∀ j, r j ∈ Icc l u) : r ∈ O :=
    mem_iInter.mpr fun j => ⟨hLl.trans_le (hr j).1,(hr j).2.trans_lt huU⟩
  let sensor : C(Pair,ℝ) := jointIntervalChartSensor l u
  have hInit (p : Tail) : 0 < sensor (A p 0) := by
    rw [hA0 p]
    exact (jointIntervalChartSensor_pos_iff l u x).mpr ⟨fun _ => ⟨hlx,hxu⟩,fun _ => ⟨hlx,hxu⟩⟩
  obtain ⟨d₀,hd₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (R.drift.mono hSeg)
  let D₀ : ℝ≥0 := ⟨max d₀ 0,le_max_right _ _⟩
  have hD₀ (z : ℝ) (hz : z ∈ Icc l u) : ‖b z‖ ≤ (D₀ : ℝ) :=
    (hd₀ z hz).trans (le_max_left _ _)
  let _ := hν 1 zero_lt_one
  let xRef : Xi := (nonempty_of_isProbabilityMeasure (ν 1)).some
  let zRef : NonregularUnequalStrictState I (n+1) := NonregularUnequalStrictState.ofUpper R.ordConnected xRef
  obtain ⟨J,hJ,hRows,hAllRows⟩ := exists_actualNonregularUnequalJointStartFullKernel_total
    F₀ G₀ R hNull hc hk rate h hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen z₀ zRef
  let _ := hJ
  let CEdge := ENNReal.ofReal (u-l+(T : ℝ)*(D₀ : ℝ))
  let CMid := ENNReal.ofReal ((↑(m⁻¹) : ℝ)*((φ u-φ l)/4))
  let Bnd := CEdge + CMid
  have hBnd : Bnd < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩
  let cost (p : Pair) := ENNReal.ofReal ((↑(m⁻¹) : ℝ)*physicalChartPushCost a l u Hloc (Dx+2*Dy) Kg p.2)
  have hCost : Measurable cost :=
    ((measurable_physicalChartPushCost R hlu hSeg Hloc hHloc (Dx+2*Dy) Kg).comp measurable_snd
      |>.const_mul _).ennreal_ofReal
  have hBound (lower : Bool) (i : Fin (n+2)) (j : ℕ) (z : S)
      (hz : z ∈ nonregularUnequalStrictStates I (n+1)) (hInside : 0 < sensor z.val) :
      (∫⁻ p, coincidenceStoppedPushPayoff sensor (T-initialContactTime j) lower i
        (canonicalReflectedPositionPushPaths p) ∂J z) ≤ Bnd +
        ∫⁻ p, coincidenceStoppedOccupationPayoff sensor (T-initialContactTime j) cost
          (canonicalReflectedPositionPushPaths p) ∂J z := by
    rcases unequal_coordinate_wall_cases i with hEdge | ⟨jY,hwL,hwU⟩
    · have he := nonregularJointRestartRow_lintegral_stoppedEdgePush_le
        F₀ G₀ R hNull hc hk rate h hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen
        z₀ ⟨z,hz⟩ (J z) (hRows z hz) (T-initialContactTime j) l u hSeg D₀ hD₀ hInside.le i hEdge lower
      have hTime : (↑(T-initialContactTime j) : ℝ) ≤ (T : ℝ) := by
        exact_mod_cast (tsub_le_self : T-initialContactTime j ≤ T)
      have hEdgeBound : ENNReal.ofReal (u-l+(↑(T-initialContactTime j) : ℝ)*(D₀ : ℝ)) ≤ CEdge :=
        ENNReal.ofReal_le_ofReal (add_le_add le_rfl (mul_le_mul_of_nonneg_right hTime D₀.coe_nonneg))
      exact he.trans (hEdgeBound.trans ((le_self_add : CEdge ≤ Bnd).trans le_self_add))
    · have he := nonregularJointRestartRow_lintegral_stoppedMiddlePush_le
        F₀ G₀ R hNull hc hk rate h hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen
        z₀ ⟨z,hz⟩ (J z) (hRows z hz) (T-initialContactTime j) l u hlu hSeg hInside.le
        Hloc hHloc O hO hOBox (fun v hv => hRep v (fun i => mem_iInter.mp hv i)) hGen
        Dx Dy Kg m hDx hDy hKg hm hSlope i jY hwL hwU lower
      exact he.trans (add_le_add (le_add_self : CMid ≤ Bnd) le_rfl)
  obtain ⟨terminalL,terminalU,C,hL,hU,hC,hLBound,hUBound⟩ :=
    nonregularPositiveTimeFull_chartTerminal_uniform_pushBounds
      F₀ G₀ R hNull hc hk rate h hv hLower hUpper Lb K hb hρ hNoise hh hPos hEigen hNorm
      z₀ ν hν Q Ptail N hQSDER hTail hProject hFDD hPhysical J hRows hAllRows
      sensor T hT A hA hInit hAeq (fun _ _ => Bnd) (fun _ _ => hBnd)
      (fun _ _ => cost) (fun _ _ => hCost) (fun _ _ => G) (fun _ _ => hG)
      (fun _ _ => hGfinite) (fun _ _ => hMajor) hBound
  obtain ⟨F,hF,hFSder,hF0,hCoordInd,hVector,hInd,hRestart⟩ :=
    hAttach terminalL terminalU hL hU C hC hLBound hUBound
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

include hyb hNorm in
/-- The actual nonregular unequal coincidence law in every lower rank
at least two under the literal source determinant data. In lower rank
two, smoothness follows from the actual all-time killed eigenrelation;
higher ranks obtain it from the source jets. Both individual original
regulators are finite through the common start. -/
theorem exists_nonregularUnequalDeterminantDoob_actualSDER_from_coincidence
    (hn : 2 ≤ n+1)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) (gX : Fin (n+2) → ℝ → ℝ)
    (hgX : ∀ j, ContDiffAt ℝ ((n+2)-1 : ℕ) (gX j) x₀)
    (hWX : derivativeDeterminant gX x₀ ≠ 0)
    (hJetX : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ ((n+2)-1 : ℕ) (fun z => scalarDensity t z y) x₀)
    (hDetX : ∀ x : Xi, ENNReal.ofReal (evaluationDeterminant gX x.val) = H x)
    (gY : Fin (n+1) → ℝ → ℝ)
    (hgY : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (gY j) x₀)
    (hWY : derivativeDeterminant gY x₀ ≠ 0)
    (hJetY : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ ((n+1)-1 : ℕ)
      (fun z => actualLifetimeRegularDensity G₀ R.dual hNull hc
        (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) t z y) x₀)
    (hDetY : ∀ y : Y, ENNReal.ofReal (evaluationDeterminant gY y.val) = h y)
    (z₀ : S) :
    let ν := confluentDoobDeterminantMeasure (interiorChamberReferenceMeasure volume I) scalarDensity gX rate x₀
    ∃ (P : Measure Path) (Q : Kernel Xi Path) (hP : IsProbabilityMeasure P) (hQ : IsMarkovKernel Q),
      letI := hP
      letI := hQ
      HasCanonicalReflectedSDER P a b I (InterlacingWallIndices.unequal (n+1)) ∧
      (∀ᵐ p ∂P, p 0 = (((fun _ => x₀),(fun _ => x₀)),0)) ∧
      iIndepFun (fun (i : Fin (n+2)) (p : Path) => (canonicalReflectedDriver i).comp p) P ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun p : Path => (p t).2.2.2-(p s).2.2.2) inferInstance)
        (canonicalFiltration (E := ReflectedPathValues (Fin (n+2)) (Fin (n+1))) s) P) ∧
      IndepFun (fun p : Path => canonicalReflectedDriverVector.comp p)
        (fun p : Path => canonicalReflectedLowerRow.comp p) P ∧
      (∀ᵐ p ∂P, ∀ t : PositiveTime, (p t.val).1 ∈ interlacingLiveSet (unequalInitialWeak (n+1)) I I) ∧
      HasEntranceFiniteDimensionalLaws
        (P.map (fun p : Path => puncture (canonicalReflectedPair.comp p)))
        (observe (observationIn z₀ id) z₀) (fun t => Λ ∘ₘ ν t) M ∧
      (∀ x, HasCanonicalReflectedSDER (Q x) a b I (InterlacingWallIndices.unequal (n+1))) ∧
      (∀ j, P.map (shiftCentered (initialContactTime j)) = Q ∘ₘ ν (initialContactTime j)) := by
  have hgY2 : ∀ j, ContDiffAt ℝ 2 (gY j) x₀ := by
    by_cases hTwo : n = 1
    · subst n
      have hA (j : Fin 2) : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 1 (gY j) x :=
        (hgY j).eventually (by norm_num)
      have hAll : {x : ℝ | ∀ j, ContDiffAt ℝ 1 (gY j) x} ∈ 𝓝 x₀ := eventually_all.mpr hA
      obtain ⟨O,hSub,hO,hxO⟩ := mem_nhds_iff.mp hAll
      exact actualRankTwoEvaluationColumns_contDiffAt G₀ R.dual hNull hc
        (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
        (hO.inter R.isOpen) inter_subset_right rate gY
        (fun j x hx => (hSub hx.1 j).continuousAt.continuousWithinAt) h hh
        (fun y => (hPos y).1) hDetY hEigen ⟨hxO,hx₀⟩
    · intro j
      apply (hgY j).of_le
      exact_mod_cast (show 2 ≤ (n+1)-1 by omega)
  exact exists_nonregularUnequalDeterminantDoob_actualSDER_from_coincidence_of_lower_C2
    F₀ G₀ R hNull hc hk rate h hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen hNorm
    hn hx₀ gX hgX hWX hJetX hDetX gY hgY hgY2 hWY hJetY hDetY z₀

end InterlacingDiffusions.Stochastic.ScalarStartLaw
