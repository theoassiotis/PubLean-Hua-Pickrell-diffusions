module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularConfluentFullPath
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularConfluentStoppedRestart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularConfluentAttach
public import InterlacingDiffusions.Stochastic.TwoRegularCanonicalEdgePush
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularConfluentPushChart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularFellerLowerChartGenerator
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointRestartMiddlePush
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualRankTwoKilledWeakGenerator

/-! The original unequal two-wall equation through the common interior
start in every lower rank at least two. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option Elab.async false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage

open ScalarStartLaw ScalarTwoRegularSiegmundFamily TwoRegularJointStage ContinuousPathHorizon PositiveTimePathLaw
open Reflection (initialContactTime initialContactTime_pos initialContactTime_antitone initialContactTime_tendsto)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {W : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind W) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  {c : ℝ} {E : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily W.diffusion W.dualDrift E hB ℱ hBa hind) (hc : c ∈ Ioo l u)
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  {n : ℕ}

local notation "Interior" => Ioo l u
local notation "Xi" => interiorStrictChamber Interior (n+2)
local notation "Y" => interiorStrictChamber Interior (n+1)
local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)
local notation "H" => actualTwoRegularUnequalNormalizer a b l u c n
local notation "Λ" => actualTwoRegularUnequalNormalizedLink a b l u c n
local notation "η" => fellerDoobEigenvalue
local notation "Kdual" => actualFellerKMKernel (n := n+1) G (dualInteriorRegular (E := W)) hNull hc
  (one_div_pos.mpr (mul_pos (W.regular.positive c (mem_univ c)) one_pos))
local notation "J" => F.actualTwoRegularUnequalYDoobKernel (n := n+1) hlu hNull L hb R G hc
local notation "density" => F.twoRegularConfluentScalarDensity hlu hNull L hb R
local notation "ref" => interiorChamberReferenceMeasure (n := n+2) volume Interior

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "Path" => C(ℝ≥0,V)
local notation "NPath" => C(PositiveTime,V)
local notation "w" => InterlacingWallIndices.unequal (n+1)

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

include Dₗ Dᵤ hρ hNoise in
/-- The actual unequal determinant entrance has the original two-wall
SDER from the common interior start. The lower regularity at rank two
and the physical generator on the stopped chart follow from the actual
all-time killed eigenrelation. -/
theorem exists_twoRegularUnequalDeterminantDoob_actualSDER_from_coincidence
    (hn : 2 ≤ n+1)
    {Cd : ℝ≥0} (hDual : LipschitzOnWith Cd (fun z => deriv a z-b z) Interior)
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ⊤)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ⊤)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Interior) (gX : Fin (n+2) → ℝ → ℝ)
    (hgX : ∀ j, ContDiffAt ℝ ((n+2)-1 : ℕ) (gX j) x₀)
    (hWX : derivativeDeterminant gX x₀ ≠ 0)
    (hJetX : ∀ t > 0, ∀ y ∈ Interior, ContDiffAt ℝ ((n+2)-1 : ℕ) (fun z => F.reflectedLebesgueDensity hlu hNull L hb R t z y) x₀)
    (hDetX : ∀ x : Xi, ENNReal.ofReal (evaluationDeterminant gX x.val) = H h x)
    (gY : Fin (n+1) → ℝ → ℝ)
    (hgY : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (gY j) x₀)
    (hWY : derivativeDeterminant gY x₀ ≠ 0)
    (hJetY : ∀ t > 0, ∀ y ∈ Interior, ContDiffAt ℝ ((n+1)-1 : ℕ)
      (fun z => actualLifetimeRegularDensity G (dualInteriorRegular (E := W)) hNull hc
        (one_div_pos.mpr (mul_pos (W.regular.positive c (mem_univ c)) one_pos)) t z y) x₀)
    (hDetY : ∀ y : Y, ENNReal.ofReal (evaluationDeterminant gY y.val) = h y)
    (z₀ : Live) :
    let ν := confluentDoobDeterminantMeasure ref density gX rate x₀
    let β := fun t => Λ h ∘ₘ ν t
    ∃ (P : Measure Path) (A : Kernel Live Path) (M : MarkovTransitionFamily Live)
      (hP : IsProbabilityMeasure P) (hA : IsMarkovKernel A),
      letI := hP
      letI := hA
      HasCanonicalTwoRegularReflectedSDER P a b l u w ∧
      (∀ᵐ p ∂P, p 0 = (((fun _ => x₀),(fun _ => x₀)),0)) ∧
      iIndepFun (fun (i : Fin (n+2)) (p : Path) => (canonicalReflectedDriver i).comp p) P ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun p : Path => (p t).2.2.2-(p s).2.2.2) inferInstance)
        (canonicalFiltration s) P) ∧
      IndepFun (fun p : Path => canonicalReflectedDriverVector.comp p)
        (fun p => canonicalReflectedLowerRow.comp p) P ∧
      (∀ᵐ p ∂P, ∀ t : PositiveTime, (p t.val).1 ∈ Live) ∧
      (∀ s t, M.kernel s t = J (t-s) (η rate (t-s)) h) ∧
      HasEntranceFiniteDimensionalLaws (P.map (fun p : Path => puncture (canonicalReflectedPair.comp p)))
        (observe (observationIn z₀ id) z₀) β M ∧
      (∀ z ∈ twoRegularUnequalStrictStates l u n, TwoRegularUnequalJointRestartRow a b z₀ z M (A z)) ∧
      (∀ j, P.map (shiftCentered (initialContactTime j)) = A ∘ₘ β (initialContactTime j)) := by
  intro ν β
  obtain ⟨hν,A,Q,N,M,hA,hN,hQ,hInit,hM,hRows,hTotal,hPhysical,hLaw,hAnchor,hTails,hView⟩ :=
    exists_twoRegularUnequalDoob_positiveTime_full_anchored F hlu hNull L hb R Dₗ Dᵤ G hc hρ hNoise hDual rate h hh hPosFin hEigen hH hx₀ gX hgX hWX hJetX hDetX z₀
  let := hA
  let := hN
  let := hQ
  let : IsMarkovKernel (Λ h) := actualTwoRegularUnequalNormalizedLink_isMarkov h hh hH
  have hβ (t : ℝ≥0) (ht : 0 < t) : IsProbabilityMeasure (β t) := by
    let := hν t ht
    exact inferInstanceAs (IsProbabilityMeasure (Λ h ∘ₘ ν t))
  have hβStrict (t : ℝ≥0) (_ : 0 < t) :
      ∀ᵐ z ∂β t, z ∈ twoRegularUnequalStrictStates l u n := by
    exact Measure.ae_comp_of_ae_ae (measurableSet_twoRegularUnequalStrictStates l u n)
      (ae_of_all _ (ae_twoRegularUnequalNormalizedLink_strict R hc h hh))
  have hShift (t : ℝ≥0) : entranceShiftTransitions M t = M :=
    entranceShiftTransitions_eq_of_elapsed_family M (fun s => J s (η rate s) h) hM t
  let x : Pair := ((fun _ => x₀),(fun _ => x₀))
  obtain ⟨Ppos,hPpos,hA0,hAeq⟩ :=
    exists_measurable_attach_positiveTimeReflectedPositions N Q x hView hInit
  have hgY2 : ∀ j, ContDiffAt ℝ 2 (gY j) x₀ := by
    by_cases hTwo : n = 1
    · subst n
      have hA (j : Fin 2) : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 1 (gY j) x :=
        (hgY j).eventually (by norm_num)
      have hAll : {x : ℝ | ∀ j, ContDiffAt ℝ 1 (gY j) x} ∈ 𝓝 x₀ := eventually_all.mpr hA
      obtain ⟨O,hSub,hO,hxO⟩ := mem_nhds_iff.mp hAll
      exact actualRankTwoEvaluationColumns_contDiffAt G (dualInteriorRegular (E := W)) hNull hc
        (one_div_pos.mpr (mul_pos (W.regular.positive c (mem_univ c)) one_pos))
        (hO.inter R.isOpen) inter_subset_right rate gY
        (fun j x hx => (hSub hx.1 j).continuousAt.continuousWithinAt) h hh
        (fun y => (hPosFin y).1) hDetY hEigen ⟨hxO,hx₀⟩
    · intro j
      apply (hgY j).of_le
      exact_mod_cast (show 2 ≤ (n+1)-1 by omega)
  let T : ℝ≥0 := 1/2
  have hT : 0 < T := by norm_num [T]
  have hT₁ : T < 1 := by norm_num [T]
  obtain ⟨L₁,l₁,r,U,Hloc,Dx,Dy,Kg,m,hLl,hlx,hxr,hrU,hBig,hHloc,hRep,hGen,hDx,hDy,hKg,hm,hSlope,
    major,hMajorMeas,hMajorFinite,hMajor⟩ :=
    exists_twoRegularConfluent_lowerDeterminantPushChart_of_generator
      F hlu hNull L hb R G hc hn hDual hx₀ gY rate hgY hgY2 hWY hJetY
      h hh hPosFin hDetY hEigen z₀ β hβ Q hInit hPhysical M hM hLaw
      (actualTwoRegularLowerChartGenerator_eq_eigen_of_killed_eigenrelation F hlu hNull L hb R
        Dₗ Dᵤ G hc hρ hNoise Cd hDual rate h hh hPosFin hEigen z₀)
      N hView Ppos hAeq T hT hT₁
  have hlr := hlx.le.trans hxr.le
  have hSeg : Icc l₁ r ⊆ Interior := (Icc_subset_Icc hLl.le hrU.le).trans hBig
  let O : Set (Fin (n+1) → ℝ) := ⋂ j, (fun y => y j) ⁻¹' Ioo L₁ U
  have hO : IsOpen O := isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (continuous_apply j)
  have hOBox (y : Fin (n+1) → ℝ) (hy : ∀ j, y j ∈ Icc l₁ r) : y ∈ O :=
    mem_iInter.mpr fun j => ⟨hLl.trans_le (hy j).1,(hy j).2.trans_lt hrU⟩
  let sensor : C(Pair,ℝ) := jointIntervalChartSensor l₁ r
  have hIn (p : NPath) : 0 < sensor (Ppos p 0) := by
    rw [hA0 p]
    exact (jointIntervalChartSensor_pos_iff l₁ r x).mpr ⟨fun _ => ⟨hlx,hxr⟩,fun _ => ⟨hlx,hxr⟩⟩
  obtain ⟨d₀,hd₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (R.drift.mono hSeg)
  let D₀ : ℝ≥0 := ⟨max d₀ 0,le_max_right _ _⟩
  have hD₀ (z : ℝ) (hz : z ∈ Icc l₁ r) : ‖b z‖ ≤ (D₀ : ℝ) :=
    (hd₀ z hz).trans (le_max_left _ _)
  let ϕ := scalarLampertiPrimitive a c
  let CEdge := ENNReal.ofReal (r-l₁+(T : ℝ)*(D₀ : ℝ))
  let CMid := ENNReal.ofReal ((↑(m⁻¹) : ℝ)*((ϕ r-ϕ l₁)/4))
  let Bnd := CEdge + CMid
  have hBnd : Bnd < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩
  let cost (p : Pair) := ENNReal.ofReal ((↑(m⁻¹) : ℝ)*physicalChartPushCost a l₁ r Hloc (Dx+2*Dy) Kg p.2)
  have hCost : Measurable cost :=
    ((measurable_physicalChartPushCost R hlr hSeg Hloc hHloc (Dx+2*Dy) Kg).comp measurable_snd
      |>.const_mul _).ennreal_ofReal
  have hBound (lower : Bool) (i : Fin (n+2)) (j : ℕ) (z : Live)
      (hz : z ∈ twoRegularUnequalStrictStates l u n) (hInside : 0 < sensor z.val) :
      (∫⁻ p, coincidenceStoppedPushPayoff sensor (T-initialContactTime j) lower i
        (canonicalReflectedPositionPushPaths p) ∂A z) ≤ Bnd +
        ∫⁻ p, coincidenceStoppedOccupationPayoff sensor (T-initialContactTime j) cost
          (canonicalReflectedPositionPushPaths p) ∂A z := by
    rcases unequal_coordinate_wall_cases i with hEdge | ⟨jY,hwL,hwU⟩
    · let := (hRows z hz).probability
      have hStart : ∀ᵐ p ∂A z, 0 ≤ sensor (p 0).1 :=
        (hRows z hz).initial.mono fun p hp => by
          rw [hp]
          exact hInside.le
      have he := lintegral_twoRegularCanonicalChartEdgePush_le R (A z) (hRows z hz).sder
        (T-initialContactTime j) l₁ r hSeg hStart D₀ hD₀ i hEdge lower
      have hTime : (↑(T-initialContactTime j) : ℝ) ≤ (T : ℝ) := by
        exact_mod_cast (tsub_le_self : T-initialContactTime j ≤ T)
      have hEdgeBound : ENNReal.ofReal (r-l₁+(↑(T-initialContactTime j) : ℝ)*(D₀ : ℝ)) ≤ CEdge :=
        ENNReal.ofReal_le_ofReal (add_le_add le_rfl (mul_le_mul_of_nonneg_right hTime D₀.coe_nonneg))
      exact he.trans (hEdgeBound.trans ((le_self_add : CEdge ≤ Bnd).trans le_self_add))
    · have he := twoRegularJointRestartRow_lintegral_stoppedMiddlePush_le
        F hlu hNull L hb R Dₗ Dᵤ G hc hρ hNoise Cd hDual
        rate h hh hPosFin hEigen hz hM (hRows z hz) (T-initialContactTime j) l₁ r hlr hSeg
        Hloc hHloc O hO hOBox (fun y hy => hRep y (fun i => mem_iInter.mp hy i)) hGen
        Dx Dy Kg m hDx hDy hKg hm hSlope i jY hwL hwU lower
      exact he.trans (add_le_add (le_add_self : CMid ≤ Bnd) le_rfl)
  obtain ⟨terminalL,terminalU,C,hL,hU,hC,hLBound,hUBound⟩ :=
    twoRegularPositiveTimeFull_chartTerminal_uniform_pushBounds W hlu z₀ β hβ hβStrict
      (Q.map puncture) N hView hPhysical M hShift hLaw A hRows hTotal hTails
      sensor T hT Ppos hPpos hIn hAeq (fun _ _ => Bnd) (fun _ _ => hBnd)
      (fun _ _ => cost) (fun _ _ => hCost) (fun _ _ => major) (fun _ _ => hMajorMeas)
      (fun _ _ => hMajorFinite) (fun _ _ => hMajor) hBound
  obtain ⟨P,hP,hSDER,hInitP,hInd,hVec,hLower,hGeo,hFDD,hRest⟩ :=
    exists_twoRegularUnequalFullLaw_of_uniform_pushBounds W z₀ β hβ hβStrict
      Q N hView hPhysical M hLaw A hRows hTotal hAnchor hTails hx₀ hInit
      terminalL terminalU hL hU C hC hLBound hUBound
  exact ⟨P,A,M,hP,hA,hSDER,hInitP,hInd,hVec,hLower,hGeo,hM,hFDD,hRows,hRest⟩

end InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
