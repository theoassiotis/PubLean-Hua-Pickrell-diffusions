module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularConfluentFullPath
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularConfluentStoppedRestart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularConfluentAttach
public import InterlacingDiffusions.Stochastic.TwoRegularCanonicalEdgePush

/-! The original unequal two-wall equation through the common interior
start at lower rank one. -/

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

local notation "Interior" => Ioo l u
local notation "Xi" => interiorStrictChamber Interior 2
local notation "Y" => interiorStrictChamber Interior 1
local notation "Pair" => (Fin 2 → ℝ) × (Fin 1 → ℝ)
local notation "Live" => twoRegularUnequalBlockLiveSet l u 1
local notation "H" => actualTwoRegularUnequalNormalizer a b l u c 0
local notation "Λ" => actualTwoRegularUnequalNormalizedLink a b l u c 0
local notation "η" => fellerDoobEigenvalue
local notation "Kdual" => actualFellerKMKernel (n := 1) G (dualInteriorRegular (E := W)) hNull hc
  (one_div_pos.mpr (mul_pos (W.regular.positive c (mem_univ c)) one_pos))
local notation "J" => F.actualTwoRegularUnequalYDoobKernel (n := 1) hlu hNull L hb R G hc
local notation "density" => F.twoRegularConfluentScalarDensity hlu hNull L hb R
local notation "ref" => interiorChamberReferenceMeasure (n := 2) volume Interior

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace
local notation "V" => ReflectedPathValues (Fin 2) (Fin 1)
local notation "Path" => C(ℝ≥0,V)
local notation "NPath" => C(PositiveTime,V)
local notation "w" => InterlacingWallIndices.unequal 1

include Dₗ Dᵤ hρ hNoise in
/-- Both regular reflecting endpoints are allowed in the original
unequal coincidence equation with a positive finite rank-one weight. -/
theorem exists_twoRegularUnequalRankOneDoob_actualSDER_from_coincidence
    {Cd : ℝ≥0} (hDual : LipschitzOnWith Cd (fun z => deriv a z-b z) Interior)
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ⊤)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ⊤)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Interior) (g : Fin 2 → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ 1 (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ Interior, ContDiffAt ℝ 1 (fun z => F.reflectedLebesgueDensity hlu hNull L hb R t z y) x₀)
    (hDet : ∀ x : Xi, ENNReal.ofReal (evaluationDeterminant g x.val) = H h x)
    (z₀ : Live) :
    let ν := confluentDoobDeterminantMeasure ref density g rate x₀
    let β := fun t => Λ h ∘ₘ ν t
    ∃ (P : Measure Path) (A : Kernel Live Path) (M : MarkovTransitionFamily Live)
      (hP : IsProbabilityMeasure P) (hA : IsMarkovKernel A),
      letI := hP
      letI := hA
      HasCanonicalTwoRegularReflectedSDER P a b l u w ∧
      (∀ᵐ p ∂P, p 0 = (((fun _ => x₀),(fun _ => x₀)),0)) ∧
      iIndepFun (fun (i : Fin 2) (p : Path) => (canonicalReflectedDriver i).comp p) P ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun p : Path => (p t).2.2.2-(p s).2.2.2) inferInstance)
        (canonicalFiltration s) P) ∧
      IndepFun (fun p : Path => canonicalReflectedDriverVector.comp p)
        (fun p => canonicalReflectedLowerRow.comp p) P ∧
      (∀ᵐ p ∂P, ∀ t : PositiveTime, (p t.val).1 ∈ Live) ∧
      (∀ s t, M.kernel s t = J (t-s) (η rate (t-s)) h) ∧
      HasEntranceFiniteDimensionalLaws (P.map (fun p : Path => puncture (canonicalReflectedPair.comp p)))
        (observe (observationIn z₀ id) z₀) β M ∧
      (∀ z ∈ twoRegularUnequalStrictStates l u 0, TwoRegularUnequalJointRestartRow a b z₀ z M (A z)) ∧
      (∀ j, P.map (shiftCentered (initialContactTime j)) = A ∘ₘ β (initialContactTime j)) := by
  intro ν β
  obtain ⟨hν,A,Q,N,M,hA,hN,hQ,hInit,hM,hRows,hTotal,hPhysical,hLaw,hAnchor,hTails,hView⟩ :=
    exists_twoRegularUnequalDoob_positiveTime_full_anchored F hlu hNull L hb R Dₗ Dᵤ G hc hρ hNoise hDual rate h hh hPosFin hEigen hH hx₀ g hg hW hJet hDet z₀
  let := hA
  let := hN
  let : IsMarkovKernel (Λ h) := actualTwoRegularUnequalNormalizedLink_isMarkov h hh hH
  have hβ (t : ℝ≥0) (ht : 0 < t) : IsProbabilityMeasure (β t) := by
    let := hν t ht
    exact inferInstanceAs (IsProbabilityMeasure (Λ h ∘ₘ ν t))
  have hβStrict (t : ℝ≥0) (_ : 0 < t) :
      ∀ᵐ z ∂β t, z ∈ twoRegularUnequalStrictStates l u 0 := by
    exact Measure.ae_comp_of_ae_ae (measurableSet_twoRegularUnequalStrictStates l u 0)
      (ae_of_all _ (ae_twoRegularUnequalNormalizedLink_strict R hc h hh))
  have hShift (t : ℝ≥0) : entranceShiftTransitions M t = M :=
    entranceShiftTransitions_eq_of_elapsed_family M (fun s => J s (η rate s) h) hM t
  let x : Pair := ((fun _ => x₀),(fun _ => x₀))
  obtain ⟨Ppos,hPpos,hA0,hAeq⟩ :=
    exists_measurable_attach_positiveTimeReflectedPositions N Q x hView hInit
  obtain ⟨q,hq⟩ := E.covers x₀ hx₀
  let l₁ := E.lower q
  let r := E.upper q
  have hSeg : Icc l₁ r ⊆ Interior := E.inside q
  let sensor : C(Pair,ℝ) := jointIntervalChartSensor l₁ r
  have hIn (p : NPath) : 0 < sensor (Ppos p 0) := by
    rw [hA0 p]
    exact (jointIntervalChartSensor_pos_iff l₁ r x).mpr ⟨fun _ => hq,fun _ => hq⟩
  obtain ⟨d,hd⟩ := isCompact_Icc.exists_bound_of_continuousOn (R.drift.mono hSeg)
  let d₀ : ℝ≥0 := ⟨max d 0,le_max_right _ _⟩
  have hd₀ (s : ℝ) (hs : s ∈ Icc l₁ r) : ‖b s‖ ≤ (d₀ : ℝ) :=
    (hd s hs).trans (le_max_left _ _)
  let T : ℝ≥0 := 1
  have hT : 0 < T := zero_lt_one
  let Bnd := ENNReal.ofReal (r-l₁+(T : ℝ)*(d₀ : ℝ))
  have hWall (i : Fin 2) : (w).lower i = none ∨ (w).upper i = none := by
    fin_cases i
    · exact Or.inl (InterlacingWallIndices.unequal_lower_zero 1)
    · exact Or.inr (InterlacingWallIndices.unequal_upper_last 1)
  have hBound (lower : Bool) (i : Fin 2) (j : ℕ) (z : Live)
      (hz : z ∈ twoRegularUnequalStrictStates l u 0) (hInside : 0 < sensor z.val) :
      (∫⁻ p, coincidenceStoppedPushPayoff sensor (T-initialContactTime j) lower i
        (canonicalReflectedPositionPushPaths p) ∂A z) ≤ Bnd := by
    let := (hRows z hz).probability
    have hStart : ∀ᵐ p ∂A z, 0 ≤ sensor (p 0).1 :=
      (hRows z hz).initial.mono fun p hp => by
        rw [hp]
        exact hInside.le
    have he := lintegral_twoRegularCanonicalChartEdgePush_le R (A z) (hRows z hz).sder
      (T-initialContactTime j) l₁ r hSeg hStart d₀ hd₀ i (hWall i) lower
    have hTime : (↑(T-initialContactTime j) : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast (tsub_le_self : T-initialContactTime j ≤ T)
    exact he.trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (mul_le_mul_of_nonneg_right hTime d₀.coe_nonneg)))
  obtain ⟨terminalL,terminalU,C,hL,hU,hC,hLBound,hUBound⟩ :=
    twoRegularPositiveTimeFull_chartTerminal_uniform_pushBounds W hlu z₀ β hβ hβStrict
      (Q.map puncture) N hView hPhysical M hShift hLaw A hRows hTotal hTails
      sensor T hT Ppos hPpos hIn hAeq (fun _ _ => Bnd) (fun _ _ => ENNReal.ofReal_lt_top)
      (fun _ _ _ => 0) (fun _ _ => measurable_const)
      (fun _ _ _ => 0) (fun _ _ => measurable_const.aemeasurable)
      (fun _ _ => by rw [lintegral_zero]; exact ENNReal.zero_lt_top)
      (fun _ _ => by exact ae_of_all _ (fun _ _ => le_rfl))
      (fun lower i j z hz hInside => (hBound lower i j z hz hInside).trans le_self_add)
  obtain ⟨P,hP,hSDER,hInitP,hInd,hVec,hLower,hGeo,hFDD,hRest⟩ :=
    exists_twoRegularUnequalFullLaw_of_uniform_pushBounds W z₀ β hβ hβStrict
      Q N hView hPhysical M hLaw A hRows hTotal hAnchor hTails hx₀ hInit
      terminalL terminalU hL hU C hC hLBound hUBound
  exact ⟨P,A,M,hP,hA,hSDER,hInitP,hInd,hVec,hLower,hGeo,hM,hFDD,hRows,hRest⟩

end InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
