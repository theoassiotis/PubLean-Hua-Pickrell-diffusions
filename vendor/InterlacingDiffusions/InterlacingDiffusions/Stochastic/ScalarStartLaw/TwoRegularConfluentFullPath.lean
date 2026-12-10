module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularConfluentContinuousPositions
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularConfluentRestartMixture
public import InterlacingDiffusions.Stochastic.TwoRegularPositiveTimeCanonicalLaw
public import InterlacingDiffusions.Stochastic.RandomInitialConstructedBrownianCouplings

/-! The actual unequal two-wall coincidence entrance with both
individual regulators and original Brownian drivers on positive times. -/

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
local notation "Ki" => F.actualTwoRegularInteriorUpperKernel (n := n) hlu hNull L hb R
local notation "KiFin" => F.actualTwoRegularInteriorUpperKernel_isFinite (n := n) hlu hNull L hb R
local notation "K" => F.twoRegularConfluentDoobKernel (n := n+1) hlu hNull L hb R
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

include Dₗ Dᵤ hρ hNoise in
/-- The same normalized determinant entrance and the same strict joint
restart kernel give an anchored original two-wall path law. -/
theorem exists_twoRegularUnequalDoob_positiveTime_full_anchored
    {Cd : ℝ≥0} (hDual : LipschitzOnWith Cd (fun z => deriv a z-b z) Interior)
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ⊤)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ⊤)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Interior) (g : Fin (n+2) → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+2)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ Interior, ContDiffAt ℝ ((n+2)-1 : ℕ) (fun z => F.reflectedLebesgueDensity hlu hNull L hb R t z y) x₀)
    (hDet : ∀ x : Xi, ENNReal.ofReal (evaluationDeterminant g x.val) = H h x)
    (z₀ : Live) :
    let ν := confluentDoobDeterminantMeasure ref density g rate x₀
    let β := fun t => Λ h ∘ₘ ν t
    (∀ t > 0, IsProbabilityMeasure (ν t)) ∧
    ∃ (A : Kernel Live Path) (Q : Measure C(ℝ≥0,Pair)) (N : Measure NPath)
      (M : MarkovTransitionFamily Live) (hA : IsMarkovKernel A) (hN : IsProbabilityMeasure N),
      letI := hA
      letI := hN
      IsProbabilityMeasure Q ∧
      (∀ᵐ p ∂Q, p 0 = ((fun _ => x₀),(fun _ => x₀))) ∧
      (∀ s t, M.kernel s t = J (t-s) (η rate (t-s)) h) ∧
      (∀ z ∈ twoRegularUnequalStrictStates l u n, TwoRegularUnequalJointRestartRow a b z₀ z M (A z)) ∧
      (∀ z, ∃ q : ↥(twoRegularUnequalStrictStates l u n),
        TwoRegularUnequalJointRestartRow a b z₀ q.val M (A z)) ∧
      (∀ᵐ p ∂Q.map puncture, ∀ t : PositiveTime, p t ∈ Live) ∧
      HasEntranceFiniteDimensionalLaws (Q.map puncture) (observe (observationIn z₀ id) z₀) β M ∧
      (∀ᵐ p ∂N, (p ⟨initialContactTime 0,initialContactTime_pos 0⟩).2 = 0) ∧
      (∀ j, N.map (restrictCentered ⟨initialContactTime j,initialContactTime_pos j⟩) =
        A ∘ₘ β (initialContactTime j)) ∧
      N.map (fun p : NPath => canonicalReflectedPair.comp p) = Q.map puncture := by
  intro ν β
  obtain ⟨hν,κ,Q,M,hκ,hQ,hInit,hM,hκRows,hPhysical,hTails,hLaw⟩ :=
    exists_twoRegularUnequalDoob_continuousPositions_from_coincidence F hlu hNull L hb R Dₗ Dᵤ G hc hDual rate h hh hPosFin hEigen hH hx₀ g hg hW hJet hDet z₀
  let : IsMarkovKernel κ := hκ
  let : IsMarkovKernel (Λ h) := actualTwoRegularUnequalNormalizedLink_isMarkov h hh hH
  let : IsProbabilityMeasure (ν 1) := hν 1 zero_lt_one
  let xRef : Xi := (nonempty_of_isProbabilityMeasure (ν 1)).some
  let yRef := StrictUnequalInitialFibre.midpoint xRef
  let zRef : ↥(twoRegularUnequalStrictStates l u n) :=
    ⟨twoRegularStrictFibrePair xRef yRef,xRef.property,yRef.property⟩
  let Ix := Fin (n+2) ⊕ Fin (n+1)
  let P := constructedBrownianDriverMeasure Ix
  let Bx := constructedBrownianDriver Ix
  let : IsProbabilityMeasure P := constructedBrownianDriverMeasure_probability Ix
  obtain ⟨M',A,hA,hM',hRows,hTotal⟩ :=
    exists_actualTwoRegularUnequalJointStartFullKernel_total F hlu hNull L hb R Dₗ Dᵤ G hc P Bx (constructedBrownianDrivers_contract Ix).1
      (constructedCouplingDriver_measurable Ix) (constructedBrownianDrivers_iIndepFun_paths Ix)
      rate h hρ hNoise z₀ zRef _ hDual hh hPosFin hEigen
  let : IsMarkovKernel A := hA
  have hEq : M' = M := by
    have he : M'.kernel = M.kernel := funext fun s => funext fun t => (hM' s t).trans (hM s t).symm
    cases M'
    cases M
    cases he
    rfl
  subst M'
  have hProj : (A ∘ₖ Λ h).map canonicalReflectedPositions = κ :=
    twoRegularUnequal_normalizedRestartMixture_map_positions W R hc h hh hH z₀ M A hRows hTotal κ hκRows
  have hβ (t : ℝ≥0) (ht : 0 < t) : IsProbabilityMeasure (β t) := by
    let := hν t ht
    exact inferInstanceAs (IsProbabilityMeasure (Λ h ∘ₘ ν t))
  have hβStrict (t : ℝ≥0) :
      ∀ᵐ z ∂β t, z ∈ twoRegularUnequalStrictStates l u n := by
    exact Measure.ae_comp_of_ae_ae (measurableSet_twoRegularUnequalStrictStates l u n)
      (ae_of_all _ (ae_twoRegularUnequalNormalizedLink_strict R hc h hh))
  let μ (j : ℕ) := A ∘ₘ β (initialContactTime j)
  let (j : ℕ) : IsProbabilityMeasure (β (initialContactTime j)) := hβ _ (initialContactTime_pos j)
  let (j : ℕ) : IsProbabilityMeasure (μ j) := inferInstanceAs
    (IsProbabilityMeasure (A ∘ₘ β (initialContactTime j)))
  have hCont (j : ℕ) : TwoRegularCanonicalContinuation (μ j) a b l u w := by
    have hm := twoRegularUnequal_restartMixture_properties W z₀ M A hRows hTotal
      (β (initialContactTime j)) (hβStrict _)
    exact ⟨hm.sder,hm.physical.mono (fun p hp t => ⟨(hp t).2.1,(hp t).2.2.2⟩),hm.noContact,hm.noWall⟩
  have hPos (j : ℕ) : (μ j).map canonicalReflectedPositions =
      (Q.map puncture).map (PositiveTimePathLaw.restrict ⟨initialContactTime j,initialContactTime_pos j⟩) := by
    rw [hTails,← hProj,← Measure.map_comp _ _ measurable_canonicalReflectedPositions]
    change (A ∘ₘ (Λ h ∘ₘ ν (initialContactTime j))).map _ = _
    rw [Measure.comp_assoc]
  obtain ⟨N,hN,hAnchor,hFullTails,hView⟩ := exists_positiveTime_twoRegularCanonicalLaw_of_positionRestarts W hlu w
    initialContactTime initialContactTime_antitone initialContactTime_pos initialContactTime_tendsto
    (Q.map puncture) μ hCont hPos
  exact ⟨hν,A,Q,N,M,hA,hN,hQ,hInit,hM,hRows,hTotal,hPhysical,hLaw,hAnchor,hFullTails,hView⟩

end InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
