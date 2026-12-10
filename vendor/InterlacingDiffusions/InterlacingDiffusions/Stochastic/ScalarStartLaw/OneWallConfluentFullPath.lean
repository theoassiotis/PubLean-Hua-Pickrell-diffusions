module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallConfluentContinuousPositions
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallConfluentRestartMixture
public import InterlacingDiffusions.Stochastic.OneWallPositiveTimeCanonicalLaw
public import InterlacingDiffusions.Stochastic.RandomInitialConstructedBrownianCouplings

/-! The actual unequal one-wall coincidence entrance with both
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

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

open ScalarStartLaw OneWallLifetimeKernelFamily ContinuousPathHorizon PositiveTimePathLaw
open Reflection (initialContactTime initialContactTime_pos initialContactTime_antitone initialContactTime_tendsto)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {isLower : Bool} {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
    else scalarFellerLowerSigma a b I c k q₀.val = ⊤)
  {n : ℕ}

local notation "Xi" => interiorStrictChamber I (n+2)
local notation "Y" => interiorStrictChamber I (n+1)
local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "weak" => {z : Pair | unequalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak (insert wall I) I
local notation "H" => actualOneWallUnequalNormalizer (wall := wall) (a := a) (b := b)
  (c := c) (k := k) (n := n) R.isOpen
local notation "Λ" => actualOneWallUnequalNormalizedLink (wall := wall) (a := a) (b := b)
  (c := c) (k := k) (n := n) R.isOpen
local notation "η" => fellerDoobEigenvalue
local notation "Kdual" => actualFellerKMKernel (n := n+1) G R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "J" => F.actualOneWallUnequalYDoobKernel (n := n) G R D hNull hc hk
  L hb hρ hNoise q₀ u v huv hSigma
local notation "density" => F.oneWallConfluentScalarDensity G R D hNull hc hk L hb hρ hNoise u v
local notation "ref" => interiorChamberReferenceMeasure (n := n+2) volume I
local notation "scalarP" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk


local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "Path" => C(ℝ≥0,V)
local notation "NPath" => C(PositiveTime,V)
local notation "w" => InterlacingWallIndices.unequal (n+1)

/-- The same normalized determinant entrance and the same strict joint
restart kernel give an anchored original one-wall path law. -/
theorem exists_oneWallUnequalDoob_positiveTime_full_anchored
    {Cd : ℝ≥0} (hDual : LipschitzOnWith Cd (fun z => deriv a z-b z) I)
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ⊤)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ⊤)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) (g : Fin (n+2) → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+2)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ ((n+2)-1 : ℕ) (fun z => scalarP t u v z y) x₀)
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
      (∀ z ∈ oneWallUnequalStrictStates I wall n, OneWallUnequalJointRestartRow a b isLower z₀ z M (A z)) ∧
      (∀ z, ∃ q : ↥(oneWallUnequalStrictStates I wall n),
        OneWallUnequalJointRestartRow a b isLower z₀ q.val M (A z)) ∧
      (∀ᵐ p ∂Q.map puncture, ∀ t : PositiveTime, p t ∈ Live) ∧
      HasEntranceFiniteDimensionalLaws (Q.map puncture) (observe (observationIn z₀ id) z₀) β M ∧
      (∀ᵐ p ∂N, (p ⟨initialContactTime 0,initialContactTime_pos 0⟩).2 = 0) ∧
      (∀ j, N.map (restrictCentered ⟨initialContactTime j,initialContactTime_pos j⟩) =
        A ∘ₘ β (initialContactTime j)) ∧
      N.map (fun p : NPath => canonicalReflectedPair.comp p) = Q.map puncture := by
  intro ν β
  obtain ⟨hν,κ,Q,M,hκ,hQ,hInit,hM,hκRows,hPhysical,hTails,hLaw⟩ :=
    exists_oneWallUnequalDoob_continuousPositions_from_coincidence F G R D hNull hc hk L hb hρ
      hNoise q₀ u v huv hSigma hDual rate h hh hPosFin hEigen hH hx₀ g hg hW hJet hDet z₀
  let : IsMarkovKernel κ := hκ
  let : IsMarkovKernel (Λ h) := actualOneWallUnequalNormalizedLink_isMarkov R.isOpen h hh hH
  let : IsProbabilityMeasure (ν 1) := hν 1 zero_lt_one
  let xRef : Xi := (nonempty_of_isProbabilityMeasure (ν 1)).some
  let yRef := StrictUnequalInitialFibre.midpoint xRef
  let zRef : ↥(oneWallUnequalStrictStates I wall n) :=
    ⟨regularStrictFibrePair (wall := wall) xRef R.ordConnected yRef,xRef.property,yRef.property⟩
  let Ix := Fin (n+2) ⊕ Fin (n+1)
  let P := constructedBrownianDriverMeasure Ix
  let Bx := constructedBrownianDriver Ix
  let : IsProbabilityMeasure P := constructedBrownianDriverMeasure_probability Ix
  obtain ⟨M',A,hA,hM',hRows,hTotal⟩ :=
    exists_actualOneWallUnequalJointStartFullKernel_total F G R D hNull hc hk L hb hρ
      hNoise q₀ u v huv hSigma P Bx (constructedBrownianDrivers_contract Ix).1
      (constructedCouplingDriver_measurable Ix) (constructedBrownianDrivers_iIndepFun_paths Ix)
      rate h z₀ zRef _ hDual hh hPosFin hEigen
  let : IsMarkovKernel A := hA
  have hEq : M' = M := by
    have he : M'.kernel = M.kernel := funext fun s => funext fun t => (hM' s t).trans (hM s t).symm
    cases M'
    cases M
    cases he
    rfl
  subst M'
  have hLoc := isLocallyClosed_oneWall_physicalSpace W
    (fun _ hz => W.strict_side_of_mem R.ordConnected D.endpoint_outside hz)
  have hProj : (A ∘ₖ Λ h).map canonicalReflectedPositions = κ :=
    oneWallUnequal_normalizedRestartMixture_map_positions W R D hc hk h hh hH z₀ M A hRows hTotal κ hκRows
  have hβ (t : ℝ≥0) (ht : 0 < t) : IsProbabilityMeasure (β t) := by
    let := hν t ht
    exact inferInstanceAs (IsProbabilityMeasure (Λ h ∘ₘ ν t))
  have hβStrict (t : ℝ≥0) :
      ∀ᵐ z ∂β t, z ∈ oneWallUnequalStrictStates I wall n := by
    exact Measure.ae_comp_of_ae_ae (measurableSet_oneWallUnequalStrictStates R.isOpen wall n)
      (ae_of_all _ (ae_oneWallUnequalNormalizedLink_strict (W := W) R D hc hk h hh))
  let μ (j : ℕ) := A ∘ₘ β (initialContactTime j)
  let (j : ℕ) : IsProbabilityMeasure (β (initialContactTime j)) := hβ _ (initialContactTime_pos j)
  let (j : ℕ) : IsProbabilityMeasure (μ j) := inferInstanceAs
    (IsProbabilityMeasure (A ∘ₘ β (initialContactTime j)))
  have hCont (j : ℕ) : OneWallCanonicalContinuation (μ j) a b I w isLower wall := by
    have hm := oneWallUnequal_restartMixture_properties R D hLoc z₀ M A hRows hTotal
      (β (initialContactTime j)) (hβStrict _)
    exact ⟨hm.sder,hm.physical.mono (fun p hp t => ⟨(hp t).2.1,(hp t).2.2.2⟩),hm.noContact,hm.noWall⟩
  have hPos (j : ℕ) : (μ j).map canonicalReflectedPositions =
      (Q.map puncture).map (PositiveTimePathLaw.restrict ⟨initialContactTime j,initialContactTime_pos j⟩) := by
    rw [hTails,← hProj,← Measure.map_comp _ _ measurable_canonicalReflectedPositions]
    change (A ∘ₘ (Λ h ∘ₘ ν (initialContactTime j))).map _ = _
    rw [Measure.comp_assoc]
  obtain ⟨N,hN,hAnchor,hFullTails,hView⟩ := exists_positiveTime_oneWallCanonicalLaw_of_positionRestarts R w D
    hLoc initialContactTime initialContactTime_antitone initialContactTime_pos initialContactTime_tendsto
    (Q.map puncture) μ hCont hPos
  exact ⟨hν,A,Q,N,M,hA,hN,hQ,hInit,hM,hRows,hTotal,hPhysical,hLaw,hAnchor,hFullTails,hView⟩

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
