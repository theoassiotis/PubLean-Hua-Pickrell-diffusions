module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ReflectedOneWallConfluentPrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallDoobRestartLocalization
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobCouplingPositions
public import InterlacingDiffusions.Stochastic.PositiveTimePositionKernel
public import InterlacingDiffusions.Stochastic.PositiveTimeRestartExit
public import InterlacingDiffusions.Stochastic.UnequalPositiveTimeCoincidence
public import InterlacingDiffusions.Reflection.InitialContactRegulatorsLimit

/-! The actual unequal coupling with one reflecting wall has continuous
positions from an interior coincidence configuration. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 3000000
set_option Elab.async false
set_option quotPrecheck false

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
local notation "Ki" => F.oneWallConfluentKilledKernel (n := n+1) G R D hNull hc hk L hb hρ hNoise u v
local notation "KiFin" => F.oneWallConfluentKilledKernel_isFinite (n := n+1)
  G R D hNull hc hk L hb hρ hNoise u v q₀ huv (Or.inl hSigma)
local notation "Kdual" => actualFellerKMKernel (n := n+1) G R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "J" => F.actualOneWallUnequalYDoobKernel (n := n) G R D hNull hc hk
  L hb hρ hNoise q₀ u v huv hSigma
local notation "Upper" => F.actualOneWallUnequalUpperDoobKernel (n := n) G R D hNull hc hk
  L hb hρ hNoise q₀ u v huv hSigma
local notation "density" => F.oneWallConfluentScalarDensity G R D hNull hc hk L hb hρ hNoise u v
local notation "ref" => interiorChamberReferenceMeasure (n := n+2) volume I
local notation "scalarP" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk

include huv hSigma q₀ in
private theorem densityKernel_eq_actual
    (g : Fin (n+2) → ℝ → ℝ) (rate : ℝ)
    (hMeas : Measurable (fun y : Xi => evaluationDeterminant g y.val))
    (hPos : ∀ y : Xi, 0 < evaluationDeterminant g y.val)
    {t : ℝ≥0} (ht : 0 < t) :
    letI : SigmaFinite ref := sigmaFinite_interiorChamberReferenceMeasure volume R.isOpen
    letI : IsFiniteKernel (Ki t) := KiFin t
    densityKernel ref (strictDoobDeterminantDensity (I := I) density g rate t) =
      hTransform (Ki t) (η rate t) (fun y : Xi => ENNReal.ofReal (evaluationDeterminant g y.val)) := by
  let : SigmaFinite ref := sigmaFinite_interiorChamberReferenceMeasure volume R.isOpen
  let : IsFiniteKernel (Ki t) := KiFin t
  apply strictDoobDeterminantKernel_eq_hTransform_of_killed_rows g rate ref (Ki t)
    (F.measurable_oneWallConfluentScalarDensity G R D hNull hc hk L hb hρ hNoise
      u v q₀ huv (Or.inl hSigma) t) hMeas hPos
  intro z
  let f (y : Fin (n+2) → ℝ) := ENNReal.ofReal (determinantKernel (scalarP t u v) z.val y)
  have hSub : I ⊆ insert wall I := subset_insert wall I
  have hMap := F.map_actualOneWallUpperKernel_pos G R D hNull hc hk L hb hρ hNoise
    u v q₀ huv (Or.inl hSigma) ht (physicalInteriorChamberInclusion hSub z)
  change physicalInteriorChamberKernel R.isOpen (R.isOpen.measurableSet.insert wall) hSub _ z = _
  rw [physicalInteriorChamberKernel_density_of_map R.isOpen (R.isOpen.measurableSet.insert wall)
    hSub _ z f hMap]
  congr 1
  funext y
  apply congrArg ENNReal.ofReal
  unfold determinantKernel
  congr 1
  ext i j
  exact (F.oneWallConfluentScalarDensity_eq_of_mem G R D hNull hc hk L hb hρ hNoise
    u v ht (hSub (z.property.2 i)) (y.property.2 j)).symm

include huv hSigma q₀ in
/-- A normalized one-wall joint restart has the exact upper Doob
finite-dimensional laws. At each deterministic time its typed upper
observation equals the actual upper position almost surely. -/
theorem actualOneWallNormalizedRestart_upperFDD
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ⊤)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ⊤)
    (z₀ : Live) (Ppath : Kernel Live C(ℝ≥0,Pair)) [IsMarkovKernel Ppath]
    (M : MarkovTransitionFamily Live) (hM : ∀ s t, M.kernel s t = J (t-s) (η rate (t-s)) h)
    (hPath : ∀ z : Live, (∀ᵐ p ∂Ppath z, ∀ t : ℝ≥0, p t ∈ Live) ∧
      HasMarkovFiniteDimensionalLaws (Ppath z) (fun t p => observationIn z₀ id (p t))
        (Measure.dirac z) M) :
    let κ := Ppath ∘ₖ Λ h
    let Xobs (x : Xi) (t : ℝ≥0) (p : C(ℝ≥0,Pair)) :=
      regularInteriorUpperObservation (wall := wall) x (observationIn z₀ id (p t))
    ∃ U : MarkovTransitionFamily Xi,
      (∀ s t, U.kernel s t = Upper (t-s) rate h) ∧
      (∀ x t, StronglyMeasurable (Xobs x t)) ∧
      ∀ x : Xi,
        (∀ᵐ p ∂κ x, ∀ t : ℝ≥0, p t ∈ Live) ∧
        HasMarkovFiniteDimensionalLaws (κ x) (fun t p => observationIn z₀ id (p t))
          (Λ h x) M ∧
        (∀ t, (fun p => (Xobs x t p).val) =ᵐ[κ x] fun p => (p t).1) ∧
        HasMarkovFiniteDimensionalLaws (κ x) (Xobs x) (Measure.dirac x) U := by
  intro κ Xobs
  let : IsMarkovKernel (Λ h) := actualOneWallUnequalNormalizedLink_isMarkov R.isOpen h hh hH
  let U := elapsedTransitionFamily (fun t => Upper t rate h)
    (F.actualOneWallUnequalUpperDoobKernel_semigroup G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hSigma rate h hh hEigen hH)
  let Z (t : ℝ≥0) (p : C(ℝ≥0,Pair)) := observationIn z₀ id (p t)
  have hS : MeasurableSet (Live : Set Pair) :=
    measurableSet_oneWallBlockLiveCarrier (wall := wall) weak R.isOpen
      (isClosed_unequalInterlacing (n+1))
  have hZ (t : ℝ≥0) : StronglyMeasurable (Z t) :=
    ((measurable_observationIn hS z₀ measurable_id).comp (ContinuousMap.measurable_eval t)).stronglyMeasurable
  have hX (x : Xi) (t : ℝ≥0) : StronglyMeasurable (Xobs x t) :=
    ((measurable_regularInteriorUpperObservation R.isOpen x).comp (hZ t).measurable).stronglyMeasurable
  refine ⟨U,fun _ _ => rfl,hX,?_⟩
  intro x
  let ν := κ x
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (κ x))
  have hPhys : ∀ᵐ p ∂ν, ∀ t : ℝ≥0, p t ∈ Live := by
    have hSide (r : ℝ) (hr : r ∈ I) := W.strict_side_of_mem R.ordConnected D.endpoint_outside hr
    have hLoc : IsLocallyClosed (Live : Set Pair) :=
      interlacingLiveSet_isLocallyClosed (isClosed_unequalInterlacing (n+1))
        (isLocallyClosed_oneWall_physicalSpace W hSide) R.isOpen.isLocallyClosed
    rw [ae_iff]
    change ((Λ h x).bind Ppath) {f : C(ℝ≥0,Pair) | ∀ t : ℝ≥0, f t ∈ Live}ᶜ = 0
    rw [Measure.bind_apply (measurableSet_continuousPath_all_time_mem hLoc).compl
      Ppath.measurable.aemeasurable]
    exact lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun z => ae_iff.mp (hPath z).1)
  have hJoint : HasMarkovFiniteDimensionalLaws ν Z (Λ h x) M := by
    have hMix := continuousPath_mixture_markovFDD hS z₀ Ppath id measurable_id M Ppath.measurable
      (fun z => (hPath z).2) (Λ h x)
    rwa [Measure.map_id] at hMix
  have hPair (t : ℝ≥0) : (fun f => (Z t f).val) =ᵐ[ν] fun f => f t :=
    hPhys.mono fun f hf => observationIn_coe_of_mem z₀ id (f t) (hf t)
  have hCont : ∀ᵐ f ∂ν, Continuous (fun t => (f t).1) :=
    ae_of_all _ fun f => continuous_fst.comp f.continuous
  obtain ⟨_,_,hXi,_,_,_⟩ := actualOneWallUnequalDoobCoupling_readout
    F G R D hNull hc hk L hb hρ hNoise q₀ u v huv hSigma ν x rate h hh hPosFin hEigen hH
    (fun t f => f t) ContinuousMap.measurable_eval Z hZ M hM hJoint hPhys hPair hCont
  let φ : Live → Xi := regularInteriorUpperObservation (wall := wall) x
  have hφ : Measurable φ := measurable_regularInteriorUpperObservation R.isOpen x
  have hGraph (y : Xi) : ∀ᵐ z ∂Λ h y, φ z = y :=
    ae_actualOneWallUnequalNormalizedLink_projection R.isOpen
      (measurable_actualPhysicalDualSpeed R hc k) h hh x y
  have hInter (s t : ℝ≥0) (_ : s ≤ t) : Λ h ∘ₖ U.kernel s t = M.kernel s t ∘ₖ Λ h := by
    change Λ h ∘ₖ Upper (t-s) rate h = M.kernel s t ∘ₖ Λ h
    rw [hM]
    exact (F.actualOneWallUnequalUpperWeightedDoob_intertwining G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hSigma rate h hh hPosFin hEigen hH (t-s)).2.2.2
  have hInitialFDD : HasMarkovFiniteDimensionalLaws ν Z (Λ h ∘ₘ Measure.dirac x) M := by
    rw [Measure.dirac_bind (Λ h).measurable]
    exact hJoint
  obtain ⟨hInit,hMarkov⟩ := markovFunctions_process ν (Measure.dirac x) U M (Λ h) φ
    hφ hGraph hInter Z (fun t => (hZ t).measurable) (hX x) hInitialFDD
  refine ⟨hPhys,hJoint,?_,?_⟩
  · intro t
    filter_upwards [hXi t,hPair t] with f hf he
    exact (regularInteriorUpperObservation_eq_of_mem x (Z t f)
      ((congrArg Prod.fst he).symm ▸ hf)).trans (congrArg Prod.fst he)
  · exact hInit ▸ hasMarkovFiniteDimensionalLaws_of_natural_markov ν (Xobs x) (hX x) U hMarkov

include huv hSigma q₀ in
/-- The literal determinant entrance and the source normalized fibre
give continuous positions from an interior coincidence in the
unequal one-wall coupling. -/
theorem exists_oneWallUnequalDoob_continuousPositions_from_coincidence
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
    (∀ t > 0, IsProbabilityMeasure (ν t)) ∧
    ∃ (κ : Kernel Xi C(ℝ≥0,Pair)) (Q : Measure C(ℝ≥0,Pair)) (M : MarkovTransitionFamily Live),
      IsMarkovKernel κ ∧ IsProbabilityMeasure Q ∧
      (∀ᵐ p ∂Q, p 0 = ((fun _ => x₀),(fun _ => x₀))) ∧
      (∀ s t, M.kernel s t = J (t-s) (η rate (t-s)) h) ∧
      (∀ x, (∀ᵐ p ∂κ x, ∀ t : ℝ≥0, p t ∈ Live) ∧
        HasMarkovFiniteDimensionalLaws (κ x) (fun t p => observationIn z₀ id (p t))
          (Λ h x) M) ∧
      (∀ᵐ p ∂Q.map puncture, ∀ t : PositiveTime, p t ∈ Live) ∧
      (∀ t : PositiveTime, (Q.map puncture).map (PositiveTimePathLaw.restrict t) = κ ∘ₘ ν t.val) ∧
      HasEntranceFiniteDimensionalLaws (Q.map puncture) (observe (observationIn z₀ id) z₀)
        (fun t => Λ h ∘ₘ ν t) M := by
  intro ν
  let (t : ℝ≥0) := KiFin t
  let : SigmaFinite ref := sigmaFinite_interiorChamberReferenceMeasure volume R.isOpen
  let H₁ (x : Xi) := ENNReal.ofReal (evaluationDeterminant g x.val)
  have hEq : H₁ = H h := funext hDet
  have hgPos (x : Xi) : 0 < evaluationDeterminant g x.val :=
    ENNReal.ofReal_pos.mp ((hDet x).symm ▸ (hH x).1)
  have hHMeas : Measurable (H h) := measurable_actualOneWallUnequalNormalizer R.isOpen h hh
  have hgMeas : Measurable (fun x : Xi => evaluationDeterminant g x.val) := by
    have he : (fun x : Xi => evaluationDeterminant g x.val) = ENNReal.toReal ∘ H h := by
      funext x
      change evaluationDeterminant g x.val = (H h x).toReal
      rw [← congrFun hEq x, show H₁ x = ENNReal.ofReal (evaluationDeterminant g x.val) from rfl,
        ENNReal.toReal_ofReal (hgPos x).le]
    rw [he]
    exact ENNReal.measurable_toReal.comp hHMeas
  have hgEig (t : ℝ≥0) (x : Xi) : ∫⁻ z, H₁ z ∂Ki t x = η rate t * H₁ x := by
    rw [hEq,F.oneWallConfluentKilledKernel_eq_regularInteriorUpper
      G R D hNull hc hk L hb hρ hNoise u v t]
    exact F.actualOneWallUnequalUpperKernel_normalizer_eigen G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hSigma rate h hh hEigen t x
  obtain ⟨hν,hEntrance,hWeak⟩ := F.oneWallConfluentDoob_entranceLaw_of_killed_eigenrelation
    G R D hNull hc hk L hb hρ hNoise u v q₀ huv (Or.inl hSigma) hDual hx₀
    g rate hg hW hJet hgMeas hgPos hgEig
  have hEnt : IsKernelEntranceLaw (fun t => Upper t rate h) ν := by
    intro s t hs ht
    have he := densityKernel_eq_actual F G R D hNull hc hk L hb hρ hNoise q₀ u v huv hSigma
      g rate hgMeas hgPos ht
    change densityKernel ref (strictDoobDeterminantDensity (I := I) density g rate t) =
      hTransform (Ki t) (η rate t) H₁ at he
    rw [hEq] at he
    change hTransform (Ki t) (η rate t) (H h) ∘ₘ ν s = ν (s+t)
    rw [← he]
    exact hEntrance s t hs ht
  have hInter (t : ℝ≥0) := F.actualOneWallUnequalUpperWeightedDoob_intertwining G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hSigma rate h hh hPosFin hEigen hH t
  let : IsMarkovKernel (Λ h) := (hInter 0).1
  let (t : ℝ≥0) : IsMarkovKernel (Upper t rate h) := (hInter t).2.1
  let (t : ℝ≥0) : IsMarkovKernel (J t (η rate t) h) := (hInter t).2.2.1
  let νpair (t : ℝ≥0) := Λ h ∘ₘ ν t
  have hνpair (t : ℝ≥0) (ht : 0 < t) : IsProbabilityMeasure (νpair t) := by
    let : IsProbabilityMeasure (ν t) := hν t ht
    exact inferInstanceAs (IsProbabilityMeasure (Λ h ∘ₘ ν t))
  have hJointEnt : IsKernelEntranceLaw (fun t => J t (η rate t) h) νpair :=
    hEnt.comp_intertwining (Λ h) (fun t _ => (hInter t).2.2.2)
  obtain ⟨Ppath,M,hPpath,hMK,hPath⟩ := exists_actualOneWallUnequalDoobPositionKernel
    F G R D hNull hc hk L hb hρ hNoise q₀ u v huv hSigma z₀ h hh hPosFin (η rate)
    (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_pos_finite rate)
    (fellerDoobEigenvalue_add rate) hEigen
  let : IsMarkovKernel Ppath := hPpath
  have hMK' (s t : ℝ≥0) : M.kernel s t = J (t-s) (η rate (t-s)) h := hMK s t
  have hShift (t : ℝ≥0) : entranceShiftTransitions M t = M :=
    entranceShiftTransitions_eq_of_elapsed_family M (fun d => J d (η rate d) h) hMK' t
  have hCons (s t : ℝ≥0) (hs : 0 < s) (hst : s ≤ t) : M.kernel s t ∘ₘ νpair s = νpair t :=
    hJointEnt.consistency_of_elapsed_family M (fun r q _ => hMK' r q) hs hst
  have hSide (r : ℝ) (hr : r ∈ I) := W.strict_side_of_mem R.ordConnected D.endpoint_outside hr
  have hLoc : IsLocallyClosed (Live : Set Pair) :=
    interlacingLiveSet_isLocallyClosed (isClosed_unequalInterlacing (n+1))
      (isLocallyClosed_oneWall_physicalSpace W hSide) R.isOpen.isLocallyClosed
  obtain ⟨joint,hJoint,hGeom,hTails,hLaw⟩ := exists_entrance_of_continuous_positionKernel
    hLoc z₀ Ppath M hShift hPath νpair hνpair hCons
    initialContactTime initialContactTime_antitone initialContactTime_pos initialContactTime_tendsto
  let : IsProbabilityMeasure joint := hJoint
  let κ := Ppath ∘ₖ Λ h
  let : IsMarkovKernel κ := inferInstanceAs (IsMarkovKernel (Ppath ∘ₖ Λ h))
  let read : C(Pair,Fin (n+2) → ℝ) := ⟨Prod.fst,continuous_fst⟩
  let Zpath (x : Xi) (t : ℝ≥0) (p : C(ℝ≥0,Pair)) : Xi :=
    regularInteriorUpperObservation (wall := wall) x (observationIn z₀ id (p t))
  obtain ⟨U,hUK,hZm,hUpper⟩ := actualOneWallNormalizedRestart_upperFDD
    F G R D hNull hc hk L hb hρ hNoise q₀ u v huv hSigma
    rate h hh hPosFin hEigen hH z₀ Ppath M hMK' hPath
  have hU (s t : ℝ≥0) : U.kernel s t = hTransform (Ki (t-s)) (η rate (t-s)) H₁ := by
    rw [hEq]
    exact hUK s t
  let V := constructedOneWallUpperFamilies (W := W) (n := n+1) R D L hb hρ hNoise
  have hPrefix (ε : ℝ) (hε : 0 < ε) (q : ℝ≥0∞) (hq : q < 1) :
      OneWallUniformShortDoobPrefix V Ki x₀ g rate ε q :=
    F.exists_oneWallDoob_uniform_short_raw_prefix_survival G R D hNull hc hk L hb hρ hNoise
      u v q₀ huv (Or.inl hSigma) hDual hx₀ g rate hg hW hgMeas hgPos hgEig hε hq
  have hExit := oneWallDoob_restartKernel_uniform_exit_of_prefix V Ki x₀ g rate hPrefix
    κ read Zpath hZm (fun x => (hUpper x).2.2.1) U hU (fun x => (hUpper x).2.2.2)
  have hMap (t : ℝ≥0) (ht : 0 < t) :
      (ambientConfluentEntranceProbability ν x₀ hν t : Measure (Fin (n+2) → ℝ)) = (ν t).map Subtype.val := by
    ext A hA
    rw [ambientConfluentEntranceProbability_apply_pos ν x₀ hν ht hA,
      Measure.map_apply measurable_subtype_coe hA]
    rfl
  have hTail (t : PositiveTime) : joint.map (PositiveTimePathLaw.restrict t) = κ ∘ₘ ν t.val := by
    rw [hTails]
    exact Measure.comp_assoc
  have hLim := ae_tendsto_zero_of_weak_concentration_and_kernel_exit joint κ ν hν
    (Subtype.val : Xi → Fin (n+2) → ℝ) measurable_subtype_coe read (fun _ => x₀)
    (ambientConfluentEntranceProbability ν x₀ hν) hMap hWeak hExit
    initialContactTime initialContactTime_antitone initialContactTime_pos initialContactTime_tendsto
    (fun j => hTail ⟨initialContactTime j,initialContactTime_pos j⟩)
  obtain ⟨Q,hQ,hQpos,hInit⟩ := exists_attach_unequal_coincidence x₀ joint
    (hGeom.mono fun p hp t => (hp t).1) hLim
  refine ⟨hν,κ,Q,M,inferInstance,hQ,hInit,hMK',fun x => ⟨(hUpper x).1,(hUpper x).2.1⟩,?_⟩
  rw [hQpos]
  exact ⟨hGeom,hTail,hLaw⟩

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
