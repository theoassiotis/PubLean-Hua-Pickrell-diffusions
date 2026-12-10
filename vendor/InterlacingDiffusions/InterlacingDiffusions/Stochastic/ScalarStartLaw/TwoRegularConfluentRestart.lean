module

public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonRawObservation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularDoobUniformLocalization
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalDoobCouplingPositions
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularPositiveTimeEntrance

/-! The normalized two-wall coupling restart kernel has the actual
upper Doob observations and their uniform short-time exit bound. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2000000
set_option Elab.async false
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily

open ScalarStartLaw ContinuousPathHorizon PositiveTimePathLaw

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
  {n : ℕ}

local notation "Interior" => Ioo l u
local notation "Xi" => interiorStrictChamber Interior (n+2)
local notation "Y" => interiorStrictChamber Interior (n+1)
local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)
local notation "η" => fellerDoobEigenvalue
local notation "Ki" => F.actualTwoRegularInteriorUpperKernel (n := n) hlu hNull L hb R
local notation "KiFin" => F.actualTwoRegularInteriorUpperKernel_isFinite (n := n) hlu hNull L hb R
local notation "K" => F.twoRegularConfluentDoobKernel (n := n+1) hlu hNull L hb R
local notation "density" => F.twoRegularConfluentScalarDensity hlu hNull L hb R
local notation "ref" => interiorChamberReferenceMeasure (n := n+2) volume Interior

/-- The two constructions restrict the same two-wall upper semigroup
to the same strict interior carrier. -/
theorem twoRegularConfluentKilledKernel_eq_actualInteriorUpper (t : ℝ≥0) :
    F.twoRegularConfluentKilledKernel (n := n+1) hlu hNull L hb R t = Ki t := rfl

/-- At positive times the literal determinant density is the actual
two-wall upper Doob transition. -/
theorem densityKernel_twoRegular_strictDoobDeterminant_eq_actual
    (g : Fin (n+2) → ℝ → ℝ) (rate : ℝ)
    (hMeas : Measurable (fun y : Xi => evaluationDeterminant g y.val))
    (hPos : ∀ y : Xi, 0 < evaluationDeterminant g y.val)
    {t : ℝ≥0} (ht : 0 < t) :
    let : SigmaFinite ref := sigmaFinite_interiorChamberReferenceMeasure volume isOpen_Ioo
    densityKernel ref (strictDoobDeterminantDensity (I := Interior) density g rate t) =
      K t (η rate t) (fun y : Xi => ENNReal.ofReal (evaluationDeterminant g y.val)) := by
  let : SigmaFinite ref := sigmaFinite_interiorChamberReferenceMeasure volume isOpen_Ioo
  let : IsFiniteKernel (Ki t) := KiFin t
  change densityKernel ref (strictDoobDeterminantDensity (I := Interior) density g rate t) =
    hTransform (Ki t) (η rate t) (fun y : Xi => ENNReal.ofReal (evaluationDeterminant g y.val))
  apply strictDoobDeterminantKernel_eq_hTransform_of_killed_rows g rate ref (Ki t)
    (F.measurable_twoRegularConfluentScalarDensity hlu hNull L hb R t) hMeas hPos
  intro z
  let p := F.reflectedLebesgueDensity hlu hNull L hb R t
  let f (y : Fin (n+2) → ℝ) := ENNReal.ofReal (determinantKernel p z.val y)
  have hMap := F.map_actualTwoRegularUpperKernel_pos hlu hNull L hb R ht
    (physicalInteriorChamberInclusion Ioo_subset_Icc_self z)
  rw [← F.twoRegularConfluentKilledKernel_eq_actualInteriorUpper hlu hNull L hb R t]
  change physicalInteriorChamberKernel isOpen_Ioo measurableSet_Icc Ioo_subset_Icc_self _ z = _
  rw [physicalInteriorChamberKernel_density_of_map isOpen_Ioo measurableSet_Icc
    Ioo_subset_Icc_self _ z f hMap]
  congr 1
  funext y
  apply congrArg ENNReal.ofReal
  unfold determinantKernel
  congr 1
  ext i j
  exact (F.twoRegularConfluentScalarDensity_eq_of_mem hlu hNull L hb R ht _ (y.property.2 j)).symm

/-- The strict upper reference supplies a uniform short-time exit bound for
the actual, continuously observed upper row of a restarted coupling. -/
theorem twoRegularDoob_restartKernel_uniform_exit
    {Cd : ℝ≥0} (hDual : LipschitzOnWith Cd (fun z => deriv a z-b z) Interior)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Interior)
    (g : Fin (n+2) → ℝ → ℝ) (rate : ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+2)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hMeas : Measurable (fun y : Xi => evaluationDeterminant g y.val))
    (hPos : ∀ y : Xi, 0 < evaluationDeterminant g y.val)
    (hEig : ∀ (t : ℝ≥0) (y : Xi), ∫⁻ z, ENNReal.ofReal (evaluationDeterminant g z.val)
        ∂(F.twoRegularConfluentKilledKernel (n := n+1) hlu hNull L hb R t y) =
      η rate t * ENNReal.ofReal (evaluationDeterminant g y.val))
    {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (κ : Kernel Xi C(ℝ≥0,E)) [IsMarkovKernel κ]
    (read : C(E,Fin (n+2) → ℝ))
    (Zpath : Xi → ℝ≥0 → C(ℝ≥0,E) → Xi)
    (hY : ∀ x t, StronglyMeasurable (Zpath x t))
    (hRead : ∀ x t, (fun p => (Zpath x t p).val) =ᵐ[κ x] fun p => read (p t))
    (U : MarkovTransitionFamily Xi)
    (hKernel : ∀ s t, U.kernel s t = K (t-s)
      (η rate (t-s)) (fun z => ENNReal.ofReal (evaluationDeterminant g z.val)))
    (hFDD : ∀ x, HasMarkovFiniteDimensionalLaws (κ x) (Zpath x) (Measure.dirac x) U) :
    ∀ (ε : ℝ), 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∃ T : ℝ≥0, 0 < T ∧
      ∀ x : Xi, dist x.val (fun _ => x₀) < r → κ x (elapsedExit read (fun _ => x₀) ε T) ≤ δ := by
  intro ε hε δ hδ
  let δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ zero_lt_one
  let q := 1-δ'
  have hq : q < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ'.ne'
  obtain ⟨r,hr,T,hT,hLocal⟩ := F.exists_twoRegularDoob_uniform_short_raw_prefix_survival
    hlu hNull L hb R hDual hx₀ g rate hg hW hMeas hPos hEig hε hq
  refine ⟨r,hr,T,hT,?_⟩
  intro x hx
  obtain ⟨Q,Z,raw,M,hZ,hQ,hInit,hM,hNatur,hRaw,hRawEq,hCont,hSurv⟩ :=
    hLocal x ((dist_pi_lt_iff hr).mp hx) T hT le_rfl
  let : IsProbabilityMeasure Q := hQ
  have hML (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ T) : M.kernel s t = U.kernel s t := by
    rw [hM, hKernel, min_eq_left ht, min_eq_left (hst.trans ht)]
  have hTransfer := elapsedExit_measure_eq_of_common_markovFDD_raw_through
    Q (κ x) T Z hZ (Zpath x) (hY x) Subtype.val measurable_subtype_coe read raw hRaw hRawEq
    (hCont.mono fun _ hw => hw.1) (hRead x) x hInit hNatur (hFDD x) hML (fun _ => x₀) ε
  rw [hTransfer]
  calc
    _ ≤ 1-q := tsub_le_tsub_left hSurv.le 1
    _ = δ' := ENNReal.sub_sub_cancel ENNReal.one_ne_top (min_le_right _ _)
    _ ≤ δ := min_le_left _ _

variable {c : ℝ} {E : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily W.diffusion W.dualDrift E hB ℱ hBa hind)
  (hc : c ∈ Ioo l u)

local notation "H" => actualTwoRegularUnequalNormalizer a b l u c n
local notation "Λ" => actualTwoRegularUnequalNormalizedLink a b l u c n
local notation "Kdual" => actualFellerKMKernel (n := n+1) G (dualInteriorRegular (E := W)) hNull hc
  (one_div_pos.mpr (mul_pos (W.regular.positive c (mem_univ c)) one_pos))
local notation "J" => F.actualTwoRegularUnequalYDoobKernel (n := n+1) hlu hNull L hb R G hc

/-- The fixed-time upper observations of a normalized two-wall restart
have the actual upper Doob finite laws and agree with its raw path. -/
theorem actualTwoRegularNormalizedRestart_upperFDD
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
    let Yobs (x : Xi) (t : ℝ≥0) (p : C(ℝ≥0,Pair)) :=
      twoRegularInteriorUpperObservation x (observationIn z₀ id (p t))
    ∃ U : MarkovTransitionFamily Xi,
      (∀ s t, U.kernel s t = K (t-s) (η rate (t-s)) (H h)) ∧
      (∀ x t, StronglyMeasurable (Yobs x t)) ∧
      ∀ x : Xi,
        (∀ᵐ p ∂κ x, ∀ t : ℝ≥0, p t ∈ Live) ∧
        HasMarkovFiniteDimensionalLaws (κ x) (fun t p => observationIn z₀ id (p t))
          (Λ h x) M ∧
        (∀ t, (fun p => (Yobs x t p).val) =ᵐ[κ x] fun p => (p t).1) ∧
        HasMarkovFiniteDimensionalLaws (κ x) (Yobs x) (Measure.dirac x) U := by
  intro κ Yobs
  let (t : ℝ≥0) := KiFin t
  let : IsMarkovKernel (Λ h) := actualTwoRegularUnequalNormalizedLink_isMarkov h hh hH
  let Upper (t : ℝ≥0) := hTransform (Ki t) (η rate t) (H h)
  let U := OneWallRegularTwoLevelStage.elapsedTransitionFamily Upper
    (F.actualTwoRegularUnequalUpperDoobKernel_semigroup hlu hNull L hb R G hc rate h hh hEigen hH)
  let Z (t : ℝ≥0) (p : C(ℝ≥0,Pair)) := observationIn z₀ id (p t)
  have hS : MeasurableSet (Live : Set Pair) :=
    measurableSet_twoRegularBlockLiveCarrier _ (isClosed_unequalInterlacing (n+1))
  have hZ (t : ℝ≥0) : StronglyMeasurable (Z t) :=
    ((measurable_observationIn hS z₀ measurable_id).comp (ContinuousMap.measurable_eval t)).stronglyMeasurable
  have hY (x : Xi) (t : ℝ≥0) : StronglyMeasurable (Yobs x t) :=
    ((measurable_twoRegularInteriorUpperObservation x).comp (hZ t).measurable).stronglyMeasurable
  refine ⟨U,fun _ _ => rfl,hY,?_⟩
  intro x
  let ν := κ x
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (κ x))
  have hPhys : ∀ᵐ p ∂ν, ∀ t : ℝ≥0, p t ∈ Live := by
    have hLoc := TwoRegularJointStage.isLocallyClosed_twoRegularUnequalBlockLiveSet l u (n+1)
    rw [ae_iff]
    change ((Λ h x).bind Ppath) {f : C(ℝ≥0,Pair) | ∀ t : ℝ≥0, f t ∈ Live}ᶜ = 0
    rw [Measure.bind_apply (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem hLoc).compl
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
  obtain ⟨_,_,hXi,_,_,_⟩ := TwoRegularJointStage.actualTwoRegularUnequalDoobCoupling_readout
    F hlu hNull L hb R G hc ν x rate h hh hPosFin hEigen hH
    (fun t f => f t) ContinuousMap.measurable_eval Z hZ M hM hJoint hPhys hPair hCont
  let φ : Live → Xi := twoRegularInteriorUpperObservation x
  have hφ : Measurable φ := measurable_twoRegularInteriorUpperObservation x
  have hGraph (y : Xi) : ∀ᵐ z ∂Λ h y, φ z = y :=
    ae_actualTwoRegularUnequalNormalizedLink_projection R hc h hh x y
  have hInter (s t : ℝ≥0) (_ : s ≤ t) : Λ h ∘ₖ U.kernel s t = M.kernel s t ∘ₖ Λ h := by
    change Λ h ∘ₖ Upper (t-s) = M.kernel s t ∘ₖ Λ h
    rw [hM]
    exact (F.actualTwoRegularUnequalWeightedDoob_intertwining hlu hNull L hb R G hc
      rate h hh hPosFin hEigen hH (t-s)).2.2.2
  have hInitialFDD : HasMarkovFiniteDimensionalLaws ν Z (Λ h ∘ₘ Measure.dirac x) M := by
    rw [Measure.dirac_bind (Λ h).measurable]
    exact hJoint
  obtain ⟨hInit,hMarkov⟩ := markovFunctions_process ν (Measure.dirac x) U M (Λ h) φ
    hφ hGraph hInter Z (fun t => (hZ t).measurable) (hY x) hInitialFDD
  refine ⟨hPhys,hJoint,?_,?_⟩
  · intro t
    filter_upwards [hXi t,hPair t] with f hf he
    exact (twoRegularInteriorUpperObservation_eq_of_mem x (Z t f)
      ((congrArg Prod.fst he).symm ▸ hf)).trans (congrArg Prod.fst he)
  · exact hInit ▸ hasMarkovFiniteDimensionalLaws_of_natural_markov ν (Yobs x) (hY x) U hMarkov

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
