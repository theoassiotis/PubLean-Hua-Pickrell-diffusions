module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularConfluentContinuousPositions
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeConfluentContinuousMarginal

/-! The actual lower marginal of the coincident pair is the literal
dual confluent determinant when its lower weight has that form. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1600000
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open PositiveTimePathLaw ContinuousPathHorizon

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
local notation "Sset" => interlacingLiveSet (unequalInitialWeak (n+1)) I I
local notation "S" => UnequalInitialLive I (n+1)
local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "speed" => actualPhysicalDualSpeed I a b c k
local notation "hfSpeed" => actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
local notation "L" => physicalWeightedFibreKernel R.isOpen (isClosed_unequalInterlacing (n+1)) speed
local notation "yKilled" => actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

variable (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
local notation "hPair" => h ∘ (liveYProjection : S → ↥Y)
local notation "H" => kernelNormalizer L hPair
local notation "η" => fellerDoobEigenvalue rate
local notation "Λ" => @normalizedLink (↥Xi) S _ _ L
  (physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_unequalInterlacing (n+1)) hfSpeed) hPair

/-- The continuous original nonregular pair identifies its lower
observations with the normalized dual confluent entrance, when the lower
eigenfunction itself is the specified determinant. -/
theorem nonregularUnequal_lowerMarginal_eq_confluent
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    {Lb Ly : ℝ≥0} (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun z => deriv a z-b z) I)
    (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ z, h z ∂yKilled t y = η t * h y)
    (hNorm : ∀ x : Xi, 0 < H x ∧ H x < ∞)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (g : Fin (n+1) → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hDet : ∀ y : Y, ENNReal.ofReal (evaluationDeterminant g y.val) = h y)
    (hJet : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ ((n+1)-1 : ℕ)
      (fun z => actualLifetimeRegularDensity G₀ R.dual hNull hc
        (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) t z y) x₀)
    (ν : ℝ≥0 → Measure Xi) (hν : ∀ t > 0, IsProbabilityMeasure (ν t))
    (hEnt : IsKernelEntranceLaw
      (fun t => actualFellerKMDoobKernel F₀ R hNull hc hk t (η t) H) ν)
    (z₀ : S) (Q : Measure C(ℝ≥0,Pair)) [IsProbabilityMeasure Q]
    (hInit : ∀ᵐ p ∂Q, p 0 = ((fun _ => x₀),(fun _ => x₀)))
    (hPhys : ∀ᵐ p ∂Q.map puncture, ∀ t : PositiveTime, p t ∈ Sset)
    (M : MarkovTransitionFamily S)
    (hMK : ∀ s t, M.kernel s t =
      actualUnequalFellerYDoobKernel F₀ G₀ R hNull hc hk hv hLower hUpper (t-s) (η (t-s)) h)
    (hLaw : HasEntranceFiniteDimensionalLaws (Q.map puncture)
      (observe (observationIn z₀ id) z₀) (fun t => Λ ∘ₘ ν t) M) :
    let d := actualLifetimeRegularDensity G₀ R.dual hNull hc
      (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
    let νY := confluentDoobDeterminantMeasure (interiorChamberReferenceMeasure volume I) d g rate x₀
    (∀ t > 0, IsProbabilityMeasure (νY t)) ∧
    (∀ t : ℝ≥0, 0 < t → Q.map (fun p : C(ℝ≥0,Pair) => (p t).2) =
        (νY t).map Subtype.val) ∧
    ∃ V : MarkovTransitionFamily Y,
      (∀ s t, V.kernel s t = actualFellerKMDoobKernel G₀ R.dual hNull hc
        (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) (t-s) (η (t-s)) h) ∧
      HasEntranceFiniteDimensionalLaws (Q.map puncture)
        (fun t p => liveYProjection (observe (observationIn z₀ id) z₀ t p)) νY V := by
  intro d νY
  let kd := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  let D : ℝ≥0 → Kernel Y Y := fun t => actualFellerKMDoobKernel G₀ R.dual hNull hc kd t (η t) h
  let J : ℝ≥0 → Kernel S S := fun t =>
    actualUnequalFellerYDoobKernel (n := n+1) F₀ G₀ R hNull hc hk hv hLower hUpper t (η t) h
  let U : ℝ≥0 → Kernel Xi Xi := fun t => actualFellerKMDoobKernel F₀ R hNull hc hk t (η t) H
  have hInter (t : ℝ≥0) := actualFellerUnequalWeightedDoob_intertwining (n := n+1)
    F₀ G₀ R hNull hc hk hv hLower hUpper t rate h hh hPos (hEigen t) hNorm
  let : IsMarkovKernel Λ := (hInter 0).1
  let (t : ℝ≥0) : IsMarkovKernel (J t) := (hInter t).2.2.1
  let (t : ℝ≥0) : IsMarkovKernel (U t) := (hInter t).2.1
  have hLowerInter (t : ℝ≥0) := actualUnequalFellerYDoobKernel_properties (n := n+1)
    F₀ G₀ R hNull hc hk hv hLower hUpper η h hh hPos (fellerDoobEigenvalue_pos_finite rate) hEigen t
  let (t : ℝ≥0) : IsMarkovKernel (D t) := (hLowerInter t).2.1
  let down : S → Y := liveYProjection
  have hDown : Measurable down := measurable_liveYProjection
  let ψ : Kernel S Y := liveYProjectionKernel (unequalInitialWeak (n+1)) I I
  let : IsMarkovKernel ψ := by unfold ψ liveYProjectionKernel; infer_instance
  let β (t : ℝ≥0) := Λ ∘ₘ ν t
  let α (t : ℝ≥0) := ψ ∘ₘ β t
  have hJoint : IsKernelEntranceLaw J β :=
    hEnt.comp_intertwining Λ (fun t _ => (hInter t).2.2.2)
  have hAEnter : IsKernelEntranceLaw D α :=
    hJoint.comp_intertwining ψ (fun t _ => (hLowerInter t).2.2)
  have hα (t : ℝ≥0) (ht : 0 < t) : IsProbabilityMeasure (α t) := by
    let : IsProbabilityMeasure (ν t) := hν t ht
    exact inferInstanceAs (IsProbabilityMeasure (ψ ∘ₘ (Λ ∘ₘ ν t)))
  let lower (t : ℝ≥0) (p : C(ℝ≥0,Pair)) := (p t).2
  have hLowerRead (t : ℝ≥0) : Measurable (lower t) :=
    measurable_snd.comp (ContinuousMap.measurable_eval t)
  let topObs := observe (observationIn z₀ id) z₀
  have hS : MeasurableSet Sset := by
    obtain ⟨A,C,hA,hC,hAC⟩ := interlacingLiveSet_isLocallyClosed
      (isClosed_unequalInterlacing (n+1)) R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
    exact hAC.symm ▸ hA.measurableSet.inter hC.measurableSet
  have hTopObs (t : ℝ≥0) : Measurable (topObs t) := by
    change Measurable (observe (observationIn z₀ id) z₀ t)
    unfold observe
    by_cases ht : 0 < t
    · simp only [dite_eq_left ht]
      exact (measurable_observationIn hS z₀ measurable_id).comp
        (ContinuousMap.measurable_eval (⟨t,ht⟩ : PositiveTime))
    · simp only [dite_eq_right ht]
      exact measurable_const
  have hRead (t : ℝ≥0) (ht : 0 < t) : Q.map (lower t) = (α t).map Subtype.val := by
    have hAt : (Q.map puncture).map (topObs t) = β t := by
      simpa only [add_zero] using (hLaw t ht).initial
    have he :
        ((Subtype.val : Y → Fin (n+1) → ℝ) ∘ down ∘ topObs t) =ᵐ[Q.map puncture]
          fun (p : C(PositiveTime,Pair)) => (p ⟨t,ht⟩).2 := by
      filter_upwards [hPhys] with p hp
      have hw := observationIn_coe_of_mem z₀ id (p ⟨t,ht⟩) (hp ⟨t,ht⟩)
      simpa only [Function.comp_apply,topObs,observe,dite_eq_left ht,down,liveYProjection,id_eq] using congrArg Prod.snd hw
    have hEval : Measurable (fun p : C(PositiveTime,Pair) => (p ⟨t,ht⟩).2) :=
      measurable_snd.comp (ContinuousMap.measurable_eval (⟨t,ht⟩ : PositiveTime))
    unfold α ψ liveYProjectionKernel
    rw [Measure.deterministic_comp_eq_map,← hAt, Measure.map_map hDown (hTopObs t),
      Measure.map_map measurable_subtype_coe (hDown.comp (hTopObs t)),Measure.map_congr he,
      Measure.map_map hEval measurable_puncture]
    rfl
  have hDual : LipschitzOnWith Lb (fun z => deriv a z - (deriv a z - b z)) I := by
    rw [show (fun z => deriv a z - (deriv a z - b z)) = b from funext fun z => by ring]
    exact hb
  obtain ⟨hY,hUnique⟩ := lifetimeConfluentEntrance_eq_of_continuous_positionLaw G₀ R.dual
    hNull hc kd hyb hDual hx₀ g rate hg hW hJet h hh hPos hDet hEigen α hα hAEnter Q lower hLowerRead
    (ae_of_all Q fun p => continuous_snd.comp p.continuous)
    (hInit.mono fun p hp => congrArg Prod.snd hp) hRead
  refine ⟨hY,fun t ht =>
    (hRead t ht).trans (congrArg (fun m : Measure Y => m.map Subtype.val) (hUnique t ht)),?_⟩
  let sol := actualFellerKMDoobKernel_semigroup G₀ R.dual hNull hc kd η h hh hPos
    (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
    (fellerDoobEigenvalue_add rate) hEigen
  let V := OneWallRegularTwoLevelStage.elapsedTransitionFamily D sol
  refine ⟨V,fun _ _ => rfl,?_⟩
  intro e he
  let P := Q.map puncture
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff measurable_puncture.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (ν e) := hν e he
  let : IsProbabilityMeasure (β e) := inferInstanceAs (IsProbabilityMeasure (Λ ∘ₘ ν e))
  let Z (t : ℝ≥0) := topObs (e+t)
  have hZ (t : ℝ≥0) : StronglyMeasurable (Z t) := (hTopObs _).stronglyMeasurable
  have hObsY (t : ℝ≥0) : StronglyMeasurable (down ∘ Z t) :=
    (hDown.comp (hZ t).measurable).stronglyMeasurable
  have hNat := hasNaturalMarkovProperty_of_markovFDD P (β e) (entranceShiftTransitions M e) Z hZ (hLaw e he)
  have hProj (s t : ℝ≥0) (_hst : s ≤ t) :
      Kernel.deterministic down hDown ∘ₖ (entranceShiftTransitions M e).kernel s t =
        (entranceShiftTransitions V e).kernel s t ∘ₖ Kernel.deterministic down hDown := by
    change ψ ∘ₖ M.kernel (e+s) (e+t) = D ((e+t)-(e+s)) ∘ₖ ψ
    rw [hMK]
    exact (hLowerInter _).2.2
  have hNatY := HasNaturalMarkovProperty.project P Z hZ (entranceShiftTransitions M e)
    hNat down hDown hObsY (entranceShiftTransitions V e) hProj
  have hStartY : P.map (down ∘ Z 0) = νY e := by
    rw [← Measure.map_map hDown (hZ 0).measurable,show P.map (Z 0) = β e from (hLaw e he).initial]
    have heq : α e = νY e := hUnique e he
    rw [← heq]
    exact (Measure.deterministic_comp_eq_map hDown).symm
  have hFD := hasMarkovFiniteDimensionalLaws_of_natural_markov P (fun t => down ∘ Z t) hObsY
    (entranceShiftTransitions V e) hNatY
  rw [hStartY] at hFD
  exact hFD

end InterlacingDiffusions.Stochastic.ScalarStartLaw
