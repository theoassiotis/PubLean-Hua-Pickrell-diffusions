module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallConfluentContinuousPositions
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeConfluentContinuousMarginal
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ConfluentObservedLowerInverseGap
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ConfluentObservedLowerLogDrift

/-! Projection of an actual one-wall joint entrance onto the literal
dual confluent determinant law. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

open ScalarStartLaw OneWallLifetimeKernelFamily ContinuousPathHorizon PositiveTimePathLaw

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

local notation "Y" => interiorStrictChamber I (n+1)
local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "weak" => unequalInitialWeak (n+1)
local notation "Live" => interlacingLiveSet weak (insert wall I) I
local notation "kd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "d" => actualLifetimeRegularDensity G R.dual hNull hc kd
local notation "Kdual" => actualFellerKMKernel (n := n+1) G R.dual hNull hc kd
local notation "J" => F.actualOneWallUnequalYDoobKernel (n := n) G R D hNull hc hk
  L hb hρ hNoise q₀ u v huv hSigma

/-- At an interior coincidence point, the lower coordinate of an actual
one-wall joint entrance realizes the dual confluent determinant. -/
theorem oneWallUnequal_lowerMarginal_eq_confluent
    {Ld : ℝ≥0} (hd : LipschitzOnWith Ld (fun z => deriv a z-b z) I)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (g : Fin (n+1) → ℝ → ℝ) (rate : ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ ((n+1)-1 : ℕ) (fun z => d t z y) x₀)
    (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hDet : ∀ y : Y, ENNReal.ofReal (evaluationDeterminant g y.val) = h y)
    (hEigen : ∀ t y, ∫⁻ z, h z ∂Kdual t y = fellerDoobEigenvalue rate t * h y)
    (z₀ : Live) (β : ℝ≥0 → Measure Live) (hβ : ∀ t > 0, IsProbabilityMeasure (β t))
    (Q : Measure C(ℝ≥0,Pair)) [IsProbabilityMeasure Q]
    (hInit : ∀ᵐ p ∂Q, p 0 = ((fun _ => x₀),(fun _ => x₀)))
    (hPhys : ∀ᵐ p ∂Q.map puncture, ∀ t : PositiveTime, p t ∈ Live)
    (M : MarkovTransitionFamily Live)
    (hMK : ∀ s t, M.kernel s t = J (t-s) (fellerDoobEigenvalue rate (t-s)) h)
    (hLaw : HasEntranceFiniteDimensionalLaws (Q.map puncture)
      (observe (observationIn z₀ id) z₀) β M) :
    let ν := confluentDoobDeterminantMeasure (interiorChamberReferenceMeasure volume I) d g rate x₀
    (∀ t > 0, IsProbabilityMeasure (ν t)) ∧
    (∀ t > 0, Q.map (fun p : C(ℝ≥0,Pair) => (p t).2) = (ν t).map Subtype.val) ∧
    ∃ V : MarkovTransitionFamily Y,
      (∀ s t, V.kernel s t = actualFellerKMDoobKernel G R.dual hNull hc kd
        (t-s) (fellerDoobEigenvalue rate (t-s)) h) ∧
      HasEntranceFiniteDimensionalLaws (Q.map puncture)
        (fun t p => liveYProjection (observe (observationIn z₀ id) z₀ t p)) ν V := by
  intro ν
  let η := fellerDoobEigenvalue rate
  let down : Live → Y := liveYProjection
  have hDown : Measurable down := measurable_liveYProjection
  let ψ : Kernel Live Y := liveYProjectionKernel weak (insert wall I) I
  let : IsMarkovKernel ψ := by unfold ψ liveYProjectionKernel; infer_instance
  let K : ℝ≥0 → Kernel Live Live := fun t => J t (η t) h
  let T : ℝ≥0 → Kernel Y Y := fun t => actualFellerKMDoobKernel G R.dual hNull hc kd t (η t) h
  let α (t : ℝ≥0) := ψ ∘ₘ β t
  have hProj (t : ℝ≥0) := F.actualOneWallUnequalYDoobKernel_projection G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hSigma t rate h hh hPos (hEigen t)
  let (t : ℝ≥0) : IsMarkovKernel (K t) := (hProj t).1
  let (t : ℝ≥0) : IsMarkovKernel (T t) := (hProj t).2.1
  let Z := observe (observationIn z₀ id) z₀
  have hCons : IsKernelEntranceLaw K β := by
    intro s t hs ht
    have hRead : (Q.map puncture).map (Z (s+t)) = M.kernel s (s+t) ∘ₘ β s := by
      simpa [Z,markovCylinder,markovFiniteObservationKernel,markovTimePairs,markovLastTime,
        observedChain,entranceShiftTransitions] using
        hLaw s hs [] (by simp) t (by simp) (fun _ => univ) (fun _ => MeasurableSet.univ)
    have hAt : (Q.map puncture).map (Z (s+t)) = β (s+t) := by
      simpa only [Z,add_zero] using (hLaw (s+t) (by positivity)).initial
    rw [hMK,add_tsub_cancel_left] at hRead
    exact hRead.symm.trans hAt
  have hEnter : IsKernelEntranceLaw T α := hCons.comp_intertwining ψ (fun t _ => (hProj t).2.2)
  have hα (t : ℝ≥0) (ht : 0 < t) : IsProbabilityMeasure (α t) := by
    let : IsProbabilityMeasure (β t) := hβ t ht
    exact inferInstanceAs (IsProbabilityMeasure (ψ ∘ₘ β t))
  have hS : MeasurableSet (Live : Set Pair) :=
    measurableSet_oneWallBlockLiveCarrier (wall := wall) weak R.isOpen
      (isClosed_unequalInterlacing (n+1))
  have hZ (t : ℝ≥0) : Measurable (Z t) := by
    change Measurable (observe (observationIn z₀ id) z₀ t)
    unfold observe
    by_cases ht : 0 < t
    · simp only [dite_eq_left ht]
      exact (measurable_observationIn hS z₀ measurable_id).comp
        (ContinuousMap.measurable_eval (⟨t,ht⟩ : PositiveTime))
    · simp only [dite_eq_right ht]
      exact measurable_const
  let lower (t : ℝ≥0) (p : C(ℝ≥0,Pair)) := (p t).2
  have hLower (t : ℝ≥0) : Measurable (lower t) :=
    measurable_snd.comp (ContinuousMap.measurable_eval t)
  have hRead (t : ℝ≥0) (ht : 0 < t) :
      Q.map (fun p : C(ℝ≥0,Pair) => (p t).2) = (α t).map Subtype.val := by
    have hAt : (Q.map puncture).map (Z t) = β t := by
      simpa only [Z,add_zero] using (hLaw t ht).initial
    have hActual : (Subtype.val ∘ down ∘ Z t) =ᵐ[Q.map puncture]
        fun p : C(PositiveTime,Pair) => (p ⟨t,ht⟩).2 := by
      filter_upwards [hPhys] with p hp
      have hw := observationIn_coe_of_mem z₀ id (p ⟨t,ht⟩) (hp ⟨t,ht⟩)
      simpa only [Function.comp_apply,Z,observe,dite_eq_left ht,down,liveYProjection,id_eq]
        using congrArg Prod.snd hw
    have hEval : Measurable (fun p : C(PositiveTime,Pair) => (p ⟨t,ht⟩).2) :=
      measurable_snd.comp (ContinuousMap.measurable_eval (⟨t,ht⟩ : PositiveTime))
    unfold α ψ liveYProjectionKernel
    rw [Measure.deterministic_comp_eq_map,← hAt,Measure.map_map hDown (hZ t),
      Measure.map_map measurable_subtype_coe (hDown.comp (hZ t)),Measure.map_congr hActual,
      Measure.map_map hEval measurable_puncture]
    rfl
  have hDual : LipschitzOnWith L (fun z => deriv a z - (deriv a z - b z)) I := by
    rw [show (fun z => deriv a z - (deriv a z - b z)) = b from funext fun z => by ring]
    exact hb
  obtain ⟨hν,hEq⟩ := lifetimeConfluentEntrance_eq_of_continuous_positionLaw G R.dual
    hNull hc kd hd hDual hx₀ g rate hg hW hJet h hh hPos hDet hEigen α hα hEnter Q lower hLower
    (ae_of_all Q fun p => continuous_snd.comp p.continuous)
    (hInit.mono fun p hp => congrArg Prod.snd hp) hRead
  refine ⟨hν,fun t ht => (hRead t ht).trans
    (congrArg (fun μ : Measure Y => μ.map Subtype.val) (hEq t ht)),?_⟩
  let sol := actualFellerKMDoobKernel_semigroup G R.dual hNull hc kd η h hh hPos
    (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
    (fellerDoobEigenvalue_add rate) hEigen
  let V := elapsedTransitionFamily T sol
  refine ⟨V,fun _ _ => rfl,?_⟩
  intro e he
  let Qp := Q.map puncture
  let : IsProbabilityMeasure Qp :=
    (Measure.isProbabilityMeasure_map_iff measurable_puncture.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (β e) := hβ e he
  let Obs (t : ℝ≥0) := Z (e+t)
  have hObs (t : ℝ≥0) : StronglyMeasurable (Obs t) := (hZ _).stronglyMeasurable
  have hObsY (t : ℝ≥0) : StronglyMeasurable (down ∘ Obs t) :=
    (hDown.comp (hObs t).measurable).stronglyMeasurable
  have hNat := hasNaturalMarkovProperty_of_markovFDD Qp (β e) (entranceShiftTransitions M e)
    Obs hObs (hLaw e he)
  have hInt (s t : ℝ≥0) (_ : s ≤ t) :
      Kernel.deterministic down hDown ∘ₖ (entranceShiftTransitions M e).kernel s t =
        (entranceShiftTransitions V e).kernel s t ∘ₖ Kernel.deterministic down hDown := by
    change ψ ∘ₖ M.kernel (e+s) (e+t) = T ((e+t)-(e+s)) ∘ₖ ψ
    rw [hMK]
    exact (hProj _).2.2
  have hNatY := HasNaturalMarkovProperty.project Qp Obs hObs (entranceShiftTransitions M e)
    hNat down hDown hObsY (entranceShiftTransitions V e) hInt
  have hInitY : Qp.map (down ∘ Obs 0) = ν e := by
    rw [← Measure.map_map hDown (hObs 0).measurable,
      show Qp.map (Obs 0) = β e from (hLaw e he).initial]
    have hMarginal : α e = ν e := hEq e he
    rw [← hMarginal]
    exact (Measure.deterministic_comp_eq_map hDown).symm
  have hFD := hasMarkovFiniteDimensionalLaws_of_natural_markov Qp (fun t => down ∘ Obs t) hObsY
    (entranceShiftTransitions V e) hNatY
  rw [hInitY] at hFD
  exact hFD


/-- The lower inverse-gap occupation for the actual one-wall coincidence
entrance has finite mean near the interior common start. -/
theorem oneWallUnequal_lower_inverseGap_timeIntegral_bound
    {Ld : ℝ≥0} (hd : LipschitzOnWith Ld (fun z => deriv a z-b z) I)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (g : Fin (n+1) → ℝ → ℝ) (rate : ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ ((n+1)-1 : ℕ) (fun z => d t z y) x₀)
    (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hDet : ∀ y : Y, ENNReal.ofReal (evaluationDeterminant g y.val) = h y)
    (hEigen : ∀ t y, ∫⁻ z, h z ∂Kdual t y = fellerDoobEigenvalue rate t * h y)
    (z₀ : Live) (β : ℝ≥0 → Measure Live) (hβ : ∀ t > 0, IsProbabilityMeasure (β t))
    (Q : Measure C(ℝ≥0,Pair)) [IsProbabilityMeasure Q]
    (hInit : ∀ᵐ p ∂Q, p 0 = ((fun _ => x₀),(fun _ => x₀)))
    (hPhys : ∀ᵐ p ∂Q.map puncture, ∀ t : PositiveTime, p t ∈ Live)
    (M : MarkovTransitionFamily Live)
    (hMK : ∀ s t, M.kernel s t = J (t-s) (fellerDoobEigenvalue rate (t-s)) h)
    (hLaw : HasEntranceFiniteDimensionalLaws (Q.map puncture)
      (observe (observationIn z₀ id) z₀) β M) :
    ∃ l u : ℝ, x₀ ∈ Ioo l u ∧ Icc l u ⊆ I ∧ ∃ Lφ C : ℝ≥0,
      LipschitzOnWith Lφ (scalarLampertiPrimitive a c) (Icc l u) ∧
      ∀ (T : ℝ), 0 < T → T < 1 → ∀ i j : Fin (n+1), i < j →
        let P := Q.map puncture
        let read : C(Pair,Fin (n+1) → ℝ) := ⟨Prod.snd,continuous_snd⟩
        let D := puncturedChartSurvivalReal read (interiorStrictChamber (Ioo l u) (n+1))
        let W (t : ℝ) (p : C(PositiveTime,Pair)) := (D t).indicator (fun q =>
          ((q (positiveTimeOfReal t)).2 j - (q (positiveTimeOfReal t)).2 i)⁻¹) p
        Integrable (fun q : ℝ × C(PositiveTime,Pair) => W q.1 q.2) ((volume.restrict (Ioc 0 T)).prod P) ∧
          Integrable (fun p => ∫ t in Ioc 0 T, W t p) P ∧
          (∫ p, (∫ t in Ioc 0 T, W t p) ∂P) ≤
            (Lφ : ℝ)*(C : ℝ) * ∫ t in Ioc 0 T,
              brownianEntranceInverseGapExpectation i j (scalarLampertiPrimitive a c x₀) t := by
  let P := Q.map puncture
  let : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff measurable_puncture.aemeasurable).mpr inferInstance
  have hS : MeasurableSet (Live : Set Pair) :=
    measurableSet_oneWallBlockLiveCarrier (wall := wall) weak R.isOpen
      (isClosed_unequalInterlacing (n+1))
  obtain ⟨_,_,V,hV,hVlaw⟩ := oneWallUnequal_lowerMarginal_eq_confluent F G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hSigma hd hx₀ g rate hg hW hJet h hh hPos hDet hEigen
    z₀ β hβ Q hInit hPhys M hMK hLaw
  have hDual : LipschitzOnWith L (fun z => deriv a z - (deriv a z - b z)) I := by
    rw [show (fun z => deriv a z - (deriv a z - b z)) = b from funext fun z => by ring]
    exact hb
  exact confluentObservedLower_inverseGap_timeIntegral_bound G R.dual hNull hc kd
    hd hDual hx₀ g rate hg hW hJet h hh (fun y => (hPos y).1) hDet hEigen
    hS z₀ liveYProjection measurable_liveYProjection (fun _ => rfl) P hPhys V hV hVlaw


/-- The actual lower determinant Doob drift of the one-wall coincidence
entrance is absolutely time-integrable on a chart through the start. -/
theorem oneWallUnequal_lower_logDerivative_timeIntegral_integrable
    (hn : 2 ≤ n+1)
    {Ld : ℝ≥0} (hd : LipschitzOnWith Ld (fun z => deriv a z-b z) I)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (g : Fin (n+1) → ℝ → ℝ) (rate : ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ ((n+1)-1 : ℕ) (fun z => d t z y) x₀)
    (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hDet : ∀ y : Y, ENNReal.ofReal (evaluationDeterminant g y.val) = h y)
    (hEigen : ∀ t y, ∫⁻ z, h z ∂Kdual t y = fellerDoobEigenvalue rate t * h y)
    (z₀ : Live) (β : ℝ≥0 → Measure Live) (hβ : ∀ t > 0, IsProbabilityMeasure (β t))
    (Q : Measure C(ℝ≥0,Pair)) [IsProbabilityMeasure Q]
    (hInit : ∀ᵐ p ∂Q, p 0 = ((fun _ => x₀),(fun _ => x₀)))
    (hPhys : ∀ᵐ p ∂Q.map puncture, ∀ t : PositiveTime, p t ∈ Live)
    (M : MarkovTransitionFamily Live)
    (hMK : ∀ s t, M.kernel s t = J (t-s) (fellerDoobEigenvalue rate (t-s)) h)
    (hLaw : HasEntranceFiniteDimensionalLaws (Q.map puncture)
      (observe (observationIn z₀ id) z₀) β M) :
    ∃ l u : ℝ, x₀ ∈ Ioo l u ∧ Icc l u ⊆ I ∧
      ∀ (T : ℝ), 0 < T → T < 1 → ∀ i : Fin (n+1),
        let P := Q.map puncture
        let read : C(Pair,Fin (n+1) → ℝ) := ⟨Prod.snd,continuous_snd⟩
        let D := puncturedChartSurvivalReal read (interiorStrictChamber (Ioo l u) (n+1))
        let W (t : ℝ) (p : C(PositiveTime,Pair)) := (D t).indicator (fun q =>
          let z := (q (positiveTimeOfReal t)).2
          Real.sqrt (2 * a (z i)) * (deriv (fun r => evaluationDeterminant g (Function.update z i r)) (z i) /
            evaluationDeterminant g z)) p
        Integrable (fun q : ℝ × C(PositiveTime,Pair) => W q.1 q.2) ((volume.restrict (Ioc 0 T)).prod P) ∧
          Integrable (fun p => ∫ t in Ioc 0 T, |W t p|) P := by
  obtain ⟨l,u,hx,hSeg,Lφ,C,_,hGap⟩ := oneWallUnequal_lower_inverseGap_timeIntegral_bound
    F G R D hNull hc hk L hb hρ hNoise q₀ u v huv hSigma hd hx₀ g rate hg hW hJet h hh hPos hDet
    hEigen z₀ β hβ Q hInit hPhys M hMK hLaw
  let : IsProbabilityMeasure (Q.map puncture) :=
    (Measure.isProbabilityMeasure_map_iff measurable_puncture.aemeasurable).mpr inferInstance
  exact confluentObservedLower_logDerivative_timeIntegral_integrable R.diffusion.continuousOn
    hn hx hSeg g hg hW (Q.map puncture) (fun T hT hT₁ i j hij => (hGap T hT hT₁ i j hij).1)

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
