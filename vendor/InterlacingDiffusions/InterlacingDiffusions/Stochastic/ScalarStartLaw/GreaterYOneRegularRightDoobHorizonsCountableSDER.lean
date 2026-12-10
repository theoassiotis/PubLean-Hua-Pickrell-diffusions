module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageCountableJoined
public import InterlacingDiffusions.Stochastic.ReflectedChangeMeasure
public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalHorizon

/-! The countably assembled original source retains its genuine moving
upper contacts and original local SDER on every lower-Doob horizon. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1500000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} (B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ ℱY : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  (hYBa : ∀ i, StronglyAdapted ℱY (B (.inr i)))
  (hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B (.inr i) t ω-B (.inr i) s ω) inferInstance) (ℱY s) P)
  (hYJ : ℱY ≤ ℱ)
  (a b d : ℝ → ℝ) (I : Set ℝ) (wall : ℝ) (x : Fin n → ℝ) (y : Ω → Fin (n+1) → ℝ)

namespace CountableSourceConstruction

variable {B hB ℱ ℱY hBa hind hYBa hindY hYJ a b d I wall x y}
  (C : CountableSourceConstruction B hB ℱ ℱY hBa hind hYBa hindY hYJ a b d I wall x y)


/-- Pair ordering of the same selected actual upper and autonomous lower paths. -/
def doobPairObservation (t : ℝ≥0) (ω : Ω) := (C.upperPath t ω,C.lowerRow.path t ω)

theorem doobPairObservation_adapted : StronglyAdapted ℱ C.doobPairObservation :=
  fun t => (C.upperPath_adapted t).prodMk ((C.lowerRow.adapted t).mono (hYJ t))

theorem doobPairObservation_initial (ω : Ω) : C.doobPairObservation 0 ω = (x,y ω) :=
  Prod.ext (C.upperPath_initial ω) (C.lowerRow.initial ω)

theorem doobPairObservation_continuous_live :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.lowerRow.collisionTime ω →
      ContinuousAt (fun s => C.doobPairObservation s ω) t := by
  filter_upwards [C.continuousAt_before_collision] with ω hc t ht
  exact (hc t ht).1.prodMk (C.lowerRow.continuous ω).continuousAt

theorem doobRegulators_continuous_live :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.lowerRow.collisionTime ω →
      ContinuousOn (fun s => C.lowerPush s ω) (Iic t) ∧ ContinuousOn (fun s => C.upperPush s ω) (Iic t) := by
  filter_upwards [C.continuousAt_before_collision] with ω hc t ht
  constructor
  · intro r hr
    exact (continuousAt_pi.mpr fun i => (hc r ((WithTop.coe_le_coe.mpr (show r ≤ t from hr)).trans_lt ht)).2 i |>.1).continuousWithinAt
  · intro r hr
    exact (continuousAt_pi.mpr fun i => (hc r ((WithTop.coe_le_coe.mpr (show r ≤ t from hr)).trans_lt ht)).2 i |>.2).continuousWithinAt

variable (Q : Measure Ω) [IsProbabilityMeasure Q]
  (hXBQ : ∀ i, IsBrownianReal (B (.inl i)) Q)
  (hindXQ : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B (.inl i) t ω-B (.inl i) s ω) inferInstance) (ℱ s) Q)
  (hac : Q ≪ P) (T : ℝ≥0)

/-- The original selected prefix, under the horizon probability and on
its actual clipped cofinal clock. -/
def doobTiltedPrefix (j : ℕ) (i : Fin n) :
    ReflectedPrefixEquation Q (B (.inl i)) (hXBQ i) ℱ (hBa (.inl i)) (hindXQ i)
      (fun z => Real.sqrt (2*a z)) b (C.lowerWall j i) (C.upperWall j i)
      (fun ω => min T (C.clock j ω)) :=
  ((C.upperPrefix j i).changeMeasure (hXBQ i) (hindXQ i) hac).restrictPrefix
    (fun ω => min T (C.clock j ω)) (Eventually.of_forall fun _ => min_le_right _ _)
    _ _ (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)

include hac in
/-- On every surviving horizon the actual countably glued path, both
original pushes and original upper drivers satisfy the local SDER with
the exact source coefficients and genuine adjacent moving contacts. -/
theorem exists_doobContactHorizon_of_absolutelyContinuous
    (hLive : ∀ᵐ ω ∂Q, (T : WithTop ℝ≥0) < C.lowerRow.collisionTime ω) :
    ∃ A : ReflectedContactHorizon Q hXBQ ℱ (fun i => hBa (.inl i)) hindXQ a b
        (oneWallLowerContactGap (InterlacingWallIndices.greaterY n) false wall)
        (oneWallUpperContactGap (InterlacingWallIndices.greaterY n) false wall) C.doobPairObservation T,
      A.lowerPush = C.lowerPush ∧ A.upperPush = C.upperPush := by
  let A := C.doobTiltedPrefix Q hXBQ hindXQ hac T
  refine ⟨{
    lowerPush := C.lowerPush
    upperPush := C.upperPush
    lowerPush_adapted := C.individual_pushes_adapted.1
    upperPush_adapted := C.individual_pushes_adapted.2
    cutoff := fun j ω => min T (C.clock j ω)
    lo := C.lowerWall
    hi := C.upperWall
    equation := A
    covers := ?_
    contact := ?_
    physical_equation := ?_
  },rfl,rfl⟩
  · filter_upwards [hLive,hac.ae_le C.upperPrefix_path_push] with ω hl hp
    obtain ⟨j,hj⟩ := (C.eventually_observe_live ω T hl).exists
    refine ⟨j,fun t ht => le_min ht (ht.trans hj.le),fun t ht i => ?_⟩
    exact hp j t (ht.trans hj.le) i
  · intro i
    filter_upwards [hac.ae_le (ae_all_iff.mpr fun j => C.upperPrefix_actual_contacts j i)] with ω hc j
    have hs : Iic (min T (C.clock j ω)) ⊆ Iic (C.clock j ω) := Iic_subset_Iic.mpr (min_le_right _ _)
    refine ⟨?_,?_⟩
    · exact (ae_restrict_of_ae_restrict_of_subset hs (hc j).1).mono fun t ht =>
        sub_eq_zero.mpr ht
    · exact (ae_restrict_of_ae_restrict_of_subset hs (hc j).2).mono fun t ht =>
        sub_eq_zero.mpr ht.symm
  · intro i
    filter_upwards [hac.ae_le C.upperPrefix_path_push,
        ae_all_iff.mpr fun j => (A j i).integral_equation,
        ae_all_iff.mpr fun j => (A j i).noise_prefix,
        ae_all_iff.mpr fun j => (A j i).drift_prefix] with ω hp he hn hd j t ht
    have htκ := ht.trans (min_le_right _ _)
    obtain ⟨hPath,hL,hU⟩ := hp j t htκ i
    have hD : (∫ r in Ioc (0 : ℝ) (t : ℝ), (A j i).drift r.toNNReal ω) =
        ∫ r in Ioc (0 : ℝ) (t : ℝ), b (C.upperPath r.toNNReal ω i) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hrt : r.toNNReal ≤ min T (C.clock j ω) := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
      exact (hd j _ hrt).trans (congrArg b (hp j _ (hrt.trans (min_le_right _ _)) i).1)
    refine ⟨(hn j t ht).trans (congrArg (fun r => Real.sqrt (2*a r)) hPath),?_⟩
    have h := he j t ht
    rw [hD] at h
    change (C.upperPrefix j i).path t ω - (C.upperPrefix j i).path 0 ω -
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (C.upperPath r.toNNReal ω i)) -
      ((C.upperPrefix j i).lowerPush ω t-(C.upperPrefix j i).upperPush ω t) = _ at h
    have h0 : (C.upperPrefix j i).path 0 ω = C.upperPath 0 ω i := (hp j 0 bot_le i).1
    simpa only [doobPairObservation,hPath,h0,hL,hU] using h

end CountableSourceConstruction
end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage
