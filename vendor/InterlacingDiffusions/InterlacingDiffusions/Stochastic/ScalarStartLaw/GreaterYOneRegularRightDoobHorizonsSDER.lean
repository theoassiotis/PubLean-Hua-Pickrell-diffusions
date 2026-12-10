module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightDoobHorizons
public import InterlacingDiffusions.Stochastic.ReflectedChangeMeasure
public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalHorizon

/-! Actual original-coefficient upper equations under an absolutely
continuous horizon law preserving the original Brownian upper drivers. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1200000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {I : Set ℝ} {wall : ℝ}
  {y : Fin (n+1) → ℝ} {G : LowerRow ℱ n I wall (fun _ => y)}
  {E : ScalarOneWallExhaustion I false wall} {x : Fin n → ℝ} {a b : ℝ → ℝ}
  {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (C : StageConstruction (a := a) (b := b) (XB := XB) (hXB := hXB)
    (hXBa := hXBa) (hindX := hindX) G E x)


local notation "κ" => (fun j => clock G (C.delta j) (E.cutoff j) (scalarInteriorHorizon j))
local notation "X" => path G E C.delta x C.prefixes
local notation "LP" => lowerPush G E C.delta x C.prefixes
local notation "UP" => upperPush G E C.delta x C.prefixes
local notation "Z" => C.doobPairObservation
local notation "w" => InterlacingWallIndices.greaterY n

variable (Q : Measure Ω) [IsProbabilityMeasure Q]
  (hXBQ : ∀ i, IsBrownianReal (XB i) Q)
  (hindXQ : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) Q)
  (hac : Q ≪ P) (T : ℝ≥0)

/-- The literal original prefix after the change of probability law,
clipped only at the common physical stage and observation horizon. -/
def StageConstruction.doobTiltedPrefix (j : ℕ) (i : Fin n) :
    ReflectedPrefixEquation Q (XB i) (hXBQ i) ℱ (hXBa i) (hindXQ i)
      (fun z => Real.sqrt (2*a z)) b
      (lower G (C.delta j) (E.cutoff j) (scalarInteriorHorizon j) i)
      (upper G (C.delta j) (E.cutoff j) (scalarInteriorHorizon j) i)
      (fun ω => min T (κ j ω)) :=
  ((C.upperPrefix j i).changeMeasure (hXBQ i) (hindXQ i) hac).restrictPrefix
    (fun ω => min T (κ j ω)) (Eventually.of_forall fun _ => min_le_right _ _)
    _ _ (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)

include hac in
/-- The actual original paths and individual regulators give genuine
local SDER data on every surviving deterministic tilted horizon. No drift
change or replacement of the driving upper Brownian records is made. -/
theorem StageConstruction.exists_doobContactHorizon_of_absolutelyContinuous
    (hLive : ∀ᵐ ω ∂Q, (T : WithTop ℝ≥0) < G.collisionTime ω) :
    ∃ A : ReflectedContactHorizon Q hXBQ ℱ hXBa hindXQ a b
        (oneWallLowerContactGap w false wall) (oneWallUpperContactGap w false wall) Z T,
      A.lowerPush = LP ∧ A.upperPush = UP := by
  let A := C.doobTiltedPrefix Q hXBQ hindXQ hac T
  have hLU := C.individual_pushes_adapted
  refine ⟨{
    lowerPush := LP
    upperPush := UP
    lowerPush_adapted := hLU.1
    upperPush_adapted := hLU.2
    cutoff := fun j ω => min T (κ j ω)
    lo := fun j => lower G (C.delta j) (E.cutoff j) (scalarInteriorHorizon j)
    hi := fun j => upper G (C.delta j) (E.cutoff j) (scalarInteriorHorizon j)
    equation := A
    covers := ?_
    contact := ?_
    physical_equation := ?_
  },rfl,rfl⟩
  · filter_upwards [hLive,hac.ae_le C.eventually_observe_live,hac.ae_le C.patch] with ω hLive hObs hp
    obtain ⟨j,hj⟩ := (hObs T hLive).exists
    refine ⟨j,fun t ht => le_min ht (ht.trans hj.1.le),fun t ht i => ?_⟩
    exact hp j t (ht.trans hj.1.le) i
  · intro i
    have hC (j : ℕ) := (A j i).lower_contact.and (A j i).upper_contact
    filter_upwards [ae_all_iff.mpr hC,hac.ae_le C.patch] with ω hc hp j
    constructor
    · filter_upwards [(hc j).1,ae_restrict_mem measurableSet_Iic] with t ht hmem
      have htκ := hmem.trans (min_le_right _ _)
      have hEq : (A j i).path t ω = X t ω i := (hp j t htκ i).1
      have hWall : lower G (C.delta j) (E.cutoff j) (scalarInteriorHorizon j) i ω t = G.path t ω i.castSucc :=
        congrFun (walls_eq_path G _ _ _ ω t htκ) i.castSucc
      change X t ω i-G.path t ω i.castSucc = 0
      exact sub_eq_zero.mpr (hEq.symm.trans (ht.trans hWall))
    · filter_upwards [(hc j).2,ae_restrict_mem measurableSet_Iic] with t ht hmem
      have htκ := hmem.trans (min_le_right _ _)
      have hEq : (A j i).path t ω = X t ω i := (hp j t htκ i).1
      have hWall : upper G (C.delta j) (E.cutoff j) (scalarInteriorHorizon j) i ω t = G.path t ω i.succ :=
        congrFun (walls_eq_path G _ _ _ ω t htκ) i.succ
      change G.path t ω i.succ-X t ω i = 0
      exact sub_eq_zero.mpr ((ht.trans hWall).symm.trans hEq)
  · intro i
    filter_upwards [hac.ae_le C.patch,
        ae_all_iff.mpr fun j => (A j i).integral_equation,
        ae_all_iff.mpr fun j => (A j i).noise_prefix,
        ae_all_iff.mpr fun j => (A j i).drift_prefix] with ω hp he hn hd j t ht
    have htκ := ht.trans (min_le_right _ _)
    obtain ⟨hPath,hL,hU⟩ := hp j t htκ i
    have hD : (∫ r in Ioc (0 : ℝ) (t : ℝ), (A j i).drift r.toNNReal ω) =
        ∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω i) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hrt : r.toNNReal ≤ min T (κ j ω) := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
      exact (hd j _ hrt).trans (congrArg b (hp j _ (hrt.trans (min_le_right _ _)) i).1)
    refine ⟨(hn j t ht).trans (congrArg (fun r => Real.sqrt (2*a r)) hPath),?_⟩
    have h := he j t ht
    rw [hD] at h
    change ((C.prefixes j).equation i).path t ω - ((C.prefixes j).equation i).path 0 ω -
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal ω i)) -
      (((C.prefixes j).equation i).lowerPush ω t-((C.prefixes j).equation i).upperPush ω t) = _ at h
    have hPath' : ((C.prefixes j).equation i).path t ω = X t ω i := hPath
    simpa only [StageConstruction.doobPairObservation,hPath',(C.prefixes j).initial i ω,
      path_initial,hL,hU] using h

end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage
