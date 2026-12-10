module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.HalfLineBrownianPairWallCoupling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.HalfLineBrownianPairWallOrdering
import Mathlib.Tactic

/-! The constructed physical-wall coupling in Proposition 3.6, with its
original independent Brownian drivers, contact pushes, and strict upper order. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open RandomInitialSourceBrownianBasis
attribute [local instance] gaussianSequenceMeasure_probability completion_probability constructedBrownianDriverMeasure_probability

local notation "X" => halfLineBrownianCanonicalKilled
local notation "Y" => halfLineBrownianCanonicalFamilies.primal
local notation "G" => halfLineBrownianCanonicalFamilies.dual
local notation "hNull" =>
  scalar_null_initial gaussianSequenceMeasure constructedBrownian constructedBrownian_isBrownianReal
local notation "R" => halfLineBrownianR
local notation "D" => halfLineBrownianD
local notation "hc₁" => (by norm_num : (1 : ℝ) ∈ Ioi 0)
local notation "hk₁" => (by norm_num : (0 : ℝ) < 1)
local notation "q" => (⟨1,hc₁⟩ : Ioi (0 : ℝ))
local notation "v" => (⟨2,by norm_num⟩ : Ioi (0 : ℝ))
local notation "hN" => (fun _ hx _ hy hxy => halfLineBrownian_noise hx hy hxy)
local notation "Λ" => actualAbsorbingLeftEqualNormalizedLink (n := 0) (c := 1) (k := 1) R (fun _ => 1)


local notation "hk₂" => (by norm_num : (0 : ℝ) < 2)
local notation "huv" => (by norm_num : (q : ℝ) < (v : ℝ))
local notation "hHb" => (((measurable_pi_apply 0).comp measurable_subtype_coe).ennreal_ofReal :
  Measurable halfLineBrownianH)

open ContinuousPathHorizon

open OneWallRegularTwoLevelStage

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (B : (Fin 2 ⊕ Fin 1) → ℝ≥0 → Ω → ℝ)
  (hB : ∀ i, IsBrownianReal (B i) P) (hBm : ∀ i t, Measurable (B i t))
  (hBi : iIndepFun (fun i ω t => B i t ω) P)
  (x : HalfLineBrownianPairWallState)

local notation "V" => ReflectedPathValues (Fin 2) (Fin 1)
local notation "w" => InterlacingWallIndices.unequal 1
local notation "hf" => (halfLineBrownianH ∘ (liveYProjection : HalfLineBrownianPairLive → HalfLineBrownianState))
local notation "η" => fellerDoobEigenvalue 0
local notation "K" => halfLineBrownianPairWallJointBase

include hB hBm hBi in
/-- A single actual continuous wall-start reflected system, with both original
physical pushes and independent upper Brownian drivers. Both row laws are
the actual displayed Doob semigroups. -/
theorem exists_halfLineBrownianPairWall_continuousCoupling_strict :
    ∃ (ν : Measure C(ℝ≥0,V)) (hν : IsProbabilityMeasure ν),
      letI := hν
      let J (t : ℝ≥0) (f : C(ℝ≥0,V)) :=
        observationIn (halfLineBrownianPairWallStart x) (fun z : V => z.1) (f t)
      ∃ (M : MarkovTransitionFamily HalfLineBrownianPairLive)
        (hJ : ∀ t, StronglyMeasurable (J t)),
      HasCanonicalOneWallReflectedSDER ν halfLineBrownianA halfLineBrownianB (Ioi 0) w true 0 ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : C(ℝ≥0,V) =>
          canonicalReflectedDriverVector (f t)-canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) ν) ∧
      iIndepFun (fun i (f : C(ℝ≥0,V)) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : C(ℝ≥0,V) => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ HalfLineBrownianPairLive ∧ StrictMono ((f t).1.1) ∧ (J t f).val=(f t).1) ∧
      (∀ s t, M.kernel s t=halfLineBrownianPairWallJoint (t-s)) ∧
      HasMarkovFiniteDimensionalLaws ν J (halfLineBrownianPairWallLink x) M ∧
      ν.map (fun f => halfLineBrownianPairWallUpperObservation x (J 0 f))=Measure.dirac x ∧
      HasNaturalMarkovProperty ν (fun t f => halfLineBrownianPairWallUpperObservation x (J t f))
        (fun t => ((measurable_halfLineBrownianPairWallUpperObservation x).comp (hJ t).measurable).stronglyMeasurable)
        halfLineBrownianPairWallTransitions ∧
      HasNaturalMarkovProperty ν (fun t => liveYProjection ∘ J t)
        (fun t => (measurable_liveYProjection.comp (hJ t).measurable).stronglyMeasurable)
        halfLineBrownianPairWallLowerTransitions ∧
      ∀ t, ∀ᵐ f ∂ν, (halfLineBrownianPairWallUpperObservation x (J t f)).val=(f t).1.1 := by
  obtain ⟨ν,hν,M,hJ,hS,hV,hD,hI,hPhys,hMK,hFDD,hInit,hUpper,hLower,hRead⟩ :=
    exists_halfLineBrownianPairWall_continuousCoupling P B hB hBm hBi x
  let _ : IsProbabilityMeasure ν := hν
  let J (t : ℝ≥0) (f : C(ℝ≥0,V)) :=
    observationIn (halfLineBrownianPairWallStart x) (fun z : V => z.1) (f t)
  have hStrict : ∀ᵐ f ∂ν, ∀ t, StrictMono ((f t).1.1) :=
    ae_strictMono_of_halfLineBrownianPairWallKernel ν x
      (fun t f => halfLineBrownianPairWallUpperObservation x (J t f))
      (fun t => ((measurable_halfLineBrownianPairWallUpperObservation x).comp (hJ t).measurable).stronglyMeasurable)
      hUpper hInit (fun t f => (f t).1.1)
      (fun t => measurable_fst.comp (measurable_fst.comp (ContinuousMap.measurable_eval t)))
      (fun t => (hRead t).mono (fun _ h => h.symm))
      (ae_of_all _ fun f => continuous_fst.comp (continuous_fst.comp f.continuous))
  refine ⟨ν,hν,M,hJ,hS,hV,hD,hI,?_,hMK,hFDD,hInit,hUpper,hLower,hRead⟩
  filter_upwards [hPhys,hStrict] with f hp hs t
  exact ⟨(hp t).1,hs t,(hp t).2⟩

/-- Proposition 3.6 at the physical reflecting-wall start (0,b), on actual
constructed independent Brownian drivers, with the literal source fibre
and the upper reflecting-Brownian collision-killed h-transform. -/
theorem proposition36_wallStart (b : ℝ) (hb : 0<b) :
    type_of% (exists_halfLineBrownianPairWall_continuousCoupling_strict
      (constructedBrownianDriverMeasure (Fin 2 ⊕ Fin 1))
      (constructedBrownianDriver (Fin 2 ⊕ Fin 1))
      (constructedBrownianDrivers_contract (Fin 2 ⊕ Fin 1)).1
      (constructedCouplingDriver_measurable (Fin 2 ⊕ Fin 1))
      (constructedBrownianDrivers_iIndepFun_paths (Fin 2 ⊕ Fin 1))
      (halfLineBrownianPairWallZeroStart b hb)) :=
  exists_halfLineBrownianPairWall_continuousCoupling_strict
    (constructedBrownianDriverMeasure (Fin 2 ⊕ Fin 1))
    (constructedBrownianDriver (Fin 2 ⊕ Fin 1))
    (constructedBrownianDrivers_contract (Fin 2 ⊕ Fin 1)).1
    (constructedCouplingDriver_measurable (Fin 2 ⊕ Fin 1))
    (constructedBrownianDrivers_iIndepFun_paths (Fin 2 ⊕ Fin 1))
    (halfLineBrownianPairWallZeroStart b hb)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
