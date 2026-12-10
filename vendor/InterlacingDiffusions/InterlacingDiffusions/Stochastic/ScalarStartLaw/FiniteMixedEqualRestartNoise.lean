module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualFullRestartKernel
public import InterlacingDiffusions.Stochastic.CanonicalBrownianVectorLaw
public import InterlacingDiffusions.Stochastic.CanonicalVectorNoiseMixture

/-! The finite mixed strict restart and every probability mixture retain
the same Brownian vector law and independence from the lower path. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open PositiveTimePathLaw ContinuousPathHorizon

variable {a b : ℝ → ℝ} {l u : ℝ} {m : ℕ}

local notation "Xi" => interiorStrictChamber (Ioo l u) m
local notation "Live" => EqualInitialLive (Ioo l u) m
local notation "Values" => ReflectedPathValues (Fin m) (Fin m)
local notation "Path" => C(ℝ≥0,Values)
local notation "BPath" => C(ℝ≥0,Fin m → ℝ)
local notation "drivers" => (fun p : Path => canonicalReflectedDriverVector.comp p)

/-- All normalized strict rows and their mixtures have one common
Brownian vector law, with independent increments in the canonical
filtration and independence from the entire lower path. -/
theorem exists_finiteMixedEqualRestart_mixtureNoise
    (zRef : Live) (Λ : Kernel Xi Live) (M : MarkovTransitionFamily Live)
    (Q : Kernel Xi Path) [IsMarkovKernel Q] (xRef : Xi)
    (hRow : ∀ x, FiniteMixedEqualRestartRow a b zRef x Λ M (Q x)) :
    ∃ W : Measure BPath, IsProbabilityMeasure W ∧
      (∀ᵐ p ∂W, p 0 = 0) ∧
      (∀ i, IsBrownianReal (fun (t : ℝ≥0) (p : BPath) => p t i) W) ∧
      iIndepFun (fun i => brownianVectorCoordinate i) W ∧
      (∀ x, (Q x).map drivers = W) ∧
      (∀ s : ℝ≥0, W.map (elapsedAdditive s) = W) ∧
      ∀ μ : Measure Xi, IsProbabilityMeasure μ →
        (Q ∘ₘ μ).map drivers = W ∧
        (∀ s t : ℝ≥0, s ≤ t → Indep
          (MeasurableSpace.comap (fun p : Path => (p t).2.2.2-(p s).2.2.2) inferInstance)
          (canonicalFiltration s) (Q ∘ₘ μ)) ∧
        IndepFun drivers (fun p : Path => canonicalReflectedLowerRow.comp p) (Q ∘ₘ μ) := by
  have hBrown (x : Xi) (i : Fin m) : IsBrownianReal
      (fun (t : ℝ≥0) (p : Path) => canonicalReflectedDriver i (p t)) (Q x) :=
    ((hRow x).continuation.sder i).choose
  obtain ⟨W,hW,hZero,hB,hRows,_,hStationary⟩ :=
    exists_canonicalReflectedDriverVector_mixture_law_of_brownian Q xRef hBrown
      (fun x => (hRow x).driversIndependent)
  let := hW
  have hBMeas : Measurable drivers :=
    canonicalReflectedDriverVector.continuous_postcomp.measurable
  have hInd : iIndepFun (fun i => brownianVectorCoordinate i) W := by
    let join (p : BPath) (i : Fin m) := brownianVectorCoordinate i p
    have hJoin : Measurable join := Measurable.of_eval measurable_brownianVectorCoordinate
    have hEach (i : Fin m) := (measurable_brownianVectorCoordinate i).comp hBMeas
    apply (iIndepFun_iff_map_fun_eq_pi_map
      (fun i => (measurable_brownianVectorCoordinate i).aemeasurable)).mpr
    have hSource := (hRow xRef).driversIndependent.map_fun_eq_pi_map (fun i => (hEach i).aemeasurable)
    change (Q xRef).map (join ∘ drivers) = _ at hSource
    change W.map join = _
    rw [← hRows xRef,Measure.map_map hJoin hBMeas,hSource]
    congr 1
    funext i
    rw [Measure.map_map (measurable_brownianVectorCoordinate i) hBMeas]
  refine ⟨W,hW,hZero,hB,hInd,hRows,hStationary,?_⟩
  intro μ hμ
  let := hμ
  exact canonicalReflectedVectorNoise_mixture μ Q W hRows
    (fun x => (hRow x).vectorIndependent) (fun x => (hRow x).lowerIndependent)

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
