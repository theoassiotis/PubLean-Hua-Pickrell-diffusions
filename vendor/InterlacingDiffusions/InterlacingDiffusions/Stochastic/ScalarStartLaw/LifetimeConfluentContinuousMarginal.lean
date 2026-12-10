module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeConfluentActualDoob
public import InterlacingDiffusions.Kernel.ConfluentDoobEntranceUniqueness
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! A continuous lower path with the actual lifetime Doob entrance law
has the literal confluent determinant marginals. The input concerns
the lower law alone and can be used with upper endpoint reflection. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k) {n : ℕ}

local notation "Y" => interiorStrictChamber I (n+1)
local notation "d" => actualLifetimeRegularDensity F R hNull hc hk

/-- Identify the lower marginal of any continuous realization of
the actual lifetime Doob entrance at a fixed interior coincidence point. -/
theorem lifetimeConfluentEntrance_eq_of_continuous_positionLaw
    {Lb Ld : ℝ≥0} (hb : LipschitzOnWith Lb b I)
    (hd : LipschitzOnWith Ld (fun z => deriv a z-b z) I)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (g : Fin (n+1) → ℝ → ℝ) (rate : ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hJet : ∀ t > 0, ∀ z ∈ I, ContDiffAt ℝ ((n+1)-1 : ℕ) (fun r => d t r z) x₀)
    (h : interiorStrictChamber I (n+1) → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hDet : ∀ y : Y, ENNReal.ofReal (evaluationDeterminant g y.val) = h y)
    (hEigen : ∀ t y, ∫⁻ z, h z ∂actualFellerKMKernel F R hNull hc hk t y =
      fellerDoobEigenvalue rate t * h y)
    (α : ℝ≥0 → Measure Y) (hα : ∀ t > 0, IsProbabilityMeasure (α t))
    (hEnter : IsKernelEntranceLaw
      (fun t => actualFellerKMDoobKernel F R hNull hc hk t (fellerDoobEigenvalue rate t) h) α)
    {ΩPath : Type*} [MeasurableSpace ΩPath] (Q : Measure ΩPath) [IsProbabilityMeasure Q]
    (Z : ℝ≥0 → ΩPath → Fin (n+1) → ℝ) (hZ : ∀ t, Measurable (Z t))
    (hContinuity : ∀ᵐ p ∂Q, Continuous (fun t => Z t p))
    (hZero : ∀ᵐ p ∂Q, Z 0 p = fun _ => x₀)
    (hRead : ∀ t > 0, Q.map (Z t) = (α t).map Subtype.val) :
    let ν := confluentDoobDeterminantMeasure (interiorChamberReferenceMeasure volume I) d g rate x₀
    (∀ t > 0, IsProbabilityMeasure (ν t)) ∧ ∀ t > 0, α t = ν t := by
  intro ν
  let η := fellerDoobEigenvalue rate
  let D : ℝ≥0 → Kernel Y Y := fun t => actualFellerKMDoobKernel F R hNull hc hk t (η t) h
  obtain ⟨_,hMarkov,_⟩ := actualFellerKMDoobKernel_semigroup F R hNull hc hk η h hh hPos
    (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
    (fellerDoobEigenvalue_add rate) hEigen
  have hRef (t : ℝ≥0) : IsProbabilityMeasure (Q.map (Z t)) :=
    (Measure.isProbabilityMeasure_map_iff (hZ t).aemeasurable).mpr inferInstance
  let qlaw (t : ℝ≥0) : ProbabilityMeasure (Fin (n+1) → ℝ) := ⟨_,hRef t⟩
  have hInit : Q.map (Z 0) = Measure.dirac (fun _ => x₀) := by
    rw [Measure.map_congr hZero,Measure.map_const,measure_univ,one_smul]
  have hAgree (t : ℝ≥0) : qlaw t = ambientConfluentEntranceProbability α x₀ hα t := by
    apply ProbabilityMeasure.toMeasure_injective
    change Q.map (Z t) = (ambientConfluentEntranceProbability α x₀ hα t : Measure (Fin (n+1) → ℝ))
    by_cases ht : 0 < t
    · ext A hA
      rw [hRead t ht,ambientConfluentEntranceProbability_apply_pos α x₀ hα ht hA,
        Measure.map_apply measurable_subtype_coe hA]
      rfl
    · rcases nonpos_iff_eq_zero.mp (not_lt.mp ht) with rfl
      rw [hInit,ambientConfluentEntranceProbability,dite_eq_right (lt_irrefl _)]
      rfl
  have hCont : Continuous qlaw := by
    rw [continuous_iff_continuousAt]
    intro t
    have hD := tendstoInDistribution_of_ae_tendsto (l := 𝓝 t)
      (fun u => (hZ u).aemeasurable) (hZ t).aemeasurable
      (hContinuity.mono fun _ hp => hp.continuousAt.tendsto)
    exact hD.tendsto
  have hStart : Tendsto (ambientConfluentEntranceProbability α x₀ hα) (𝓝[Ioi 0] 0)
      (𝓝 (diracProba (fun _ => x₀))) := by
    have h₀ : qlaw 0 = diracProba (fun _ => x₀) := Subtype.ext hInit
    simpa only [h₀] using
      ((hCont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).congr hAgree
  have hRight (t : ℝ≥0) (_ : 0 < t) : Tendsto (ambientConfluentEntranceProbability α x₀ hα)
      (𝓝[Ioi t] t) (𝓝 (ambientConfluentEntranceProbability α x₀ hα t)) := by
    rw [← hAgree t]
    exact ((hCont.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds).congr hAgree
  have hEq : (fun y : Y => ENNReal.ofReal (evaluationDeterminant g y.val)) = h := funext hDet
  have hgPos (y : Y) : 0 < evaluationDeterminant g y.val :=
    ENNReal.ofReal_pos.mp ((hDet y).symm ▸ (hPos y).1)
  have hgMeas : Measurable (fun y : Y => evaluationDeterminant g y.val) := by
    have he : (fun y : Y => evaluationDeterminant g y.val) = ENNReal.toReal ∘ h := by
      funext y
      simp only [Function.comp_apply,← hDet y,ENNReal.toReal_ofReal (hgPos y).le]
    rw [he]
    exact ENNReal.measurable_toReal.comp hh
  have hgEig (t : ℝ≥0) (y : Y) :
      (∫⁻ z, ENNReal.ofReal (evaluationDeterminant g z.val) ∂actualFellerKMKernel F R hNull hc hk t y) =
        η t * ENNReal.ofReal (evaluationDeterminant g y.val) := by
    change (∫⁻ z, (fun z : Y => ENNReal.ofReal (evaluationDeterminant g z.val)) z
      ∂actualFellerKMKernel F R hNull hc hk t y) =
        η t * (fun z : Y => ENNReal.ofReal (evaluationDeterminant g z.val)) y
    rw [hEq]
    exact hEigen t y
  obtain ⟨hν,_,_⟩ := lifetimeConfluentDoob_entranceLaw_of_actual_eigenfunction F R hNull hc hk
    hb hd hx₀ g rate hg hW hJet hgMeas hgPos hgEig
  let μ := interiorChamberReferenceMeasure (n := n+1) volume I
  let : SigmaFinite μ := sigmaFinite_interiorChamberReferenceMeasure volume R.isOpen
  have hLiteral (t : ℝ≥0) (ht : 0 < t) :
      densityKernel μ (strictDoobDeterminantDensity (I := I) d g rate t) = D t := by
    rw [densityKernel_lifetime_strictDoobDeterminant_eq_actual F R hNull hc hk g rate hgMeas hgPos ht,hEq]
  exact ⟨hν,confluentDoobDeterminant_entranceLaw_unique_of_weak_right R.isOpen μ d g rate x₀ hg hW hJet
    (fun t _ => measurable_lifetime_strictDoobDeterminantDensity F R hNull hc hk g rate hgMeas t)
    D hLiteral (fun t _ => hMarkov t) hν α hα hEnter hStart hRight⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
