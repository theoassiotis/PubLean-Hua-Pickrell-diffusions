module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularConfluentRestart
public import InterlacingDiffusions.Stochastic.PositiveTimeRestartExit
public import InterlacingDiffusions.Stochastic.UnequalPositiveTimeCoincidence

/-! The actual unequal two-wall coupling has continuous positions from
an interior coincidence configuration. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2000000
set_option Elab.async false
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage

open ScalarStartLaw ScalarTwoRegularSiegmundFamily ContinuousPathHorizon PositiveTimePathLaw
open Reflection (initialContactTime initialContactTime_pos initialContactTime_antitone initialContactTime_tendsto)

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
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  {c : ℝ} {E : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily W.diffusion W.dualDrift E hB ℱ hBa hind) (hc : c ∈ Ioo l u)
  {n : ℕ}

local notation "Interior" => Ioo l u
local notation "Xi" => interiorStrictChamber Interior (n+2)
local notation "Y" => interiorStrictChamber Interior (n+1)
local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)
local notation "H" => actualTwoRegularUnequalNormalizer a b l u c n
local notation "Λ" => actualTwoRegularUnequalNormalizedLink a b l u c n
local notation "η" => fellerDoobEigenvalue
local notation "Ki" => F.actualTwoRegularInteriorUpperKernel (n := n) hlu hNull L hb R
local notation "KiFin" => F.actualTwoRegularInteriorUpperKernel_isFinite (n := n) hlu hNull L hb R
local notation "K" => F.twoRegularConfluentDoobKernel (n := n+1) hlu hNull L hb R
local notation "Kdual" => actualFellerKMKernel (n := n+1) G (dualInteriorRegular (E := W)) hNull hc
  (one_div_pos.mpr (mul_pos (W.regular.positive c (mem_univ c)) one_pos))
local notation "J" => F.actualTwoRegularUnequalYDoobKernel (n := n+1) hlu hNull L hb R G hc
local notation "density" => F.twoRegularConfluentScalarDensity hlu hNull L hb R
local notation "ref" => interiorChamberReferenceMeasure (n := n+2) volume Interior

include Dₗ Dᵤ in
/-- The literal Appendix 6.2 upper entrance and normalized dual fibre
produce the continuous two-regular position law from coincidence.
Each positive-time restart retains the actual joint Doob transition on
the carrier with both upper reflecting walls. -/
theorem exists_twoRegularUnequalDoob_continuousPositions_from_coincidence
    {Cd : ℝ≥0} (hDual : LipschitzOnWith Cd (fun z => deriv a z-b z) Interior)
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ⊤)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ⊤)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Interior) (g : Fin (n+2) → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+2)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ Interior, ContDiffAt ℝ ((n+2)-1 : ℕ) (fun z => F.reflectedLebesgueDensity hlu hNull L hb R t z y) x₀)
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
  let : SigmaFinite ref := sigmaFinite_interiorChamberReferenceMeasure volume isOpen_Ioo
  let H₁ (x : Xi) := ENNReal.ofReal (evaluationDeterminant g x.val)
  have hEq : H₁ = H h := funext hDet
  have hgPos (x : Xi) : 0 < evaluationDeterminant g x.val :=
    ENNReal.ofReal_pos.mp ((hDet x).symm ▸ (hH x).1)
  have hHMeas : Measurable (H h) := measurable_actualTwoRegularUnequalNormalizer h hh
  have hgMeas : Measurable (fun x : Xi => evaluationDeterminant g x.val) := by
    have he : (fun x : Xi => evaluationDeterminant g x.val) = ENNReal.toReal ∘ H h := by
      funext x
      change evaluationDeterminant g x.val = (H h x).toReal
      rw [← congrFun hEq x, show H₁ x = ENNReal.ofReal (evaluationDeterminant g x.val) from rfl,
        ENNReal.toReal_ofReal (hgPos x).le]
    rw [he]
    exact ENNReal.measurable_toReal.comp hHMeas
  have hgEig (t : ℝ≥0) (x : Xi) : ∫⁻ z, H₁ z
      ∂(F.twoRegularConfluentKilledKernel (n := n+1) hlu hNull L hb R t x) = η rate t * H₁ x := by
    rw [hEq,F.twoRegularConfluentKilledKernel_eq_actualInteriorUpper hlu hNull L hb R t]
    exact F.actualTwoRegularUnequalNormalizer_eigen hlu hNull L hb R G hc rate h hh hEigen t x
  obtain ⟨hν,hEntrance,hWeak⟩ := F.twoRegularConfluentDoob_entranceLaw_of_killed_eigenrelation
    hlu hNull L hb R hDual hx₀ g rate hg hW hJet hgMeas hgPos hgEig
  have hEnt : IsKernelEntranceLaw (fun t => hTransform (Ki t) (η rate t) (H h)) ν := by
    intro s t hs ht
    have he := F.densityKernel_twoRegular_strictDoobDeterminant_eq_actual hlu hNull L hb R
      g rate hgMeas hgPos ht
    change densityKernel ref (strictDoobDeterminantDensity (I := Interior) density g rate t) =
      hTransform (Ki t) (η rate t) H₁ at he
    rw [hEq] at he
    change hTransform (Ki t) (η rate t) (H h) ∘ₘ ν s = ν (s+t)
    rw [← he]
    exact hEntrance s t hs ht
  obtain ⟨Ppath,M,joint,hPpath,hJoint,hMK,hGeom,hTails,hLaw,hPath⟩ :=
    exists_twoRegularUnequalDoob_positiveTime_positions_with_restarts F hlu hNull L hb R Dₗ Dᵤ G hc
      rate h hh hPosFin hEigen hH z₀ ν hν hEnt
  let : IsMarkovKernel Ppath := hPpath
  let : IsProbabilityMeasure joint := hJoint
  let : IsMarkovKernel (Λ h) := actualTwoRegularUnequalNormalizedLink_isMarkov h hh hH
  let κ := Ppath ∘ₖ Λ h
  let : IsMarkovKernel κ := inferInstanceAs (IsMarkovKernel (Ppath ∘ₖ Λ h))
  let read : C(Pair,Fin (n+2) → ℝ) := ⟨Prod.fst,continuous_fst⟩
  let Zpath (x : Xi) (t : ℝ≥0) (p : C(ℝ≥0,Pair)) : Xi :=
    twoRegularInteriorUpperObservation x (observationIn z₀ id (p t))
  obtain ⟨U,hUK,hZm,hUpper⟩ :=
    F.actualTwoRegularNormalizedRestart_upperFDD hlu hNull L hb R G hc
      rate h hh hPosFin hEigen hH z₀ Ppath M hMK hPath
  have hU (s t : ℝ≥0) : U.kernel s t = K (t-s) (η rate (t-s)) H₁ := by
    rw [hEq]
    exact hUK s t
  have hExit := F.twoRegularDoob_restartKernel_uniform_exit hlu hNull L hb R hDual hx₀
    g rate hg hW hgMeas hgPos hgEig κ read Zpath hZm (fun x => (hUpper x).2.2.1) U hU
    (fun x => (hUpper x).2.2.2)
  have hMap (t : ℝ≥0) (ht : 0 < t) :
      (ambientConfluentEntranceProbability ν x₀ hν t : Measure (Fin (n+2) → ℝ)) = (ν t).map Subtype.val := by
    ext A hA
    rw [ambientConfluentEntranceProbability_apply_pos ν x₀ hν ht hA,
      Measure.map_apply measurable_subtype_coe hA]
    rfl
  have hTail (t : PositiveTime) : joint.map (PositiveTimePathLaw.restrict t) = κ ∘ₘ ν t.val := by
    rw [hTails,Measure.comp_assoc]
  have hLim := ae_tendsto_zero_of_weak_concentration_and_kernel_exit joint κ ν hν
    (Subtype.val : Xi → Fin (n+2) → ℝ) measurable_subtype_coe read (fun _ => x₀)
    (ambientConfluentEntranceProbability ν x₀ hν) hMap hWeak hExit
    initialContactTime initialContactTime_antitone initialContactTime_pos initialContactTime_tendsto
    (fun j => hTail ⟨initialContactTime j,initialContactTime_pos j⟩)
  obtain ⟨Q,hQ,hQpos,hInit⟩ := exists_attach_unequal_coincidence x₀ joint
    (hGeom.mono fun p hp t => (hp t).1) hLim
  refine ⟨hν,κ,Q,M,inferInstance,hQ,hInit,hMK,fun x => ⟨(hUpper x).1,(hUpper x).2.1⟩,?_⟩
  rw [hQpos]
  exact ⟨hGeom,hTail,hLaw⟩

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
