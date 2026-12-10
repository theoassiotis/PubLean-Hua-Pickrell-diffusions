module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualConfluentConditionalRestart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualJointStartFullKernel

/-! The actual finite mixed joint history gives strict input states and
their literal centered future position and regulator laws. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw ContinuousPathHorizon PositiveTimePathLaw

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {A : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P) (hB := hB) (ℱ := ℱ) (hBa := hBa)
    (hind := hind) A)
  {E₁ : ScalarOneWallExhaustion (Ioo l u) false u}
  {E₂ : ScalarOneWallExhaustion (Ioo l u) true l}
  (X : OneWallLifetimeKernelFamily a b E₁ hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a A.dualDrift E₂ hB ℱ hBa hind)
  (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (Y₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind (A.swap Dₗ Dᵤ hlu))
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (RY : ScalarDiffusionRegularOn a A.dualDrift (Ioo l u))
  (DY : ScalarRegularEndpointLimits a A.dualDrift (Ioo l u) l)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (LY : ℝ≥0) (hbY : LipschitzOnWith LY A.dualDrift (Ioo l u))
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (X₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  {n : ℕ}

local notation "I" => Ioo l u
local notation "Row" => Fin (n+2) → ℝ
local notation "Pair" => Row × Row
local notation "Live" => interlacingLiveSet {z : Pair | equalInterlaces z.1 z.2} I I
local notation "Xi" => interiorStrictChamber I (n+2)
local notation "Kdual" => Y.actualFiniteMixedUpperInteriorKernel (m := n+2)
  Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "H" => actualFiniteMixedEqualNormalizer (n := n+1) R
local notation "Λ" => actualFiniteMixedEqualNormalizedLink (n := n+1) R
local notation "J" => actualFiniteMixedEqualJointDoobKernel (n := n+1)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "η" => fellerDoobEigenvalue

local notation "PositionTail" => C(PositiveTime,Pair)
local notation "Values" => ReflectedPathValues (Fin (n+2)) (Fin (n+2))
local notation "FullTail" => C(PositiveTime,Values)
local notation "FullPath" => C(ℝ≥0,Values)
local notation "Read" => canonicalReflectedPositionPushPaths (ι := Fin (n+2)) (κ := Fin (n+2))

include F in
/-- Recover the genuine deterministic joint restart kernel on the exact
earlier typed history of the supplied full positive-time record. -/
theorem exists_actualFiniteMixedEqual_fullHistoryRestartKernel
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ z', h z' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ∞)
    (xRef : Xi) (zRef : Live)
    (ν : ℝ≥0 → Measure Xi) (hν : ∀ t > 0, IsProbabilityMeasure (ν t))
    (joint : Measure PositionTail) (N : Measure FullTail) [IsProbabilityMeasure N]
    (hView : N.map (fun p : FullTail => canonicalReflectedPair.comp p) = joint)
    (M : MarkovTransitionFamily Live) (hM : ∀ s t, M.kernel s t = J rate h (t-s))
    (hFDD : HasEntranceFiniteDimensionalLaws joint (observe (observationIn zRef id) zRef)
      (fun t => Λ h ∘ₘ ν t) M)
    (hRead : ∀ t : PositiveTime, (fun p => (observationIn zRef id (p t)).val) =ᵐ[joint] fun p => p t)
    (K : Kernel Xi FullPath) [IsMarkovKernel K]
    (hRows : ∀ x, FiniteMixedEqualRestartRow a b zRef x (Λ h) M (K x))
    (hTails : ∀ t : PositiveTime, N.map (restrictCentered t) = K ∘ₘ ν t.val) :
    let Z := finiteMixedEqualPositiveTimeJointObservation zRef
    ∃ (Q : Kernel Live FullPath), IsMarkovKernel Q ∧
      (∀ z ∈ finiteMixedEqualStrictStates l u (n+2),
        FiniteMixedEqualJointFibreLaw a b zRef (Measure.dirac z) M (Q z)) ∧
      (∀ t, Measurable (Z t)) ∧
      (∀ t : PositiveTime, (fun p => (Z t.val p).val) =ᵐ[N] fun p => (p t).1) ∧
      (∀ t : PositiveTime, ∀ᵐ p ∂N, Z t.val p ∈ finiteMixedEqualStrictStates l u (n+2)) ∧
      ∀ (t : PositiveTime) (D : Set FullTail),
        MeasurableSet[entranceHistorySpace Z t.val] D →
        ((N.restrict D).map (restrictCentered t)).map Read =
          (Q ∘ₘ ((N.restrict D).map (Z t.val))).map Read := by
  intro Z
  let β (t : ℝ≥0) := Λ h ∘ₘ ν t
  let : IsMarkovKernel (Λ h) := (actualFiniteMixedEqualNormalizedIntertwining F X Y hlu Dₗ Dᵤ Y₀ hNull
    R RY DY L hb LY hbY hρ hNoise X₀ rate h hh hPos hEigen hH 0).1
  have hβ (t : ℝ≥0) (ht : 0 < t) : IsProbabilityMeasure (β t) := by
    let := hν t ht
    exact inferInstanceAs (IsProbabilityMeasure (Λ h ∘ₘ ν t))
  have hStrict (t : ℝ≥0) (_ : 0 < t) : ∀ᵐ z ∂β t, z ∈ finiteMixedEqualStrictStates l u (n+2) :=
    Measure.ae_comp_of_ae_ae (measurableSet_finiteMixedEqualStrictStates l u (n+2))
      (ae_of_all _ (ae_finiteMixedEqualNormalizedLink_strict R h))
  obtain ⟨z,hz⟩ := (ae_finiteMixedEqualNormalizedLink_strict R h xRef).exists
  obtain ⟨Q,hQ,hQR,hTotal⟩ := F.exists_actualFiniteMixedEqualDoobJointStartFullKernel_total
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
    rate h hh hPos hEigen zRef ⟨z,hz⟩ M hM
  let := hQ
  obtain ⟨hZ,hFDDN⟩ := finiteMixedEqualPositiveTimeJointObservation_fdd zRef joint N hView β M hFDD
  have hReadN (t : PositiveTime) : (fun p => (Z t.val p).val) =ᵐ[N] fun p => (p t).1 := by
    let view (p : FullTail) : PositionTail := canonicalReflectedPair.comp p
    have hViewM : Measurable view := canonicalReflectedPair.continuous_postcomp.measurable
    have hAt := ae_of_ae_map hViewM.aemeasurable (hView.symm ▸ hRead t)
    filter_upwards [hAt] with p hp
    have he := observe_pos (observationIn zRef id) zRef t (view p)
    change (observe (observationIn zRef id) zRef t.val (view p)).val = _
    rw [he]
    exact hp
  have hStrictN (t : PositiveTime) : ∀ᵐ p ∂N, Z t.val p ∈ finiteMixedEqualStrictStates l u (n+2) := by
    have hLaw : N.map (Z t.val) = β t.val := by
      simpa only [add_zero] using (hFDDN t.val t.property).initial
    exact ae_of_ae_map (hZ t.val).aemeasurable (hLaw.symm ▸ hStrict t.val t.property)
  have hShift (t : ℝ≥0) : entranceShiftTransitions M t = M :=
    entranceShiftTransitions_eq_of_elapsed_family M (J rate h) hM t
  refine ⟨Q,hQ,hQR,fun t => (hZ t).measurable,hReadN,hStrictN,?_⟩
  intro t D hD
  exact finiteMixedEqualPositiveTimeFull_map_positionPush_restart A zRef β hβ hStrict
    joint N hView hRead M hShift hFDD Q hQR hTotal K ν hν (fun x => (hRows x).continuation) hTails t D hD

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
