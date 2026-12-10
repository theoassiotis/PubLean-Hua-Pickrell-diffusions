module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualJointFibreLaw
public import InterlacingDiffusions.Stochastic.ContinuousPathLawMeasurableRaw

/-! The original deterministic strict joint finite mixed restart laws
form one Borel full-path kernel on their actual source carrier. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw OneWallLifetimeKernelFamily ContinuousPathHorizon PositiveTimePathLaw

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
    (Real.sqrt (a x)-Real.sqrt (a y)) ^ 2 ≤ ρ |x-y|)
  (X₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  {n : ℕ}

local notation "Row" => Fin (n+1) → ℝ
local notation "Pair" => Row × Row
local notation "weak" => {z : Pair | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak (Ioo l u) (Ioo l u)
local notation "Physical" => interlacingLiveSet weak (Icc l u) (Ico l u)
local notation "Xi" => interiorStrictChamber (Ioo l u) (n+1)
local notation "Values" => ReflectedPathValues (Fin (n+1)) (Fin (n+1))
local notation "Kdual" => actualFiniteMixedUpperInteriorKernel (m := n+1) Y Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "J" => actualFiniteMixedEqualJointDoobKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀

local notation "Path" => C(ℝ≥0,Values)
local notation "PositionPath" => C(ℝ≥0,Pair)
local notation "read" => canonicalReflectedPositions (ι := Fin (n+1)) (κ := Fin (n+1))



local notation "Strict" => ↥(finiteMixedEqualStrictStates l u (n+1))

include F in
/-- Strict deterministic pairs give a Borel kernel of the original
full reflected equations and the literal joint Doob finite-dimensional laws. -/
theorem exists_actualFiniteMixedEqualDoobJointStartFullKernel
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = fellerDoobEigenvalue rate t * h y)
    (z₀ : Live) (M : MarkovTransitionFamily Live) (hM : ∀ s t, M.kernel s t = J rate h (t-s)) :
    ∃ Q : Kernel Strict Path, IsMarkovKernel Q ∧
      ∀ z : Strict, FiniteMixedEqualJointFibreLaw a b z₀ (Measure.dirac z.val) M (Q z) := by
  have hRows (z : Strict) : ∃ ν : Measure Path,
      FiniteMixedEqualJointFibreLaw a b z₀ (Measure.dirac z.val) M ν := by
    obtain ⟨x,y,hy⟩ := exists_finiteMixedStrictFibrePair_eq_of_mem z.property
    let μ : Measure (StrictEqualInitialFibre x) := Measure.dirac y
    let : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
    obtain ⟨ν,N,hN,hLaw⟩ := F.exists_actualFiniteMixedEqualDoobFullLaw_on_strictFibre
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ x μ rate h hh hPosFin hEigen z₀
    have he : N = M := by
      have hk : N.kernel = M.kernel := funext fun s => funext fun t => (hN s t).trans (hM s t).symm
      cases N
      cases M
      cases hk
      rfl
    have hInit : μ.map StrictEqualInitialFibre.pair = Measure.dirac z.val := by
      rw [show μ = Measure.dirac y from rfl,
        Measure.map_dirac' StrictEqualInitialFibre.pair_embedding.measurable,hy]
    exact ⟨ν,hInit ▸ he ▸ hLaw⟩
  choose ν hν using hRows
  let (z : Strict) : IsProbabilityMeasure (ν z) := (hν z).probability
  let μ (z : Strict) := (ν z).map read
  have hRead : Measurable read := measurable_canonicalReflectedPositions
  let (z : Strict) : IsProbabilityMeasure (μ z) :=
    (Measure.isProbabilityMeasure_map_iff hRead.aemeasurable).2 inferInstance
  have hS : MeasurableSet (Live : Set Pair) := interlacingLiveSet_measurableSet
    (isClosed_equalInterlacing (n+1)) isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed
  let O (t : ℝ≥0) (p : PositionPath) := observationIn z₀ id (p t)
  have hO (t : ℝ≥0) : Measurable (O t) :=
    (measurable_observationIn hS z₀ measurable_id).comp (ContinuousMap.measurable_eval t)
  have hRaw (z : Strict) (t : ℝ≥0) : (fun p => (O t p).val) =ᵐ[μ z] fun p => p t := by
    apply (ae_map_iff hRead.aemeasurable (measurableSet_eq_fun
      (measurable_subtype_coe.comp (hO t)) (ContinuousMap.measurable_eval t))).mpr
    exact ((hν z).fixedTime t).mono fun p hp =>
      observationIn_coe_of_mem z₀ id (p t).1 hp
  have hFDD (z : Strict) : HasMarkovFiniteDimensionalLaws (μ z) O (Measure.dirac z.val) M :=
    (hν z).jointFDD.map_base read hRead (fun t => (hO t).comp hRead) hO (fun _ _ => rfl)
  let init : Kernel Strict Live := Kernel.deterministic Subtype.val measurable_subtype_coe
  have hMu : Measurable μ := measurable_continuousPathLaw_of_markovFDD_observation_ae
    μ init M Subtype.val measurable_subtype_coe (fun _ => O) (fun _ => hO) hRaw hFDD
  let Q : Kernel Strict Path := ⟨ν,measurable_finiteMixedEqualCanonicalReflectedLaw_of_position_law
    A ν (fun z => (hν z).continuation) hMu⟩
  exact ⟨Q,⟨fun z => (hν z).probability⟩,hν⟩

include F in
/-- The strict Borel path rows extend to the entire interior observation
carrier, with a fixed genuine strict row as a measurable fallback. -/
theorem exists_actualFiniteMixedEqualDoobJointStartFullKernel_total
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = fellerDoobEigenvalue rate t * h y)
    (z₀ : Live) (zRef : Strict) (M : MarkovTransitionFamily Live)
    (hM : ∀ s t, M.kernel s t = J rate h (t-s)) :
    ∃ Q : Kernel Live Path, IsMarkovKernel Q ∧
      (∀ z ∈ finiteMixedEqualStrictStates l u (n+1),
        FiniteMixedEqualJointFibreLaw a b z₀ (Measure.dirac z) M (Q z)) ∧
      ∀ z, ∃ y : Strict, FiniteMixedEqualJointFibreLaw a b z₀ (Measure.dirac y.val) M (Q z) := by
  classical
  obtain ⟨Q,hQ,hRow⟩ := F.exists_actualFiniteMixedEqualDoobJointStartFullKernel
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ rate h hh hPosFin hEigen z₀ M hM
  let := hQ
  let pick (z : Live) : Strict := if hz : z ∈ finiteMixedEqualStrictStates l u (n+1) then ⟨z,hz⟩ else zRef
  have hPick : Measurable pick :=
    (measurable_id : Measurable (id : Strict → Strict)).dite measurable_const
      (measurableSet_finiteMixedEqualStrictStates l u (n+1))
  let Q' := Q.comap pick hPick
  refine ⟨Q',inferInstance,?_,fun z => ⟨pick z,hRow (pick z)⟩⟩
  intro z hz
  rw [show Q' z = Q (pick z) from rfl,show pick z = ⟨z,hz⟩ by exact dite_eq_left hz]
  exact hRow ⟨z,hz⟩

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
