module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualActualWindowBounds
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualWindowDecoder
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualLowerRawBound
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualWindowShells
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualFirstLimitInterior

/-! The genuine finite mixed determinant entrance starts as a continuous
joint path with its first lower position strictly below the coincidence. -/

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

attribute [local instance] constructedBrownianDriverMeasure_probability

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
local notation "Ids" => Fin (n+2)
local notation "Ωdrv" => ConstructedBrownianDriverSpace Ids
local notation "Pdrv" => constructedBrownianDriverMeasure Ids
local notation "ReadLower" => (⟨Prod.snd,continuous_snd⟩ : C(Pair,Row))
local notation "V" => constructedOneWallUpperFamilies (W := E₂) (n := n+1) RY DY LY hbY hρ hNoise
local notation "rawStart" => (fun (y : Xi) (i : Ids) =>
  (⟨y.val i,mem_insert_of_mem l (y.property.2 i)⟩ : ↑(insert l I : Set ℝ)))
local notation "raw" => (fun y : Xi => oneWallUpperVectorPath V (rawStart y))
local notation "τ" => (fun y : Xi => oneWallUpperJointClock V (rawStart y))
local notation "νY" => (volume.withDensity (actualPhysicalDualSpeed I a b ((l+u)/2) 1))

local notation "PositionPath" => C(ℝ≥0,Pair)
local notation "PositionTail" => C(PositiveTime,Pair)
local notation "Physical" => interlacingLiveSet {z : Pair | equalInterlaces z.1 z.2}
  (Icc l u) (Ico l u)
local notation "Xphysical" => interiorStrictChamber (Ioc l u) (n+2)
local notation "scalarP" => X.actualFiniteMixedDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "density" => X.finiteMixedConfluentScalarDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "ref" => interiorChamberReferenceMeasure (n := n+2) volume I

include F in
/-- The actual finite mixed coincident upper entrance extends continuously
to time zero in both rows. Its detached first lower point has the actual
Wronskian cut law and belongs to the open band almost surely. -/
theorem exists_actualFiniteMixedEqualDoob_continuous_joint_entrance
    {Cd : ℝ≥0} (hDual : LipschitzOnWith Cd (fun z => deriv a z-b z) I)
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ∞)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) (g : Fin (n+2) → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+2)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ I, ContDiffAt ℝ ((n+2)-1 : ℕ)
      (fun z' => scalarP t z' y) x₀)
    (hDet : ∀ x : Xi, ENNReal.ofReal (evaluationDeterminant g x.val) = H h x)
    (xRef : Xi) (zRef : Live) :
    let ν := confluentDoobDeterminantMeasure ref density g rate x₀
    (∀ t > 0, IsProbabilityMeasure (ν t)) ∧
    ∃ (κ : Kernel Xi PositionPath) (joint : Measure PositionTail)
      (Q : Measure PositionPath) (M : MarkovTransitionFamily Live) (q : ProbabilityMeasure ℝ),
      IsMarkovKernel κ ∧ IsProbabilityMeasure joint ∧ IsProbabilityMeasure Q ∧
      (∀ s t, M.kernel s t = J rate h (t-s)) ∧
      (∀ x, HasMarkovFiniteDimensionalLaws (κ x) (fun t p => observationIn zRef id (p t))
        (Λ h x) M) ∧
      (∀ x t, (fun p => (observationIn zRef id (p t)).val) =ᵐ[κ x] fun p => p t) ∧
      Q.map puncture = joint ∧
      (∀ t : PositiveTime, joint.map (PositiveTimePathLaw.restrict t) = κ ∘ₘ ν t.val) ∧
      (∀ t : PositiveTime, Q.map (shift t.val) = κ ∘ₘ ν t.val) ∧
      HasEntranceFiniteDimensionalLaws joint (observe (observationIn zRef id) zRef)
        (fun t => Λ h ∘ₘ ν t) M ∧
      (∀ t : PositiveTime, (fun p => (observationIn zRef id (p t)).val) =ᵐ[joint] fun p => p t) ∧
      (∀ᵐ p ∂Q, p 0 = ((fun _ => x₀),Fin.cases ((p 0).2 0) (fun _ => x₀))) ∧
      (∀ᵐ p ∂Q, (p 0).2 0 ∈ Ioo l x₀) ∧
      (∀ᵐ p ∂Q, ∀ t : PositiveTime, p t.val ∈ Physical ∧ (p t.val).1 ∈ Xphysical) ∧
      Q.map (fun p : PositionPath => (p 0).2 0) = (q : Measure ℝ) ∧
      (q : Measure ℝ) ≪ volume ∧
      (∀ z' ∈ Ioo l x₀, (q : Measure ℝ) (Iic z') =
        ENNReal.ofReal (firstLowerConfluentWronskianRatio g x₀ z')) := by
  intro ν
  obtain ⟨hν,κ,joint,U,M,hκ,hJoint,hU,hStart,hView,hM,hRows,hRest,hFDD,hReadRows,hRead⟩ :=
    F.exists_finiteMixedEqualDoob_continuousUpper_from_coincidence_with_readout
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ hDual
      rate h hh hPos hEigen hH hx₀ g hg hW hJet hDet xRef zRef
  let := hκ
  let := hJoint
  let c := (x₀+u)/2
  have hxc : x₀ ∈ Ioo l c := ⟨hx₀.1, by dsimp [c]; linarith [hx₀.2]⟩
  have hcu : c < u := by dsimp [c]; linarith [hx₀.2]
  have hg' : ∀ j, ContDiffAt ℝ (n+1 : ℕ) (g j) x₀ := by
    simpa only [show n+2-1 = n+1 by omega] using hg
  obtain ⟨w,hw,hwFin,δ,C,D,hδ,_hChart,hRaw⟩ :=
    Y.exists_actualFiniteMixedEqual_rawLowerWindow_h_bound Y₀ hlu hNull
      RY DY hb hbY hρ hNoise R hxc hcu h hh hPos hH g hDet hg'
  let r := x₀-δ
  let s := x₀+δ
  let B₀ := (C : ℝ≥0∞)*ENNReal.ofReal (Real.exp (D : ℝ))
  have hB₀ : B₀ < ∞ :=
    ENNReal.mul_lt_top ENNReal.coe_ne_top.lt_top ENNReal.ofReal_ne_top.lt_top
  obtain ⟨K,d,hK,hd,hWindow⟩ :=
    F.exists_finiteMixedEqual_windowEstimate_of_rawWeight X Y hlu Dₗ Dᵤ Y₀ hNull
      R RY DY L hb LY hbY hρ hNoise X₀ rate h hh hPos hEigen hH hx₀ g hDet hg hW
      xRef zRef κ M hM (fun x => (hRows x).2) hReadRows r s w hw hwFin B₀ hB₀ (by
        intro T hT hT₁ ε _hε y A _hA hSurv hReadA
        by_cases hy : Fin.tail y.val ∈ interiorStrictChamber (Ioo r s) (n+1)
        · obtain ⟨hWin,hBound⟩ := hRaw y hy T hT ε
          rw [lintegral_finiteMixedEqualLowerWindowExit_of_decoder Pdrv (raw y) (τ y)
            A r s ε T hSurv hWin hReadA]
          refine hBound.trans ?_
          have hExp : ENNReal.ofReal (Real.exp ((D : ℝ)*(T : ℝ))) ≤
              ENNReal.ofReal (Real.exp (D : ℝ)) := by
            gcongr
            exact mul_le_of_le_one_right D.coe_nonneg (by exact_mod_cast hT₁)
          let Ωexit := mixedRawFirstAnchoredExit (fun t ω => raw y t ω 0)
            (((V 0).actual (rawStart y 0)).lifetime) ε T
          let Iexit := ∫⁻ ω in Ωexit, w (raw y T ω 0) ∂Pdrv
          let Vtail := ENNReal.ofReal (vandermonde (Fin.tail y.val))
          change (C : ℝ≥0∞)*ENNReal.ofReal (Real.exp ((D : ℝ)*(T : ℝ)))*Vtail*Iexit ≤
            ((C : ℝ≥0∞)*ENNReal.ofReal (Real.exp (D : ℝ)))*(Iexit*Vtail)
          rw [mul_comm Iexit Vtail, mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp bot_le) bot_le
        · have hEmpty : mixedRawLowerWindow (raw y) (τ y) r s ε T = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro ω hω
            apply hy
            have h0 : raw y 0 ω = y.val := by
              funext i
              exact ((V i).actual (rawStart y i)).path_initial ω
            simpa only [h0] using hω.2.2 0 zero_le
          have hWin : NullMeasurableSet (mixedRawLowerWindow (raw y) (τ y) r s ε T) Pdrv := by
            rw [hEmpty]
            exact MeasurableSet.empty.nullMeasurableSet
          rw [lintegral_finiteMixedEqualLowerWindowExit_of_decoder Pdrv (raw y) (τ y)
            A r s ε T hSurv hWin hReadA,hEmpty]
          simp)
  have hGeom := ae_finiteMixedEqual_positiveTime_geometry κ ν joint (fun x => (hRows x).1) hRest
  have hUpper := ae_tendsto_equalUpper_at_coincidence_of_punctureLaw x₀ joint U hStart hView
  have hInitial := ae_finiteMixedEqual_restart_initial_upper R hlu h hh κ zRef M
    (fun x => (hRows x).2) (fun x => hReadRows x 0)
  have hxChart : x₀ ∈ Ioo r s := ⟨by dsimp [r]; linarith, by dsimp [s]; linarith⟩
  have hFirst := ae_finiteMixedEqual_firstLower_tendsto_of_windowEstimate hxChart hd
    κ ν hν joint hRest hInitial
    (hGeom.mono fun _ hp t => ⟨(hp t).1.1,(hp t).1.2.1⟩) hUpper K hK hWindow
  obtain ⟨hβ,q,hWeak,hSupp,hCut⟩ :=
    exists_actualFiniteMixedEqualFirstLowerEntranceMarginal_weakLimit R hx₀ h hh hH
      g hg hW hDet joint ν hν xRef zRef M hFDD hRead
      (hGeom.mono fun _ hp t => (hp t).2) hUpper
  obtain ⟨Z,Q,hQ,hZm,hZmem,hZ,hViewQ,hShape,hMem,hGeoQ,hShift,_hFDDQ,hMarg,hPosL,hWeakQ⟩ :=
    exists_finiteMixedEqualDoob_continuousJoint_of_firstLimit x₀ κ ν joint U hStart hView
      (fun x => (hRows x).1) hRest zRef (fun t => Λ h ∘ₘ ν t) hβ M hFDD hRead hFirst
  let := hQ
  let : NeBot zeroGerm := zeroGerm_neBot
  have hLaw : Q.map (fun p : PositionPath => (p 0).2 0) = (q : Measure ℝ) :=
    congrArg (fun m : ProbabilityMeasure ℝ => (m : Measure ℝ)) (tendsto_nhds_unique hWeakQ hWeak)
  have hQOpen : ∀ᵐ p ∂Q, (p 0).2 0 ∈ Ioo l x₀ := by
    have hq := actualFirstLowerWeakLimit_ae_mem_open R hx₀ h hh (fun y => (hPos y).1)
      hH g hg hW hDet q hCut hSupp
    rw [← hLaw] at hq
    exact ae_of_ae_map (((measurable_pi_apply 0).comp measurable_snd).comp
      (ContinuousMap.measurable_eval 0)).aemeasurable hq
  obtain ⟨hAC,hCDF⟩ := actualFirstLowerWeakLimit_absolutelyContinuous_and_cdf R hx₀ h hh
    (fun y => (hPos y).1) hH g hg hW hDet q hCut hSupp
  exact ⟨hν,κ,joint,Q,M,q,hκ,hJoint,hQ,hM,(fun x => (hRows x).2),hReadRows,hViewQ,hRest,
    hShift,hFDD,hRead,hShape,hQOpen,hGeoQ,hLaw,hAC,hCDF⟩

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
