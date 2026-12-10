module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageMarkovTransport
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageCanonicalReadout
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularLeftCanonicalReflection

/-! Spatial reflection of the actual canonical coupling law, including its
upper-history conditional lower posterior. The target link and kernels are
literal Borel conjugates, with no new SDE or posterior premise. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1400000

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic
open ScalarStartLaw ContinuousPathHorizon

variable {I : Set ℝ} {n : ℕ} (hI : IsOpen I)
local notation "IR" => ((fun r : ℝ => -r) ⁻¹' I)
local notation "LiveL" => interlacingLiveSet {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2} I I
local notation "LiveR" => interlacingLiveSet {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2} IR IR
local notation "XL" => interiorStrictChamber I n
local notation "XR" => interiorStrictChamber IR n
local notation "YL" => interiorStrictChamber I (n+1)
local notation "YR" => interiorStrictChamber IR (n+1)
local notation "V" => ReflectedPathValues (Fin n) (Fin (n+1))
local notation "Path" => C(ℝ≥0,V)
local notation "eP" => greaterYInteriorPairReflection I n
local notation "eX" => greaterYInteriorChamberReflection I n
local notation "eY" => greaterYInteriorChamberReflection I (n+1)
local notation "T" => greaterYReverseReflectedPath n

private theorem reflected_observation (z₀ : LiveR) (t : ℝ≥0) (f : Path) :
    observationIn ((eP).symm z₀) (fun z : V => z.1) (T f t) =
      (eP).symm (observationIn z₀ (fun z : V => z.1) (f t)) := by
  let e := (greaterYRowReflection n).prodCongr (greaterYRowReflection (n+1))
  exact observationIn_equiv e.symm (eP).symm (fun _ => rfl) z₀ (f t).1

private theorem reflected_upper_projection (x : XR) (z : LiveR) :
    physicalUpperProjection ((eX).symm x) ((eP).symm z) = (eX).symm (physicalUpperProjection x z) :=
  observationIn_equiv (greaterYRowReflection n).symm (eX).symm (fun _ => rfl) x z.val.1

include hI in
/-- The reflected path law has the complete canonical coupling and posterior
laws for the conjugated normalized link and three conjugated Doob kernels.
Only actual joint FDD, fixed-time physical readout and the original kernel
intertwining/projection identities are used. -/
theorem HasCanonicalGreaterYInteriorCouplingLaws.reflectSpace
    (ν : Measure Path) [IsProbabilityMeasure ν] (z₀ : LiveR) (x : XR)
    (Λ : Kernel XR LiveR) [IsMarkovKernel Λ]
    (joint : ℝ≥0 → Kernel LiveR LiveR) (upper : ℝ≥0 → Kernel XR XR)
    (lower : ℝ≥0 → Kernel YR YR)
    (hLaw : HasCanonicalGreaterYInteriorCouplingLaws ν z₀ x Λ joint upper lower)
    (hLive : ∀ t : ℝ≥0, ∀ᵐ f ∂ν, (f t).1 ∈ LiveR)
    (hSupport : ∀ a, ∀ᵐ z ∂Λ a, physicalUpperProjection x z = a)
    (hInter : ∀ d, Λ ∘ₖ upper d = joint d ∘ₖ Λ)
    (hProjection : ∀ d,
      liveYProjectionKernel {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2} IR IR ∘ₖ joint d =
        lower d ∘ₖ liveYProjectionKernel {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2} IR IR) :
    HasCanonicalGreaterYInteriorCouplingLaws (ν.map T) ((eP).symm z₀) ((eX).symm x)
      (transportKernelBetween eX eP Λ)
      (fun d => transportKernelBetween eP eP (joint d))
      (fun d => transportKernelBetween eX eX (upper d))
      (fun d => transportKernelBetween eY eY (lower d)) := by
  classical
  let ΛL := transportKernelBetween eX eP Λ
  let νL := ν.map T
  let zL := (eP).symm z₀
  let xL := (eX).symm x
  letI : IsProbabilityMeasure νL := (Measure.isProbabilityMeasure_map_iff (T).measurable.aemeasurable).2 inferInstance
  letI : IsMarkovKernel ΛL := transportKernelBetween_isMarkov eX eP Λ
  obtain ⟨M,hM,hFDD⟩ := hLaw.joint_markov
  obtain ⟨U,hUX,hU,hU0,hUMarkov,hULiteral⟩ := hLaw.upper_markov
  obtain ⟨L,hLY,hL,hLMarkov⟩ := hLaw.lower_markov
  let ML := M.transport eP
  let UL := U.transport eX
  let LL := L.transport eY
  let ZR (t : ℝ≥0) (f : Path) := observationIn z₀ (fun z : V => z.1) (f t)
  let ZL (t : ℝ≥0) (f : Path) := observationIn zL (fun z : V => z.1) (f t)
  have hLiveL : MeasurableSet (LiveL : Set ((Fin n → ℝ) × (Fin (n+1) → ℝ))) :=
    interlacingLiveSet_measurableSet (isClosed_greaterYInterlacing n) hI.isLocallyClosed hI.isLocallyClosed
  have hLiveR : MeasurableSet (LiveR : Set ((Fin n → ℝ) × (Fin (n+1) → ℝ))) :=
    interlacingLiveSet_measurableSet (isClosed_greaterYInterlacing n)
      (hI.preimage continuous_neg).isLocallyClosed (hI.preimage continuous_neg).isLocallyClosed
  have hZR (t : ℝ≥0) : StronglyMeasurable (ZR t) :=
    ((measurable_observationIn hLiveR z₀ measurable_fst).comp (ContinuousMap.measurable_eval t)).stronglyMeasurable
  have hZL (t : ℝ≥0) : StronglyMeasurable (ZL t) :=
    ((measurable_observationIn hLiveL zL measurable_fst).comp (ContinuousMap.measurable_eval t)).stronglyMeasurable
  have hInit : ΛL xL = (Λ x).map (eP).symm := by
    simp only [ΛL,xL,transportKernelBetween_apply,MeasurableEquiv.apply_symm_apply]
  have hTransport : HasMarkovFiniteDimensionalLaws ν (fun t f => (eP).symm (ZR t f)) (ΛL xL) ML := by
    rw [hInit]
    exact hFDD.transport hZR eP
  have hFDDL : HasMarkovFiniteDimensionalLaws νL ZL (ΛL xL) ML :=
    hTransport.map_base T (T).measurable
      (fun t => (eP).symm.measurable.comp (hZR t).measurable) (fun t => (hZL t).measurable)
      (fun t f => reflected_observation z₀ t f)
  have hProj : transportKernelBetween eP eY
      (liveYProjectionKernel {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2} IR IR) =
      liveYProjectionKernel {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2} I I :=
    transportKernelBetween_deterministic eP eY measurable_liveYProjection measurable_liveYProjection
      (fun z => greaterYInteriorPairReflection_lower I n z)
  have hSuppL (a : XL) : ∀ᵐ z ∂ΛL a, physicalUpperProjection xL z = a := by
    rw [show ΛL a = (Λ (eX a)).map (eP).symm from transportKernelBetween_apply _ _ _ _]
    apply (ae_map_iff (eP).symm.measurable.aemeasurable
      (measurableSet_eq_fun (measurable_physicalUpperProjection hI xL) measurable_const)).mpr
    filter_upwards [hSupport (eX a)] with z hz
    rw [reflected_upper_projection x z,hz,MeasurableEquiv.symm_apply_apply]
  have hInterL (s t : ℝ≥0) (_ : s ≤ t) : ΛL ∘ₖ UL.kernel s t = ML.kernel s t ∘ₖ ΛL := by
    have hr : Λ ∘ₖ U.kernel s t = M.kernel s t ∘ₖ Λ := by rw [hU,hM]; exact hInter (t-s)
    change transportKernelBetween eX eP Λ ∘ₖ transportKernelBetween eX eX (U.kernel s t) =
      transportKernelBetween eP eP (M.kernel s t) ∘ₖ transportKernelBetween eX eP Λ
    rw [← transportKernelBetween_comp,← transportKernelBetween_comp]
    exact congrArg (transportKernelBetween eX eP) hr
  have hProjectionL (s t : ℝ≥0) (_ : s ≤ t) :
      liveYProjectionKernel {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2} I I ∘ₖ ML.kernel s t =
        LL.kernel s t ∘ₖ liveYProjectionKernel {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2} I I := by
    have hr := hProjection (t-s)
    rw [← hM s t,← hL s t] at hr
    rw [← hProj]
    change transportKernelBetween eP eY
        (liveYProjectionKernel {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2} IR IR) ∘ₖ
        transportKernelBetween eP eP (M.kernel s t) =
      transportKernelBetween eY eY (L.kernel s t) ∘ₖ transportKernelBetween eP eY
        (liveYProjectionKernel {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2} IR IR)
    rw [← transportKernelBetween_comp,← transportKernelBetween_comp]
    exact congrArg (transportKernelBetween eP eY) hr
  have hPhysicalL (t : ℝ≥0) : ∀ᵐ f ∂νL, (f t).1.1 ∈ XL := by
    apply (ae_map_iff (T).measurable.aemeasurable
      (((measurable_fst.comp measurable_fst).comp (ContinuousMap.measurable_eval t))
        (isOpen_interiorStrictChamber hI n).measurableSet)).mpr
    filter_upwards [hLaw.upper_fixedTime t] with f hf
    exact ((eX).symm ⟨(f t).1.1,hf⟩).property
  have hPairL (t : ℝ≥0) : (fun f : Path => (ZL t f).val) =ᵐ[νL] fun f => (f t).1 := by
    have hm : MeasurableSet {f : Path | (ZL t f).val = (f t).1} :=
      measurableSet_eq_fun (measurable_subtype_coe.comp (hZL t).measurable)
        (measurable_fst.comp (ContinuousMap.measurable_eval t))
    apply (ae_map_iff (T).measurable.aemeasurable hm).mpr
    filter_upwards [hLive t] with f hf
    have hPhys : (T f t).1 ∈ LiveL := ((eP).symm ⟨(f t).1,hf⟩).property
    exact observationIn_coe_of_mem zL (fun z : V => z.1) (T f t) hPhys
  exact hasCanonicalGreaterYInteriorCouplingLaws_of_jointFDD hI νL zL xL ΛL ML UL LL
    _ _ _ (fun s t => by dsimp only [ML,MarkovTransitionFamily.transport]; rw [hM])
    (fun s t => by dsimp only [UL,MarkovTransitionFamily.transport]; rw [hU])
    (fun s t => by dsimp only [LL,MarkovTransitionFamily.transport]; rw [hL])
    hSuppL hInterL hProjectionL hFDDL hPairL hPhysicalL

end InterlacingDiffusions.Stochastic
