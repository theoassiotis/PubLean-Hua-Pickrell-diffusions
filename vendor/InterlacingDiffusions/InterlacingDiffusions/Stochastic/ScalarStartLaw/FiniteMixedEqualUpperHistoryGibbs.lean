module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualConfluentPositionRestarts
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualHistoryIntegral
public import InterlacingDiffusions.Kernel.WeightedFibreUpperSupport
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallDoobPuncturedChartUpper
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.PuncturedEntranceInverseGap
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ReflectedOneWallConfluentPrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallDoobRestartLocalization
public import InterlacingDiffusions.Stochastic.PositiveTimePositionRestartsRaw
public import InterlacingDiffusions.Stochastic.PositiveTimeRestartExit
public import InterlacingDiffusions.Stochastic.PositiveTimeAttachZero
public import InterlacingDiffusions.Reflection.InitialContactRegulatorsLimit

/-! Actual finite mixed Gibbs conditioning in the entire physical upper
positive history, including nonnegative terminal tests. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw OneWallLifetimeKernelFamily ContinuousPathHorizon PositiveTimePathLaw
attribute [local instance] constructedBrownianDriverMeasure_probability

open Reflection (initialContactTime initialContactTime_pos initialContactTime_antitone initialContactTime_tendsto)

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
local notation "Xphysical" => interiorStrictChamber (Ioc l u) (n+1)
local notation "Kdual" => actualFiniteMixedUpperInteriorKernel (m := n+1) Y Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "H" => actualFiniteMixedEqualNormalizer (n := n) R
local notation "Λ" => actualFiniteMixedEqualNormalizedLink (n := n) R
local notation "J" => actualFiniteMixedEqualJointDoobKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "U" => actualFiniteMixedEqualUpperDoobKernel (n := n) X hlu Dᵤ hNull R L hb hρ hNoise X₀
local notation "Interior" => Ioo l u
local notation "Ki" => X.actualFiniteMixedUpperInteriorKernel (m := n+1) X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "scalarP" => X.actualFiniteMixedDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "density" => X.finiteMixedConfluentScalarDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "ref" => interiorChamberReferenceMeasure (n := n+1) volume Interior
local notation "η" => fellerDoobEigenvalue


include F in
/-- The literal normalized Gibbs link is the conditional full-state law
given the complete actual positive upper position history. -/
theorem finiteMixedEqual_supplied_upper_history_hasCondDistrib
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ∞)
    (ν : ℝ≥0 → Measure Xi) (hν : ∀ t > 0, IsProbabilityMeasure (ν t))
    (xRef : Xi) (zRef : Live)
    (joint : Measure C(PositiveTime,Pair)) [IsProbabilityMeasure joint]
    (M : MarkovTransitionFamily Live) (hM : ∀ s t, M.kernel s t = J rate h (t-s))
    (hFDD : HasEntranceFiniteDimensionalLaws joint (observe (observationIn zRef id) zRef)
      (fun t => Λ h ∘ₘ ν t) M)
    (hRead : ∀ t : PositiveTime,
      (fun p => (observationIn zRef id (p t)).val) =ᵐ[joint] fun p => p t)
    (t : PositiveTime) :
    let r := observationIn xRef (id : Row → Row)
    let hr : Measurable r := measurable_observationIn
      (isOpen_interiorStrictChamber isOpen_Ioo (n+1)).measurableSet xRef measurable_id
    let : IsMarkovKernel (Λ h) :=
      (actualFiniteMixedEqualNormalizedIntertwining F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY
        L hb LY hbY hρ hNoise X₀ rate h hh hPos hEigen hH 0).1
    HasCondDistrib (fun p => observationIn zRef id (p t))
      (fun p (s : Ioc (0 : ℝ≥0) t.val) => (p ⟨s.val,s.property.1⟩).1)
      ((Λ h).comap r hr |>.comap
        (fun p : Ioc (0 : ℝ≥0) t.val → Row => p ⟨t.val,t.property,le_rfl⟩)
        (measurable_pi_apply _)) joint := by
  intro r hr
  let : IsMarkovKernel (Λ h) :=
    (actualFiniteMixedEqualNormalizedIntertwining F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY
      L hb LY hbY hρ hNoise X₀ rate h hh hPos hEigen hH 0).1
  let Z := observe (observationIn zRef id) zRef
  let raw := observe (Prod.fst : Pair → Row) xRef.val
  let φ : Live → Xi := physicalUpperProjection xRef
  have hφ : Measurable φ := measurable_physicalUpperProjection isOpen_Ioo xRef
  have hLive : MeasurableSet (Live : Set Pair) := interlacingLiveSet_measurableSet
    (isClosed_equalInterlacing (n+1)) isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed
  have hObs : Measurable (observationIn zRef (id : Pair → Pair)) :=
    measurable_observationIn hLive zRef measurable_id
  have hZ (s : ℝ≥0) : Measurable (Z s) := measurable_observe _ hObs zRef s
  have hRaw (s : ℝ≥0) : StronglyMeasurable (raw s) :=
    (measurable_observe _ measurable_fst xRef.val s).stronglyMeasurable
  have hUpper (x : Xi) : ∀ᵐ z ∂Λ h x, z.val.1 = x.val := by
    let speed := actualPhysicalDualSpeed Interior a b ((l+u)/2) 1
    have hmid : (l+u)/2 ∈ Interior := ⟨by linarith,by linarith⟩
    have hs := ae_normalizedPhysicalWeightedFibreKernel_upper isOpen_Ioo
      (isClosed_equalInterlacing (n+1)) (measurable_actualPhysicalDualSpeed R hmid 1)
      (fun z => actualPhysicalDualSpeed_ne_top z) (hh.comp measurable_liveYProjection) x
    exact hs
  have hSupport (x : Xi) : ∀ᵐ z ∂Λ h x, φ z = x := by
    filter_upwards [hUpper x] with z hz
    apply Subtype.ext
    exact (physicalUpperProjection_eq_of_mem xRef z (hz ▸ x.property)).trans hz
  obtain ⟨κ,M',N,hκ,hM',hN,hRows⟩ := F.exists_actualFiniteMixedEqualDoobPositionRestartKernel
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
    rate h hh hPos hEigen hH xRef zRef
  have hInter (s v : ℝ≥0) (_hs : 0 < s) (_hsv : s ≤ v) :
      Λ h ∘ₖ N.kernel s v = M.kernel s v ∘ₖ Λ h := by
    rw [hN,hM]
    exact (actualFiniteMixedEqualNormalizedIntertwining F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY
      L hb LY hbY hρ hNoise X₀ rate h hh hPos hEigen hH (v-s)).2.2.2
  have hEq (s : ℝ≥0) (hs : 0 < s) :
      (Subtype.val ∘ φ ∘ Z s) =ᵐ[joint] raw s := by
    let ss : PositiveTime := ⟨s,hs⟩
    have hMarg : joint.map (Z s) = Λ h ∘ₘ ν s := by
      simpa only [add_zero] using (hFDD s hs).initial
    have hMem (x : Xi) : ∀ᵐ z ∂Λ h x, z.val.1 ∈ Xi :=
      (hUpper x).mono fun z hz => hz ▸ x.property
    have hSet : MeasurableSet {z : Live | z.val.1 ∈ Xi} :=
      ((isOpen_interiorStrictChamber isOpen_Ioo (n+1)).measurableSet).preimage
        (measurable_fst.comp measurable_subtype_coe)
    have hAt : ∀ᵐ z ∂Λ h ∘ₘ ν s, z.val.1 ∈ Xi :=
      Measure.ae_comp_of_ae_ae hSet (ae_of_all _ hMem)
    rw [← hMarg] at hAt
    filter_upwards [ae_of_ae_map (hZ s).aemeasurable hAt,hRead ss] with p hp hReadP
    change (φ (Z s p)).val = raw s p
    rw [physicalUpperProjection_eq_of_mem xRef (Z s p) hp]
    simpa only [Z,raw,observe,ss,dite_eq_left hs] using congrArg Prod.fst hReadP
  have hLeft : Function.LeftInverse r (Subtype.val : Xi → Row) := fun x =>
    Subtype.ext (observationIn_coe_of_mem xRef id x.val x.property)
  have hh := entranceHistory_ambient_hasCondDistrib joint ν hν N M (Λ h) φ hφ hSupport hInter
    Z hZ hFDD raw hRaw Subtype.val measurable_subtype_coe r hr hLeft hEq t.val t.property
  convert hh using 1
  · funext p
    exact (observe_pos (observationIn zRef id) zRef t p).symm
  · funext p s
    exact (observe_pos Prod.fst xRef.val ⟨s.val,s.property.1⟩ p).symm


include F in
/-- Gibbs integration over every event in the actual upper positive past,
for arbitrary measurable nonnegative terminal tests. -/
theorem finiteMixedEqual_supplied_upper_history_setLIntegral
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ∞)
    (ν : ℝ≥0 → Measure Xi) (hν : ∀ t > 0, IsProbabilityMeasure (ν t))
    (xRef : Xi) (zRef : Live)
    (joint : Measure C(PositiveTime,Pair)) [IsProbabilityMeasure joint]
    (M : MarkovTransitionFamily Live) (hM : ∀ s t, M.kernel s t = J rate h (t-s))
    (hFDD : HasEntranceFiniteDimensionalLaws joint (observe (observationIn zRef id) zRef)
      (fun t => Λ h ∘ₘ ν t) M)
    (hRead : ∀ t : PositiveTime,
      (fun p => (observationIn zRef id (p t)).val) =ᵐ[joint] fun p => p t)
    (t : PositiveTime) (D : Set C(PositiveTime,Pair))
    (hD : MeasurableSet[entranceHistorySpace (observe (Prod.fst : Pair → Row) xRef.val) t.val] D)
    (f : Live → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p in D, f (observationIn zRef id (p t)) ∂joint) =
      ∫⁻ p in D, (∫⁻ z, f z ∂Λ h (observationIn xRef id (p t).1)) ∂joint := by
  let : IsMarkovKernel (Λ h) :=
    (actualFiniteMixedEqualNormalizedIntertwining F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY
      L hb LY hbY hρ hNoise X₀ rate h hh hPos hEigen hH 0).1
  let Hpast (p : C(PositiveTime,Pair)) (s : Ioc (0 : ℝ≥0) t.val) :=
    (p ⟨s.val,s.property.1⟩).1
  have hPast : Measurable Hpast := Measurable.of_eval fun s =>
    measurable_fst.comp (ContinuousMap.measurable_eval _)
  have hSpace : entranceHistorySpace (observe (Prod.fst : Pair → Row) xRef.val) t.val =
      MeasurableSpace.comap Hpast inferInstance := by
    rw [entranceHistorySpace_eq_comap]
    congr 1
    funext p s
    exact observe_pos Prod.fst xRef.val ⟨s.val,s.property.1⟩ p
  have hD' : MeasurableSet[MeasurableSpace.comap Hpast inferInstance] D := hSpace ▸ hD
  have hCond := F.finiteMixedEqual_supplied_upper_history_hasCondDistrib
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
    rate h hh hPos hEigen hH ν hν xRef zRef joint M hM hFDD hRead t
  have he := hasCondDistrib_setLIntegral_eq joint Hpast hPast _ _ hCond D hD' f hf
  exact he


include F in
/-- The Gibbs identity on the actual punctured upper chart-survival event. -/
theorem finiteMixedEqual_supplied_upper_chart_setLIntegral
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ∞)
    (ν : ℝ≥0 → Measure Xi) (hν : ∀ t > 0, IsProbabilityMeasure (ν t))
    (xRef : Xi) (zRef : Live)
    (joint : Measure C(PositiveTime,Pair)) [IsProbabilityMeasure joint]
    (M : MarkovTransitionFamily Live) (hM : ∀ s t, M.kernel s t = J rate h (t-s))
    (hFDD : HasEntranceFiniteDimensionalLaws joint (observe (observationIn zRef id) zRef)
      (fun t => Λ h ∘ₘ ν t) M)
    (hRead : ∀ t : PositiveTime,
      (fun p => (observationIn zRef id (p t)).val) =ᵐ[joint] fun p => p t)
    (t : PositiveTime) (V : Set Row) (hV : IsOpen V)
    (f : Live → ℝ≥0∞) (hf : Measurable f) :
    let read : C(Pair,Row) := ⟨Prod.fst,continuous_fst⟩
    (∫⁻ p in puncturedChartSurvival read V t, f (observationIn zRef id (p t)) ∂joint) =
      ∫⁻ p in puncturedChartSurvival read V t,
        (∫⁻ z, f z ∂Λ h (observationIn xRef id (p t).1)) ∂joint := by
  intro read
  exact F.finiteMixedEqual_supplied_upper_history_setLIntegral
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
    rate h hh hPos hEigen hH ν hν xRef zRef joint M hM hFDD hRead t
    (puncturedChartSurvival read V t)
    (measurableSet_puncturedChartSurvival_entranceHistory read xRef.val hV t) f hf

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
