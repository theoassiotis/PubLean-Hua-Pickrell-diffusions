module

public import InterlacingDiffusions.Stochastic.GreaterYDoobContinuousCoupling
public import InterlacingDiffusions.Stochastic.ConstructedBrownianDrivers
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYInitialFibreProduct
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedTransformedSystem

/-! The supplied opposite unequal reflected path agrees in law with a
canonical transformed path with the prescribed lower law. -/

@[expose] public section
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2800000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
  {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P)
  {ℱ : Filtration ℝ≥0 mΩ} (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} (E : ScalarInteriorExhaustion I c)
  (R : ScalarDiffusionRegularOn a b I)

local notation "Upper" => interiorStrictChamber I (n+1)
local notation "Lower" => interiorStrictChamber I (n+2)
local notation "Pair" => (Fin (n+1) → ℝ) × (Fin (n+2) → ℝ)
local notation "weak" => {z : Pair | greaterYInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak I I
local notation "w" => InterlacingWallIndices.greaterY (n+1)
local notation "V" => ReflectedPathValues (Fin (n+1)) (Fin (n+2))
local notation "Path" => C(ℝ≥0,V)

include E R in
/-- The whole supplied pair path law, and the upper and joint natural
Markov laws, follow from the lower Markov law and the original reflected
equations with independent drivers. -/
theorem suppliedGreaterY_pair_identDistrib_and_markov
    (L K : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (x : Upper) (fallback : StrictGreaterYInitialFibre x) (z₀ : Live)
    (Λ : Kernel Upper Live) (KJ : ℝ≥0 → Kernel Live Live)
    (KX : ℝ≥0 → Kernel Upper Upper) (KY : ℝ≥0 → Kernel Lower Lower)
    (U : SuppliedTransformedSystem P B hB ℱ hBa hind a b I w x.val)
    (M : MarkovTransitionFamily Lower) (hYm : ∀ t, StronglyMeasurable (U.lower t))
    (hLowerMarkov : HasNaturalMarkovProperty P U.lower hYm M)
    (hLowerK : ∀ s t, s ≤ t → M.kernel s t = KY (t-s))
    (hLowerInit : P.map (U.lower 0) = (Λ x).map liveYProjection)
    (ν : Measure Path) [IsProbabilityMeasure ν]
    (hSDER : HasCanonicalReflectedSDER ν a b I w)
    (hDrivers : iIndepFun (fun (i : Fin (n+1)) (f : Path) =>
      (canonicalReflectedDriver i).comp f) ν)
    (hInd : IndepFun (fun (f : Path) => canonicalReflectedDriverVector.comp f)
      (fun f => canonicalReflectedLowerRow.comp f) ν)
    (hPhysical : ∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ Live ∧ (f t).1.1 ∈ Upper)
    (hLaws : HasCanonicalGreaterYInteriorCouplingLaws ν z₀ x Λ KJ KX KY) :
    let J (t : ℝ≥0) (ω : Ω) := observationIn z₀ id (U.observation t ω)
    let X (t : ℝ≥0) (ω : Ω) := physicalUpperProjection x (J t ω)
    IdentDistrib (fun ω t => U.observation t ω) (fun (f : Path) t => (f t).1) P ν ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (J t ω).val = U.observation t ω ∧
      U.upper t ω ∈ Upper ∧ (X t ω).val = U.upper t ω) ∧
    P.map (J 0) = Λ x ∧ P.map (X 0) = Measure.dirac x ∧
    (∃ (MJ : MarkovTransitionFamily Live) (hJ : ∀ t, StronglyMeasurable (J t)),
      (∀ s t, MJ.kernel s t = KJ (t-s)) ∧ HasNaturalMarkovProperty P J hJ MJ) ∧
    (∃ (MX : MarkovTransitionFamily Upper) (hX : ∀ t, StronglyMeasurable (X t)),
      (∀ s t, MX.kernel s t = KX (t-s)) ∧ HasNaturalMarkovProperty P X hX MX) := by
  intro J X
  obtain ⟨MY,hYν,hKY,hMarkovY⟩ := hLaws.lower_markov
  let Vraw (t : ℝ≥0) (f : Path) := (f t).1
  let Yν (t : ℝ≥0) (f : Path) := liveYProjection (observationIn z₀ id (Vraw t f))
  have hVraw (t : ℝ≥0) : Measurable (Vraw t) :=
    measurable_fst.comp (ContinuousMap.measurable_eval t)
  have hXAtZero : ∀ᵐ f ∂ν, (f 0).1.1 = x.val := by
    apply ae_of_ae_map (f := fun f : Path => (f 0).1.1) (p := fun q => q = x.val)
      ((measurable_fst.comp (hVraw 0)).aemeasurable)
    rw [hLaws.upper_initial]
    exact ae_eq_dirac (fun q : Fin (n+1) → ℝ => q)
  have hXν₀ : ∀ᵐ f ∂ν, ∀ i, (f 0).1.1 i = x.val i :=
    hXAtZero.mono fun _ he i => congrFun he i
  have hGeoν : ∀ᵐ f ∂ν, ∀ t : ℝ≥0, StrictMono (f t).1.2 ∧
      (∀ k, (f t).1.2 k ∈ I) ∧ (∀ i, (f t).1.1 i ∈ I) ∧
      (∀ i k, (w).lower i = some k → (f t).1.2 k ≤ (f t).1.1 i) ∧
      (∀ i k, (w).upper i = some k → (f t).1.1 i ≤ (f t).1.2 k) := by
    filter_upwards [hPhysical] with f h t
    have hz := (h t).1
    exact ⟨hz.2.1,hz.2.2.2,hz.2.2.1,InterlacingWallIndices.greaterY_weak_incidence_iff.mp hz.1⟩
  obtain ⟨charts⟩ := SuppliedLiveLowerCharts.exists_charts E x.property.2 fallback.lower_mem_interval
    fallback.strictMono (InterlacingWallIndices.greaterY_weak_incidence_iff.mp fallback.interlaces).1
    (InterlacingWallIndices.greaterY_weak_incidence_iff.mp fallback.interlaces).2
  let Uaug := U.nullAugmented
  have hPair : IdentDistrib (fun ω t => U.observation t ω) (fun (f : Path) t => (f t).1) P ν :=
    suppliedDoobPair_identDistrib_canonical hB
      (fun i => stronglyAdapted_nullAugmentedFiltration ℱ P (B i) (hBa i))
      (fun i _ _ hst => nullAugmented_increment_indep (hindD := hind) i hst)
      (fun N _ => nullAugmentedFiltration_null_initial ℱ P N) R charts L K hb hρ hNoise
      hSDER hXν₀ hGeoν hDrivers hInd U.upper (fun t ω => (U.lower t ω).val)
      Uaug.upper_adapted Uaug.lower_real_adapted U.upper_continuous U.lower_continuous U.upper_initial
      U.actual_geometry Uaug.upper_prefix U.drivers_independent U.lower_independent_of_drivers
      (Z := U.lower) (Z' := Yν) (hZ := hYm) (hZ' := hYν)
      Subtype.val measurable_subtype_coe (.of_forall fun _ _ => rfl)
      hLaws.lower_observation (hLowerInit.trans hLaws.lower_initial.symm)
      (fun s t hst => (hKY s t).trans (hLowerK s t hst).symm) hLowerMarkov hMarkovY
  have hS := interlacingLiveSet_measurableSet (isClosed_greaterYInterlacing (n+1))
    R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  let r : Pair → Live := observationIn z₀ id
  have hr : Measurable r := measurable_observationIn hS z₀ measurable_id
  have hProj : Measurable (physicalUpperProjection x : Live → Upper) :=
    measurable_physicalUpperProjection R.isOpen x
  obtain ⟨MJ,hKJ,hFDD⟩ := hLaws.joint_markov
  have hJν (t : ℝ≥0) : StronglyMeasurable (r ∘ Vraw t) := (hr.comp (hVraw t)).stronglyMeasurable
  let _ : IsProbabilityMeasure (Λ x) := by
    rw [← hFDD.initial]
    exact (Measure.isProbabilityMeasure_map_iff (hJν 0).aemeasurable).2 inferInstance
  have hMarkovJ := hasNaturalMarkovProperty_of_markovFDD ν (Λ x) MJ _ hJν hFDD
  obtain ⟨MX,hXν,hKX,hXInit,hMarkovX,_⟩ := hLaws.upper_markov
  have hMJ := suppliedPhysicalObservation_markov_and_initial_of_identDistrib
    hPair r hr U.observation_measurable hVraw hMarkovJ (Λ x) hFDD.initial
  have hMX := suppliedPhysicalObservation_markov_and_initial_of_identDistrib
    hPair (physicalUpperProjection x ∘ r) (hProj.comp hr) U.observation_measurable hVraw
    hMarkovX (Measure.dirac x) hXInit
  have hStrict := ae_forall_mem_open_of_identDistrib
    (fun t => measurable_fst.comp (U.observation_measurable t))
    (fun t => measurable_fst.comp (hVraw t)) U.upper_continuous
    (.of_forall fun f => (continuous_fst.comp continuous_fst).comp f.continuous)
    (hPair.comp (u := fun q : ℝ≥0 → Pair => fun t => (q t).1)
      (Measurable.of_eval fun t => measurable_fst.comp (measurable_pi_apply t)))
    (isOpen_interiorStrictChamber R.isOpen (n+1)) (hPhysical.mono fun _ hf t => (hf t).2)
  refine ⟨hPair,?_,hMJ.2,hMX.2,⟨MJ,_,hKJ,hMJ.1⟩,⟨MX,_,hKX,hMX.1⟩⟩
  filter_upwards [hStrict,U.actual_geometry] with ω hs hg t
  obtain ⟨hy,hyi,hl,hu⟩ := hg t
  have hLive : U.observation t ω ∈ Live :=
    ⟨InterlacingWallIndices.greaterY_weak_incidence_iff.mpr ⟨hl,hu⟩,hy,(hs t).2,hyi⟩
  have hJ : (J t ω).val = U.observation t ω := observationIn_coe_of_mem z₀ id _ hLive
  exact ⟨hJ,hs t,(physicalUpperProjection_eq_of_mem x _ ((congrArg Prod.fst hJ).symm ▸ hs t)).trans
    (congrArg Prod.fst hJ)⟩

variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun r => deriv a r-b r) E hB₀ ℱ₀ hBa₀ hind₀)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "kd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "Ky" => actualFellerKMKernel (n := n+2) G₀ R.dual hNull hc kd
local notation "H" => actualGreaterYNormalizer (n := n) (c := c) (k := k) R
local notation "Λh" => actualGreaterYNormalizedLink (n := n) (c := c) (k := k) R
local notation "Qh" => actualGreaterYJointDoobKernel (n := n) F₀ G₀ R hNull hc hk
local notation "KXh" => fun rate h t =>
  actualFellerKMDoobKernel F₀ R hNull hc hk t (fellerDoobEigenvalue rate t) (H h)
local notation "KYh" => fun rate h t =>
  actualFellerKMDoobKernel G₀ R.dual hNull hc kd t (fellerDoobEigenvalue rate t) h

/-- The transformed opposite unequal system on any supplied complete
basis has the actual canonical physical pair law and both original
joint and upper transition laws, and the lower conditional law given
the whole supplied upper history. -/
theorem suppliedGreaterYDoob_markov_of_both_primalN
    {v : ℝ} (hv : v ∈ I)
    (hL : scalarFellerLowerN a b I c k v = ⊤)
    (hU : scalarFellerUpperN a b I c k v = ⊤)
    (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (x : Upper) (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x' : Upper, 0 < H h x' ∧ H h x' < ∞)
    (U : SuppliedTransformedSystem P B hB ℱ hBa hind a b I w x.val)
    (M : MarkovTransitionFamily Lower) (hYm : ∀ t, StronglyMeasurable (U.lower t))
    (hLowerMarkov : HasNaturalMarkovProperty P U.lower hYm M)
    (hLowerK : ∀ s t, s ≤ t → M.kernel s t = KYh rate h (t-s))
    (hLowerInit : P.map (U.lower 0) = (Λh h x).map liveYProjection) :
    ∃ (ν : Measure Path) (hν : IsProbabilityMeasure ν) (z₀ : Live),
      letI := hν
      let J (t : ℝ≥0) (ω : Ω) := observationIn z₀ id (U.observation t ω)
      let X (t : ℝ≥0) (ω : Ω) := physicalUpperProjection x (J t ω)
      HasCanonicalReflectedSDER ν a b I w ∧
      HasCanonicalGreaterYInteriorCouplingLaws ν z₀ x (Λh h) (Qh rate h) (KXh rate h) (KYh rate h) ∧
      IdentDistrib (fun ω t => U.observation t ω) (fun (f : Path) t => (f t).1) P ν ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (J t ω).val = U.observation t ω ∧
        U.upper t ω ∈ Upper ∧ (X t ω).val = U.upper t ω) ∧
      P.map (J 0) = Λh h x ∧ P.map (X 0) = Measure.dirac x ∧
      (∃ (MJ : MarkovTransitionFamily Live) (hJ : ∀ t, StronglyMeasurable (J t)),
        (∀ s t, MJ.kernel s t = Qh rate h (t-s)) ∧ HasNaturalMarkovProperty P J hJ MJ) ∧
      (∃ (MX : MarkovTransitionFamily Upper) (hX : ∀ t, StronglyMeasurable (X t)),
        (∀ s t, MX.kernel s t = KXh rate h (t-s)) ∧ HasNaturalMarkovProperty P X hX MX) ∧
      (let hXraw (t : ℝ≥0) : StronglyMeasurable (U.upper t) :=
        (U.upper_adapted t).mono (ℱ.le t)
       ∀ t, ∀ f : Lower → ℝ, Measurable f → ∀ c : ℝ≥0, (∀ y, ‖f y‖ ≤ (c : ℝ)) →
        P[(fun ω => f (U.lower t ω)) | Filtration.natural U.upper hXraw t] =ᵐ[P]
          fun ω => ∫ y, f y ∂(Λh h (observationIn x id (U.upper t ω))).map liveYProjection) := by
  let ι := Fin (n+1) ⊕ Fin (n+2)
  let P' := constructedBrownianDriverMeasure ι
  let D := constructedBrownianDriver ι
  let _ : IsProbabilityMeasure P' := constructedBrownianDriverMeasure_probability ι
  have hD := (constructedBrownianDrivers_contract ι).1
  have hDm (i : ι) (t : ℝ≥0) : Measurable (D i t) :=
    (((constructedBrownianDrivers_contract ι).2.1 i t).mono
      ((constructedBrownianDriverFiltration ι).le t)).measurable
  have hDi := constructedBrownianDrivers_iIndepFun_paths ι
  obtain ⟨ν,hν,z₀,hSDER,_,hDrivers,hInd,hPhysical,hLaws⟩ :=
    actualGreaterYContinuousCoupling_of_both_primalN F₀ G₀ R hNull hc hk P' D hD hDm hDi
      hv hL hU Lb Ly K hb hyb hρ hNoise x rate h hh hPosFin hEigen hH
  let _ : IsProbabilityMeasure ν := hν
  let speed := actualPhysicalDualSpeed I a b c k
  have hSpeedFin (r : ℝ) : speed r ≠ ∞ := actualPhysicalDualSpeed_ne_top r
  let μ := StrictGreaterYInitialFibre.measure (x := x) R.isOpen hSpeedFin (h ∘ liveYProjection)
  let _ : IsProbabilityMeasure μ := (greaterYStrictFibre_product_start P' R hc h hh x (hH x)).1
  let fallback : StrictGreaterYInitialFibre x := Classical.choice (MeasureTheory.nonempty_of_isProbabilityMeasure μ)
  obtain ⟨hPair,hGeom,hInitJ,hInitX,hJoint,hUpper⟩ :=
    suppliedGreaterY_pair_identDistrib_and_markov hB hBa hind E R Lb K hb
      hρ hNoise x fallback z₀ (Λh h) (Qh rate h) (KXh rate h) (KYh rate h) U M hYm
      hLowerMarkov hLowerK hLowerInit ν hSDER hDrivers hInd hPhysical hLaws
  refine ⟨ν,hν,z₀,hSDER,hLaws,hPair,hGeom,hInitJ,hInitX,hJoint,hUpper,?_⟩
  let J (t : ℝ≥0) (ω : Ω) := observationIn z₀ id (U.observation t ω)
  obtain ⟨MJ,hJ,hKJ,hMarkovJ⟩ := hJoint
  obtain ⟨MX,_,hKX,_⟩ := hUpper
  have hFDD : HasMarkovFiniteDimensionalLaws P J (Λh h x) MJ := by
    have hF := markovFDD_of_natural_markov P J hJ MJ hMarkovJ
    rwa [hInitJ] at hF
  have hInter (d : ℝ≥0) := actualGreaterYNormalizedIntertwining
    F₀ G₀ R hNull hc hk hv hL hU rate h hh hPosFin hEigen hH d
  let _ : IsMarkovKernel (Λh h) := (hInter 0).1
  have hSupp (x' : Upper) : ∀ᵐ z ∂Λh h x', physicalUpperProjection x z = x' :=
    ae_normalizedPhysicalWeightedFibreKernel_projection R.isOpen (isClosed_greaterYInterlacing (n+1))
      (measurable_actualPhysicalDualSpeed R hc k) hSpeedFin
      (hh.comp measurable_liveYProjection) x x'
  have hInter' (s t : ℝ≥0) (_ : s ≤ t) :
      Λh h ∘ₖ MX.kernel s t = MJ.kernel s t ∘ₖ Λh h := by
    rw [hKX,hKJ]
    exact (hInter (t-s)).2.2.2
  have hProj (s t : ℝ≥0) (hst : s ≤ t) :
      liveYProjectionKernel weak I I ∘ₖ MJ.kernel s t =
        M.kernel s t ∘ₖ liveYProjectionKernel weak I I := by
    rw [hKJ,hLowerK s t hst]
    exact (actualGreaterYLowerDoob_projection F₀ G₀ R hNull hc hk hv hL hU rate h hh
      hPosFin hEigen (t-s)).2.2
  obtain ⟨_,_,_,_,_,_,hPosterior⟩ := greaterYInteriorCoupling_readout P R.isOpen x (Λh h)
    hSupp MJ MX M hInter' hProj U.observation U.observation_measurable J hJ hFDD
    (fun t => hGeom.mono fun _ hω => (hω t).1)
    (fun t => hGeom.mono fun _ hω => (congrArg Prod.fst (hω t).1).symm ▸ (hω t).2.1)
  intro hXraw t f hf c hBound
  have hTest : (fun ω => f (U.lower t ω)) =ᵐ[P]
      fun ω => f (liveYProjection (J t ω)) := by
    filter_upwards [hGeom] with ω hω
    exact congrArg f (Subtype.ext (congrArg Prod.snd ((hω t).1).symm))
  exact (condExp_congr_ae hTest).trans (hPosterior t f hf c hBound)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
