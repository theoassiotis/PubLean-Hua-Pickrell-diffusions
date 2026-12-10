module

public import InterlacingDiffusions.Stochastic.RandomInitialFixedTimeDoobHorizons
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularLeftCanonicalCouplingLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightSourcePairLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightSourceReadout
public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalCouplingLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobSourceReference
public import InterlacingDiffusions.Stochastic.ReflectedCouplingFixedTimeJointLaw
public import InterlacingDiffusions.Stochastic.RandomInitialUpperStrictHorizons
public import InterlacingDiffusions.Kernel.RandomKilledDoobMarkovFunctions

/-! The canonical continuous one-right-wall coupling from a normalized
random-fibre reference basis. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon OneWallRegularTwoLevelStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (Dpr : ScalarRegularEndpointLimits a b I wall) (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val) (hEnd : scalarFellerLowerN a b I c k q₀.val = ⊤)

variable {n : ℕ}
local notation "Upper" => interiorStrictChamber I (n+1)
local notation "Lower" => interiorStrictChamber I (n+2)
local notation "Pair" => GreaterYInitialLive I (n+1)
local notation "weak" => {z : (Fin (n+1) → ℝ) × (Fin (n+2) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "hw" => isClosed_greaterYInterlacing (n+1)
local notation "Γ" => physicalWeightedFibreKernel R.isOpen hw (actualPhysicalDualSpeed I a b c k)
local notation "Π" => liveYProjectionKernel weak I I
local notation "H" => actualGreaterYNormalizer (n := n) (c := c) (k := k) R
local notation "Λh" => actualGreaterYNormalizedLink (n := n) (c := c) (k := k) R
local notation "Qi" => actualGreaterYOneRegularRightInteriorPairKernel (n := n+1)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "Qc" => actualGreaterYOneRegularRightPairKernel (n := n+1)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "KY" => actualGreaterYOneRegularRightInteriorLowerKernel (n := n+1)
  Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "KX" => actualFellerKMKernel (n := n+1) X R hNull hc hk
local notation "η" => fellerDoobEigenvalue

local notation "Qh" => actualGreaterYOneRegularRightInteriorJointDoob (n := n)
  X Y G R R' Dpr D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd
local notation "KYh" => actualGreaterYOneRegularRightInteriorLowerDoob (n := n)
  Y G R R' D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd
local notation "KXh" => fun rate h t => actualFellerKMDoobKernel X R hNull hc hk t (η rate t) (H h)

local notation "V" => ReflectedPathValues (Fin (n+1)) (Fin (n+2))
local notation "Path" => C(ℝ≥0,V)

variable {Ωp : Type*} {mΩp : MeasurableSpace Ωp} (Pp : Measure Ωp) [IsProbabilityMeasure Pp]
  (D : (Fin (n+1) ⊕ Fin (n+2)) → ℝ≥0 → Ωp → ℝ)
  (hD : ∀ i, IsBrownianReal (D i) Pp) (hDm : ∀ i t, Measurable (D i t))
  (hDi : iIndepFun (fun i ω t => D i t ω) Pp)

local notation "Phys" => greaterYOneRegularRightPairState (n+1) I wall
local notation "w" => InterlacingWallIndices.greaterY (n+1)

include Dpr hd q₀ huv hEnd hD hDm hDi in
/-- An actual continuous reflected coupling from the normalized source
fibre. It retains the two original upper pushes and independent upper
Brownian drivers. The position laws and posterior use the original
interior eigenfunction, with the full normalizing fibre integral. The
reflected canonical record retains the original-coefficient equation and
all Brownian independence properties for the opposite orientation. -/
theorem actualGreaterYOneRegularRightContinuousCoupling_and_reflection_of_reference
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (x₀ : Upper) (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hNormalizer : ∀ x : Upper, 0 < H h x ∧ H h x < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂KY t y = η rate t * h y)
    (hBasis :
      let hf : Pair → ℝ≥0∞ := h ∘ liveYProjection
      let speedFin := (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
      let μ := StrictGreaterYInitialFibre.measure (x := x₀) R.isOpen speedFin hf
      let Pj := (μ.prod Pp).completion
      letI : IsProbabilityMeasure μ :=
        (greaterYStrictFibre_product_start (n := n) Pp R hc h hh x₀ (hNormalizer x₀)).1
      letI : IsProbabilityMeasure Pj := completion_probability (μ.prod Pp)
      let ℱj := initialProductCompleteFiltration μ Pp (driverVectorNaturalFiltration D hDm)
      let ℱl := initialProductCompleteFiltration μ Pp
        (driverVectorNaturalFiltration (D ∘ Sum.inr) (fun i => hDm (.inr i)))
      let Ξ := InitialProductSpace μ Pp
      ∃ C : ReflectedFixedTimeKernelBasis Pj ℱj ℱl (fun i t (ω : Ξ) => D (.inl i) t ω.2)
          a b (oneWallLowerContactGap w false wall) (oneWallUpperContactGap w false wall)
          x₀.val (fun ω : Ξ => ω.1.lowerState) Qi,
        (∀ᵐ ω ∂Pj, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.lifetime ω → C.observation t ω ∈ Phys) ∧
        ∀ t : ℝ≥0, ∀ᵐ ω ∂Pj, (t : WithTop ℝ≥0) < C.lifetime ω → (C.observation t ω).1 ∈ Upper) :
    ∃ (ν : Measure Path) (hν : IsProbabilityMeasure ν) (z₀ : Pair),
      letI := hν
      HasCanonicalOneWallReflectedSDER ν a b I w false wall ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : Path =>
          canonicalReflectedDriverVector (f t)-canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) ν) ∧
      iIndepFun (fun i (f : Path) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : Path => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ Phys ∧ (f t).1.1 ∈ Upper) ∧
      HasCanonicalGreaterYInteriorCouplingLaws ν z₀ x₀ (Λh h) (Qh rate h) (KXh rate h) (KYh rate h) ∧
      (let νᵣ := ν.map (greaterYReverseReflectedPath (n+1))
       letI : IsProbabilityMeasure νᵣ :=
        (Measure.isProbabilityMeasure_map_iff (greaterYReverseReflectedPath (n+1)).measurable.aemeasurable).2 hν
       HasCanonicalOneWallReflectedSDER νᵣ (fun r => a (-r)) (fun r => -b (-r))
         ((fun r : ℝ => -r) ⁻¹' I) w true (-wall) ∧
       (∀ s t : ℝ≥0, s ≤ t → Indep
         (MeasurableSpace.comap (fun f : Path =>
           canonicalReflectedDriverVector (f t)-canonicalReflectedDriverVector (f s)) inferInstance)
         (canonicalFiltration s) νᵣ) ∧
       iIndepFun (fun i (f : Path) => (canonicalReflectedDriver i).comp f) νᵣ ∧
       IndepFun (fun f : Path => canonicalReflectedDriverVector.comp f)
         (fun f => canonicalReflectedLowerRow.comp f) νᵣ) := by
  let hf : Pair → ℝ≥0∞ := h ∘ liveYProjection
  have hfm : Measurable hf := hh.comp measurable_liveYProjection
  have hfp (z : Pair) : 0 < hf z ∧ hf z < ∞ := hPos _
  let e := η rate
  have he₀ := fellerDoobEigenvalue_zero rate
  have he := fellerDoobEigenvalue_pos_finite rate
  have heAdd := fellerDoobEigenvalue_add rate
  let speed := actualPhysicalDualSpeed I a b c k
  have hSpeed (r : ℝ) : speed r ≠ ∞ := (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)) r
  let μ := StrictGreaterYInitialFibre.measure (x := x₀) R.isOpen hSpeed hf
  have hStart := greaterYStrictFibre_product_start (n := n) Pp R hc h hh x₀ (hNormalizer x₀)
  let _ : IsProbabilityMeasure μ := hStart.1
  let Pj := (μ.prod Pp).completion
  let _ : IsProbabilityMeasure Pj := completion_probability (μ.prod Pp)
  let Ξ := InitialProductSpace μ Pp
  let ℱj := initialProductCompleteFiltration μ Pp (driverVectorNaturalFiltration D hDm)
  let XB (i : Fin (n+1)) (t : ℝ≥0) (ω : Ξ) := D (.inl i) t ω.2
  let z₀ : Pair := (Classical.choice (MeasureTheory.nonempty_of_isProbabilityMeasure μ)).pair
  obtain ⟨C,hPhysical,hStrictFixed⟩ := hBasis
  let Z := C.observation
  let τ := C.lifetime
  let _ (t : ℝ≥0) : IsFiniteKernel (Qi t) :=
    actualGreaterYOneRegularRightInteriorPairKernel_isFinite (n := n+1)
      X Y G R R' Dpr D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd t
  have hS : MeasurableSet (interlacingLiveSet weak I I) := interlacingLiveSet_measurableSet (isClosed_greaterYInterlacing (n+1))
    R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hSide (x : ℝ) (hx : x ∈ I) := W.strict_side_of_mem R.ordConnected Dpr.endpoint_outside hx
  have hK₀ := actualGreaterYOneRegularRightInteriorPairKernel_zero (n := n+1)
    X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
  have hKAdd := actualGreaterYOneRegularRightInteriorPairKernel_add (n := n)
    X Y G R R' Dpr D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd Lb hb
  have hPr := actualGreaterYOneRegularRightInteriorPairKernel_project_y (n := n+1) X Y G R R' Dpr D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd
  have hEig (t : ℝ≥0) (z : Pair) : ∫⁻ z', hf z' ∂Qi t z = e t * hf z :=
    eigen_comp_projection measurable_liveYProjection (Qi t) (KY t) (hPr t) hh (hEigen t) z
  obtain ⟨hCoherent,hHorizons⟩ := ReflectedFixedTimeKernelBasis.lowerDoob_horizons
    μ Pp D hD hDm hDi R.isOpen Qi hK₀ hKAdd z₀ hS h hh hPos e he₀ he heAdd hEig C
  let TQ (k : ℕ) := nnrealKilledRandomInitialDoobMeasure Pj z₀ Z τ hf e (k : ℝ≥0)
  have hData (k : ℕ) := hHorizons (k : ℝ≥0)
  choose hProb tilt hSurvive hDrivers hLower A hPush using hData
  let _ (k : ℕ) : IsProbabilityMeasure (TQ k) := hProb k
  have hAC (k : ℕ) : TQ k ≪ Pj := (tilt k).absolutelyContinuous
  have hNullJ (N : Set Ξ) (_ : MeasurableSet N) (hN : Pj N = 0) : MeasurableSet[ℱj 0] N :=
    initialProductCompleteFiltration_null_initial μ Pp _ N hN
  have hBc (i : Fin (n+1)) : ∀ᵐ ω ∂Pj, Continuous (fun t => XB i t ω) :=
    ((initialProductComplete_brownian μ Pp (driverVectorNaturalFiltration D hDm)
      (D (.inl i)) (hD (.inl i)) (driverVectorNaturalFiltration_adapted D hDm (.inl i))).1).cont
  have hPhysicalQ (k : ℕ) : ∀ᵐ ω ∂TQ k, ∀ t ≤ (k : ℝ≥0), Z t ω ∈ Phys := by
    filter_upwards [(hAC k).ae_le hPhysical,hSurvive k] with ω hState hs t ht
    exact hState t ((WithTop.coe_le_coe.mpr ht).trans_lt hs)
  obtain ⟨ν,F,hν,hSDER,hVInd,hDInd,hYInd,hF,hWindow,hLaw,hReverse⟩ :=
    exists_oneWallCanonicalReflectedLaw_with_reverseGreaterY_of_horizons R Dpr (isLocallyClosed_oneWall_physicalSpace W hSide) Pj ℱj Z
      C.lowerPush C.upperPush XB τ C.lifetime_isStoppingTime hNullJ C.adapted
      C.lowerPush_adapted C.upperPush_adapted (tilt 0).adapted C.continuous_live
      C.regulator_continuous_live hBc TQ hAC hSurvive
      (fun j k hj => hCoherent j k (Nat.cast_le.mpr hj))
      (fun k => (tilt k).brownian) (fun k => (tilt k).coordinate_increment_indep)
      (fun k => (tilt k).vector_increment_indep) hDrivers hLower A
      (fun k => ⟨(hPush k).1,(hPush k).2⟩)
      (fun k => (hPhysicalQ k).mono fun _ hp t ht => (hp t ht).2.2.1)
  let _ : IsProbabilityMeasure ν := hν
  let Wr := reflectedPathValues Z C.lowerPush C.upperPush XB
  have hFm (k : ℕ) : Measurable (F k) := (hF k).mono (ℱj.le _) le_rfl
  have hEq (k : ℕ) : ∀ᵐ ω ∂TQ k, ∀ t : Iic (k : ℝ≥0), F k ω t = Wr t ω := by
    filter_upwards [(hAC k).ae_le hWindow,hSurvive k] with ω hWindow' hs t
    exact hWindow' k hs t
  have hDist (k : ℕ) : IdentDistrib (F k) (ContinuousPathHorizon.restrict k) (TQ k) ν :=
    ⟨(hFm k).aemeasurable,(measurable_restrict k).aemeasurable,(hLaw k).symm⟩
  have hCarrier : IsLocallyClosed Phys :=
    interlacingLiveSet_isLocallyClosed (isClosed_greaterYInterlacing (n+1))
      (isLocallyClosed_oneWall_physicalSpace W hSide) (isLocallyClosed_oneWall_physicalSpace W hSide)
  have hPhys : ∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ Phys :=
    ae_all_time_mem_locallyClosed_of_windows TQ Wr F hEq hDist
      (hCarrier.preimage continuous_fst) hPhysicalQ
  have hInitial : Pj.map (liveCarrierPath z₀ Z 0) = Λh h x₀ := by
    have he₁ : liveCarrierPath z₀ Z 0 = fun ω : Ξ => ω.1.pair := by
      funext ω
      apply Subtype.ext
      have hp : Z 0 ω = ω.1.pair.val :=
        (C.initial ω).trans (Prod.ext ω.1.upper_eq.symm rfl)
      exact (liveCarrierPath_coe_of_mem z₀ Z 0 ω (by
        rw [Real.toNNReal_zero,hp]
        exact ω.1.pair.property)).trans (by simpa only [Real.toNNReal_zero] using hp)
    rw [he₁]
    exact hStart.2.map_eq
  obtain ⟨hRead,hI,M,hJ,hM,hMarkov⟩ := canonicalJointDoobMarkov_of_fixedTime_horizons
    hS z₀ (fun z : V => z.1) measurable_fst Pj ℱj Wr Z (fun _ _ => rfl) τ
    C.lifetime_isStoppingTime C.adapted C.fixedTime_live Qi hK₀ hKAdd
    hf hfm hfp e he₀ he heAdd hEig (C.killed z₀) C.lifetime_pos ν F hFm hLaw hEq
  have hFD := markovFDD_of_natural_markov ν _ _ M hMarkov
  rw [hI,hInitial] at hFD
  have hReadout := greaterYOneRegularRight_source_markovReadout X Y G R R' Dpr D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd Lb hb rate h hh hPos hNormalizer hEigen x₀ z₀ ν M hM hFD hRead
  obtain ⟨_,_,hUpper,hΛ,hInter⟩ := actualGreaterYOneRegularRightInteriorDoobSemigroups X Y G R R' Dpr D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd Lb hb rate h hh hPos hNormalizer hEigen
  have hFibre (x : Upper) := actualGreaterYOneRegularRightNormalizedLink_initial_upper (k := k) R hc h hh x (hNormalizer x)
  let _ : IsMarkovKernel (Λh h) := hΛ
  have hSupport (a : Upper) : ∀ᵐ z ∂Λh h a, physicalUpperProjection x₀ z = a := by
    filter_upwards [hFibre a] with z hz
    exact Subtype.ext ((physicalUpperProjection_eq_of_mem x₀ z (hz ▸ a.property)).trans hz)
  have hTau (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} :=
    ℱj.le t _ (C.lifetime_isStoppingTime.measurableSet_gt t)
  have hAdapt (t : ℝ≥0) : Measurable[ℱj t] (liveCarrierPath z₀ Z t) :=
    @liveCarrierPath_measurable_at Ξ _ (ℱj t) _ _ hS z₀ Z t (C.adapted t).measurable
  have hInit : Pj.map (liveCarrierPath z₀ Z 0) = Λh h ∘ₘ Measure.dirac x₀ := by
    rw [Measure.dirac_bind (Λh h).measurable]
    exact hInitial
  let Xobs (k : ℕ) (t : ℝ≥0) (ω : Ξ) :=
    physicalUpperProjection x₀ (liveCarrierPath z₀ Z (min t (k : ℝ≥0) : ℝ≥0) ω)
  have hXlaw (k : ℕ) := markovFunctions_randomKilledDoob_at_horizon Pj z₀ Z τ ℱj hTau hAdapt
    Qi hK₀ hKAdd hf hfm hfp e he₀ he heAdd hEig (C.killed z₀) C.lifetime_pos
    (KXh rate h) hUpper.2.1 hUpper.1 hUpper.2.2 (Measure.dirac x₀) (Λh h)
    (physicalUpperProjection x₀) (measurable_physicalUpperProjection R.isOpen x₀)
    hSupport hInter hInit (k : ℝ≥0)
  let raw : C(V,Fin (n+1) → ℝ) := ⟨fun q => q.1.1,continuous_fst.comp continuous_fst⟩
  have hXphysical (k : ℕ) (t : ℝ≥0) (ht : t ≤ (k : ℝ≥0)) :
      ∀ᵐ ω ∂TQ k, (Xobs k t ω).val = raw (F k ω ⟨t,ht⟩) := by
    filter_upwards [(hAC k).ae_le (C.fixedTime_live t),(hAC k).ae_le (hStrictFixed t),
      hSurvive k,hEq k] with ω hl hx hs heq
    have htau : (t : WithTop ℝ≥0) < τ ω := (WithTop.coe_le_coe.mpr ht).trans_lt hs
    have hz : (liveCarrierPath z₀ Z t ω).val = Z t ω :=
      (liveCarrierPath_coe_of_mem z₀ Z t ω (by simpa only [Real.toNNReal_coe] using hl htau)).trans
        (by rw [Real.toNNReal_coe])
    have hRow : (liveCarrierPath z₀ Z t ω).val.1 ∈ Upper := (congrArg Prod.fst hz).symm ▸ hx htau
    rw [show Xobs k t ω = physicalUpperProjection x₀ (liveCarrierPath z₀ Z t ω) by
      simp only [Xobs,min_eq_left ht]]
    rw [physicalUpperProjection_eq_of_mem x₀ _ hRow,hz,heq ⟨t,ht⟩]
    rfl
  let _ : IsSFiniteKernel Γ := physicalWeightedFibreKernel_isSFinite R.isOpen hw
    (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
  have hHm : Measurable (H h) := measurable_kernelNormalizer Γ hfm
  have hHEn := actualGreaterYOneRegularRightNormalizer_eigen X Y G R R' Dpr D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd rate h hh hEigen
  have hStrict := ae_canonical_upperStrict_of_actualFellerKMDoob_horizons
    X R hNull hc hk μ Pp
    (D ∘ Sum.inl) (fun i => hD (.inl i)) (fun i => hDm (.inl i))
    (hDi.precomp Sum.inl_injective) x₀ (H h) hHm hNormalizer e he₀ he heAdd hHEn ν TQ F hFm hLaw
    Wr hEq raw Xobs hXphysical (fun k => (hXlaw k).2.1) (fun k => by
      obtain ⟨hX,hMarkovX⟩ := (hXlaw k).2.2
      exact ⟨_,hX,fun _ _ => rfl,hMarkovX⟩)
  refine ⟨ν,hν,z₀,hSDER,hVInd,hDInd,hYInd,?_,hReadout,hReverse⟩
  filter_upwards [hPhys,hStrict] with f hp hs t
  exact ⟨hp t,hs t⟩


include Dpr hd q₀ huv hEnd hD hDm hDi in
/-- The continuous right-wall coupling from a normalized reference basis. -/
theorem actualGreaterYOneRegularRightContinuousCoupling_of_reference
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (x₀ : Upper) (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hNormalizer : ∀ x : Upper, 0 < H h x ∧ H h x < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂KY t y = η rate t * h y)
    (hBasis :
      let hf : Pair → ℝ≥0∞ := h ∘ liveYProjection
      let speedFin := (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
      let μ := StrictGreaterYInitialFibre.measure (x := x₀) R.isOpen speedFin hf
      let Pj := (μ.prod Pp).completion
      letI : IsProbabilityMeasure μ :=
        (greaterYStrictFibre_product_start (n := n) Pp R hc h hh x₀ (hNormalizer x₀)).1
      letI : IsProbabilityMeasure Pj := completion_probability (μ.prod Pp)
      let ℱj := initialProductCompleteFiltration μ Pp (driverVectorNaturalFiltration D hDm)
      let ℱl := initialProductCompleteFiltration μ Pp
        (driverVectorNaturalFiltration (D ∘ Sum.inr) (fun i => hDm (.inr i)))
      let Ξ := InitialProductSpace μ Pp
      ∃ C : ReflectedFixedTimeKernelBasis Pj ℱj ℱl (fun i t (ω : Ξ) => D (.inl i) t ω.2)
          a b (oneWallLowerContactGap w false wall) (oneWallUpperContactGap w false wall)
          x₀.val (fun ω : Ξ => ω.1.lowerState) Qi,
        (∀ᵐ ω ∂Pj, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.lifetime ω → C.observation t ω ∈ Phys) ∧
        ∀ t : ℝ≥0, ∀ᵐ ω ∂Pj, (t : WithTop ℝ≥0) < C.lifetime ω → (C.observation t ω).1 ∈ Upper) :
    ∃ (ν : Measure Path) (hν : IsProbabilityMeasure ν) (z₀ : Pair),
      letI := hν
      HasCanonicalOneWallReflectedSDER ν a b I w false wall ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : Path =>
          canonicalReflectedDriverVector (f t)-canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) ν) ∧
      iIndepFun (fun i (f : Path) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : Path => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ Phys ∧ (f t).1.1 ∈ Upper) ∧
      HasCanonicalGreaterYInteriorCouplingLaws ν z₀ x₀ (Λh h) (Qh rate h) (KXh rate h) (KYh rate h) := by
  obtain ⟨ν,hν,z₀,hSDER,hVInd,hDInd,hYInd,hPhysical,hLaw,_⟩ :=
    actualGreaterYOneRegularRightContinuousCoupling_and_reflection_of_reference X Y G R R' Dpr D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd Pp D hD hDm hDi Lb hb x₀ rate h hh hPos hNormalizer hEigen hBasis
  exact ⟨ν,hν,z₀,hSDER,hVInd,hDInd,hYInd,hPhysical,hLaw⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
