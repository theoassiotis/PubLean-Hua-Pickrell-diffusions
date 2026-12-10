module

public import InterlacingDiffusions.Stochastic.CanonicalEqualInteriorCoupling
public import InterlacingDiffusions.Stochastic.RandomInitialUpperStrictHorizons
public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalCouplingLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomProductBasis
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualInteriorFibreProduct
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobSourceReference
public import InterlacingDiffusions.Kernel.RandomKilledDoobMarkovFunctions

/-! The continuous equal-size coupling with a regular absorbing left
primal endpoint and its reflecting dual. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 4500000
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ContinuousPathHorizon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I true wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)

variable {n : ℕ}
local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "weak" => {z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak I I
local notation "Upper" => interiorStrictChamber I (n+1)
local notation "Q" => actualAbsorbingLeftEqualInteriorKernel (n := n)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} (P' : Measure Ω') [IsProbabilityMeasure P']
  (B' : (Fin (n+1) ⊕ Fin (n+1)) → ℝ≥0 → Ω' → ℝ) (hB' : ∀ i, IsBrownianReal (B' i) P')
  (hBm : ∀ i t, Measurable (B' i t)) (hBi : iIndepFun (fun i ω t => B' i t ω) P')

local notation "V" => ReflectedPathValues (Fin (n+1)) (Fin (n+1))
local notation "w" => InterlacingWallIndices.equal (n+1)
local notation "Kw" => Y.actualOneWallUpperKernel (m := n+1) G R' D' hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) L hbd hρ hNoise u v
local notation "Ky" => fun t => regularInteriorUpperKernel R.isOpen (Kw t)
local notation "H" => actualAbsorbingLeftEqualNormalizer (n := n) (c := c) (k := k) R
local notation "Λ" => actualAbsorbingLeftEqualNormalizedLink (n := n) (c := c) (k := k) R
local notation "Qh" => actualAbsorbingLeftEqualJointDoobKernel (n := n) X Y G R R' D'
  hNull hc hk L hbd hρ hNoise u v
local notation "Kh" => actualAbsorbingLeftEqualUpperDoobKernel (n := n) X R hNull hc hk
local notation "Kyh" => actualAbsorbingLeftEqualLowerDoobKernel (n := n) Y G R R' D' hd hNull
  hc hk L hbd hρ hNoise q₀ u v huv

include D hd q₀ huv hB' hBm hBi in
/-- The actual source equal-size initial link, the original reflected
equation and Brownian drivers, and both displayed Doob transition laws
on one continuous probability space. -/
theorem actualAbsorbingLeftEqualContinuousCoupling
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (x : Upper) (rate : ℝ) (h : Upper → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x' : Upper, 0 < H h x' ∧ H h x' < ∞) :
    ∃ (ν : Measure C(ℝ≥0,V)) (hν : IsProbabilityMeasure ν) (z₀ : Live),
      letI := hν
      HasCanonicalOneWallReflectedSDER ν a b I w true wall ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : C(ℝ≥0,V) =>
          canonicalReflectedDriverVector (f t) - canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) ν) ∧
      iIndepFun (fun i (f : C(ℝ≥0,V)) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : C(ℝ≥0,V) => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0,
        (f t).1 ∈ interlacingLiveSet weak (insert wall I) (insert wall I) ∧ (f t).1.1 ∈ Upper) ∧
      HasCanonicalEqualInteriorCouplingLaws ν z₀ x (Λ h) (Qh rate h) (Kh rate h) (Kyh hSigma rate h) := by
  let η := fellerDoobEigenvalue rate
  let z₀ : Live := ⟨(x.val,x.val),
    ⟨fun _ => le_rfl,fun i j hij => x.property.1.monotone (show i.val ≤ j.val by omega)⟩,
    x.property.1,x.property.2,x.property.2⟩
  let speed := actualPhysicalDualSpeed I a b c k
  have hSpeed : Measurable speed := measurable_actualPhysicalDualSpeed R hc k
  have hSpeedFin (r : ℝ) : speed r ≠ ∞ := actualPhysicalDualSpeed_ne_top r
  let hf : Live → ℝ≥0∞ := h ∘ liveYProjection
  have hfm : Measurable hf := hh.comp measurable_liveYProjection
  let μ := StrictEqualInitialFibre.measure (x := x) R.isOpen hSpeedFin hf
  let _ : IsProbabilityMeasure μ :=
    (absorbingLeftEqualStrictFibre_product_start P' R hc h hh x (hH x)).1
  let Pj := (μ.prod P').completion
  let _ : IsProbabilityMeasure Pj := completion_probability (μ.prod P')
  let Ξ := InitialProductSpace μ P'
  let ℱj := initialProductCompleteFiltration μ P' (driverVectorNaturalFiltration B' hBm)
  let XB (i : Fin (n+1)) (t : ℝ≥0) (ω : Ξ) := B' (.inl i) t ω.2
  have hBasis := exists_absorbingLeftEqualProductFixedTimeKernelBasis
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv P' B' hB' hBm hBi x μ hSigma Lb hb
  obtain ⟨C,hPhysical,hStrictFixed⟩ := hBasis
  let Z := C.observation
  let τ := C.lifetime
  let _ (t : ℝ≥0) : IsSFiniteKernel (Q t) := actualAbsorbingLeftEqualInteriorKernel_isSFinite
    X Y G R R' D' hNull hc hk L hbd hρ hNoise u v t
  have hS := interlacingLiveSet_measurableSet (isClosed_equalInterlacing (n+1))
    R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hK₀ := actualAbsorbingLeftEqualInteriorKernel_zero (n := n)
    X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
  have hKAdd := actualAbsorbingLeftEqualInteriorKernel_add (n := n)
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hSigma Lb hb
  have hPairEigen (d : ℝ≥0) (z : Live) : ∫⁻ z', hf z' ∂Q d z = η d * hf z :=
    eigen_comp_projection measurable_liveYProjection (Q d) (Ky d)
      (actualAbsorbingLeftEqualInteriorKernel_project_y X Y G R R' D D' hd hNull
        hc hk L hbd hρ hNoise q₀ u v huv hSigma Lb hb d) hh (hEigen d) z
  have hη₀ := fellerDoobEigenvalue_zero rate
  have hη := fellerDoobEigenvalue_pos_finite rate
  have hηAdd := fellerDoobEigenvalue_add rate
  have hHorizons := ReflectedFixedTimeKernelBasis.lowerDoob_horizons μ P' B' hB' hBm hBi
    R.isOpen Q hK₀ hKAdd z₀ hS h hh hPosFin η hη₀ hη hηAdd hPairEigen C
  dsimp only at hHorizons
  obtain ⟨hCoherent,hHorizon⟩ := hHorizons
  let TQ (j : ℕ) := nnrealKilledRandomInitialDoobMeasure Pj z₀ Z τ hf η (j : ℝ≥0)
  have data (j : ℕ) := hHorizon (j : ℝ≥0)
  choose hProb tilt hSurv hDrivers hLower A hPush using data
  let _ (j : ℕ) : IsProbabilityMeasure (TQ j) := hProb j
  have hAC (j : ℕ) : TQ j ≪ Pj := (tilt j).absolutelyContinuous
  have hNullJ (N : Set Ξ) (_ : MeasurableSet N) (hN : Pj N = 0) : MeasurableSet[ℱj 0] N :=
    initialProductCompleteFiltration_null_initial μ P' _ N hN
  have hBc (i : Fin (n+1)) : ∀ᵐ ω ∂Pj, Continuous (fun t => XB i t ω) :=
    ((initialProductComplete_brownian μ P' (driverVectorNaturalFiltration B' hBm)
      (B' (.inl i)) (hB' (.inl i)) (driverVectorNaturalFiltration_adapted B' hBm (.inl i))).1).cont
  have hSide (r : ℝ) (hr : r ∈ I) := W.strict_side_of_mem R.ordConnected D.endpoint_outside hr
  have hLoc : IsLocallyClosed (insert wall I) := OneWallRegularTwoLevelStage.isLocallyClosed_oneWall_physicalSpace W hSide
  have hPhysicalQ (j : ℕ) : ∀ᵐ ω ∂TQ j, ∀ t ≤ (j : ℝ≥0),
      Z t ω ∈ interlacingLiveSet weak (insert wall I) (insert wall I) := by
    filter_upwards [(hAC j).ae_le hPhysical,hSurv j] with ω hL hs t ht
    exact hL t ((WithTop.coe_le_coe.mpr ht).trans_lt hs)
  obtain ⟨ν,F,hν,hSDER,hVInd,hDInd,hYInd,hF,hWindow,hLaw⟩ :=
    exists_oneWallCanonicalReflectedLaw_of_horizons R w D hLoc Pj ℱj Z
      C.lowerPush C.upperPush XB τ C.lifetime_isStoppingTime hNullJ C.adapted
      C.lowerPush_adapted C.upperPush_adapted (tilt 0).adapted C.continuous_live
      C.regulator_continuous_live hBc TQ hAC hSurv
      (fun m j hj => hCoherent m j (Nat.cast_le.mpr hj))
      (fun j => (tilt j).brownian) (fun j => (tilt j).coordinate_increment_indep)
      (fun j => (tilt j).vector_increment_indep) hDrivers hLower A hPush
      (fun j => (hPhysicalQ j).mono fun _ hL t ht => (hL t ht).2.2.1)
  let _ : IsProbabilityMeasure ν := hν
  let Wr := reflectedPathValues Z C.lowerPush C.upperPush XB
  have hFm (j : ℕ) : Measurable (F j) := (hF j).mono (ℱj.le _) le_rfl
  have hEq (j : ℕ) : ∀ᵐ ω ∂TQ j, ∀ t : Iic (j : ℝ≥0), F j ω t = Wr t ω := by
    filter_upwards [(hAC j).ae_le hWindow,hSurv j] with ω hw hs t
    exact hw j hs t
  have hDist (j : ℕ) : IdentDistrib (F j) (ContinuousPathHorizon.restrict j) (TQ j) ν :=
    ⟨(hFm j).aemeasurable,(measurable_restrict j).aemeasurable,(hLaw j).symm⟩
  have hAllPhysical : ∀ᵐ f ∂ν, ∀ t : ℝ≥0,
      (f t).1 ∈ interlacingLiveSet weak (insert wall I) (insert wall I) :=
    ae_all_time_mem_locallyClosed_of_windows TQ Wr F hEq hDist
      ((interlacingLiveSet_isLocallyClosed (isClosed_equalInterlacing (n+1)) hLoc hLoc).preimage continuous_fst)
      hPhysicalQ
  have hInitial := StrictEqualInitialFibre.product_liveCarrierPath_initial_map_eq_comp_dirac
    R.isOpen hSpeed hSpeedFin hf P' z₀ Z C.initial
  change Pj.map (liveCarrierPath z₀ Z 0) = (Λ h) ∘ₘ Measure.dirac x at hInitial
  have hInit : Pj.map (liveCarrierPath z₀ Z 0) = Λ h x := by
    rwa [Measure.dirac_bind (Λ h).measurable] at hInitial
  have hInter (t : ℝ≥0) := actualAbsorbingLeftEqualNormalizedIntertwining
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hSigma Lb hb
    rate h hh hPosFin hEigen hH t
  let _ : IsMarkovKernel (Λ h) := (hInter 0).1
  have hSupport (a : Upper) : ∀ᵐ z ∂Λ h a, physicalUpperProjection x z = a :=
    ae_normalizedPhysicalWeightedFibreKernel_projection R.isOpen (isClosed_equalInterlacing (n+1))
      hSpeed hSpeedFin hfm x a
  have hU := actualAbsorbingLeftEqualUpperDoob_semigroup X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hSigma Lb hb rate h hh hEigen hH
  have hV := actualAbsorbingLeftEqualLowerDoob_semigroup Y G R R' D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hSigma rate h hh hPosFin hEigen
  have hKV (t : ℝ≥0) := (actualAbsorbingLeftEqualLowerDoob_projection X Y G R R' D D' hd hNull
    hc hk L hbd hρ hNoise q₀ u v huv hSigma Lb hb rate h hh hPosFin hEigen t).2.2
  have hReadout : HasCanonicalEqualInteriorCouplingLaws ν z₀ x (Λ h) (Qh rate h)
      (Kh rate h) (Kyh hSigma rate h) :=
    hasCanonicalEqualInteriorCouplingLaws_of_horizons x R.isOpen z₀ Q hK₀ hKAdd C h hh hPosFin
      η hη₀ hη hηAdd hPairEigen (Λ h) hSupport hInit (Kh rate h) (Kyh hSigma rate h)
      hU hV (fun t => (hInter t).2.2.2) hKV hStrictFixed ν F hFm hLaw hEq
  have hTau (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} :=
    ℱj.le t _ (C.lifetime_isStoppingTime.measurableSet_gt t)
  have hAdapt (t : ℝ≥0) : Measurable[ℱj t] (liveCarrierPath z₀ Z t) :=
    @liveCarrierPath_measurable_at Ξ _ (ℱj t) _ _ hS z₀ Z t (C.adapted t).measurable
  let Xobs (j : ℕ) (t : ℝ≥0) (ω : Ξ) :=
    physicalUpperProjection x (liveCarrierPath z₀ Z (min t (j : ℝ≥0) : ℝ≥0) ω)
  have hXlaw (j : ℕ) := markovFunctions_randomKilledDoob_at_horizon Pj z₀ Z τ ℱj hTau hAdapt
    Q hK₀ hKAdd hf hfm (fun z => hPosFin (liveYProjection z)) η hη₀ hη hηAdd hPairEigen
    (C.killed z₀) C.lifetime_pos (Kh rate h) hU.2.1 hU.1 hU.2.2
    (Measure.dirac x) (Λ h) (physicalUpperProjection x) (measurable_physicalUpperProjection R.isOpen x)
    hSupport (fun t => (hInter t).2.2.2) hInitial (j : ℝ≥0)
  let raw : C(V,Fin (n+1) → ℝ) := ⟨fun q => q.1.1, continuous_fst.comp continuous_fst⟩
  have hXphysical (j : ℕ) (t : ℝ≥0) (ht : t ≤ (j : ℝ≥0)) :
      ∀ᵐ ω ∂TQ j, (Xobs j t ω).val = raw (F j ω ⟨t,ht⟩) := by
    filter_upwards [(hAC j).ae_le (C.fixedTime_live t),(hAC j).ae_le (hStrictFixed t),
      hSurv j,hEq j] with ω hl hx hs he
    have hτ : (t : WithTop ℝ≥0) < τ ω := (WithTop.coe_le_coe.mpr ht).trans_lt hs
    have hz : (liveCarrierPath z₀ Z t ω).val = Z t ω :=
      (liveCarrierPath_coe_of_mem z₀ Z t ω (by simpa only [Real.toNNReal_coe] using hl hτ)).trans
        (by rw [Real.toNNReal_coe])
    have hRow : (liveCarrierPath z₀ Z t ω).val.1 ∈ Upper := (congrArg Prod.fst hz).symm ▸ hx hτ
    rw [show Xobs j t ω = physicalUpperProjection x (liveCarrierPath z₀ Z t ω) by
      simp only [Xobs,min_eq_left ht]]
    rw [physicalUpperProjection_eq_of_mem x _ hRow,hz,he ⟨t,ht⟩]
    rfl
  let Λ₀ := physicalWeightedFibreKernel R.isOpen (isClosed_equalInterlacing (n+1)) speed
  let _ : IsSFiniteKernel Λ₀ :=
    physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_equalInterlacing (n+1)) hSpeedFin
  have hHm : Measurable (H h) := measurable_kernelNormalizer Λ₀ hfm
  have hHEigen := actualAbsorbingLeftEqualNormalizer_eigen X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hSigma Lb hb rate h hh hEigen
  have hStrict := ae_canonical_upperStrict_of_actualFellerKMDoob_horizons X R hNull hc hk μ P'
    (B' ∘ Sum.inl) (fun i => hB' (.inl i)) (fun i => hBm (.inl i))
    (hBi.precomp Sum.inl_injective) x (H h) hHm hH η hη₀ hη hηAdd hHEigen ν TQ F hFm hLaw
    Wr hEq raw Xobs hXphysical (fun j => (hXlaw j).2.1) (fun j => by
      obtain ⟨hX,hMarkovX⟩ := (hXlaw j).2.2
      exact ⟨_,hX,fun _ _ => rfl,hMarkovX⟩)
  exact ⟨ν,hν,z₀,hSDER,hVInd,hDInd,hYInd,
    by filter_upwards [hAllPhysical,hStrict] with f hp hs t; exact ⟨hp t,hs t⟩,hReadout⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
