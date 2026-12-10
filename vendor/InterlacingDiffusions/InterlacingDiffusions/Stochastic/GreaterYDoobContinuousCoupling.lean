module

public import InterlacingDiffusions.Stochastic.GreaterYRandomDoobHorizons
public import InterlacingDiffusions.Stochastic.CanonicalGreaterYInteriorCoupling
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalSDER
public import InterlacingDiffusions.Stochastic.RandomInitialUpperStrictHorizons
public import InterlacingDiffusions.Kernel.RandomKilledDoobMarkovFunctions

/-! The continuous opposite unequal coupling, with the physical upper
reflections and conditional lower law under the actual source kernels. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic

/-- The two gaps of a greater-Y horizon are its two genuine moving wall contacts. -/
private def greaterYContact_to_reflectedHorizon
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {m : ℕ} {B : Fin m → ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    {hB : ∀ i, IsBrownianReal (B i) Q}
    {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) Q}
    {a b : ℝ → ℝ} {Z : ℝ≥0 → Ω → (Fin m → ℝ) × (Fin (m+1) → ℝ)} {T : ℝ≥0}
    (H : ReflectedContactHorizon Q hB ℱ hBa hind a b greaterYLowerContactGap
      greaterYUpperContactGap Z T) :
    ReflectedCouplingHorizon Q hB ℱ hBa hind a b (InterlacingWallIndices.greaterY m) Z T where
  lowerPush := H.lowerPush
  upperPush := H.upperPush
  lowerPush_adapted := H.lowerPush_adapted
  upperPush_adapted := H.upperPush_adapted
  cutoff := H.cutoff
  lo := H.lo
  hi := H.hi
  equation := H.equation
  covers := H.covers
  genuine_contacts := fun i => (H.contact i).mono fun _ h j =>
    ⟨(h j).1.mono (fun _ ht => ⟨i.castSucc,rfl,sub_eq_zero.mp ht⟩),
      (h j).2.mono (fun _ ht => ⟨i.succ,rfl,(sub_eq_zero.mp ht).symm⟩)⟩
  physical_equation := H.physical_equation

namespace ScalarStartLaw


variable {Ω₀ Ω : Type*} {m₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  {n : ℕ}
  (P : Measure Ω) [IsProbabilityMeasure P]
  (D : (Fin (n+1) ⊕ Fin (n+2)) → ℝ≥0 → Ω → ℝ)
  (hD : ∀ i, IsBrownianReal (D i) P)
  (hDm : ∀ i t, Measurable (D i t))
  (hDi : iIndepFun (fun i ω t => D i t ω) P)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

open ContinuousPathHorizon
local notation "Upper" => interiorStrictChamber I (n+1)
local notation "Lower" => interiorStrictChamber I (n+2)
local notation "Live" => GreaterYInitialLive I (n+1)
local notation "V" => ReflectedPathValues (Fin (n+1)) (Fin (n+2))
local notation "w" => InterlacingWallIndices.greaterY (n+1)
local notation "weak" => {z : (Fin (n+1) → ℝ) × (Fin (n+2) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "kD" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "Q" => actualGreaterYFellerBlockKernel (n := n+1) F₀ G₀ R hNull hc hk
local notation "Ky" => actualFellerKMKernel (n := n+2) G₀ R.dual hNull hc kD
local notation "H" => actualGreaterYNormalizer (n := n) (c := c) (k := k) R
local notation "Λ" => actualGreaterYNormalizedLink (n := n) (c := c) (k := k) R
local notation "Qh" => actualGreaterYJointDoobKernel (n := n) F₀ G₀ R hNull hc hk
local notation "Kh" => fun rate h t => actualFellerKMDoobKernel F₀ R hNull hc hk t
  (fellerDoobEigenvalue rate t) (H h)
local notation "Kyh" => fun rate h t => actualFellerKMDoobKernel G₀ R.dual hNull hc kD t
  (fellerDoobEigenvalue rate t) h

include hD hDm hDi in
set_option maxHeartbeats 2800000 in
/-- The opposite unequal configuration with natural or exit primal endpoints.
The continuous canonical law includes the original upper Brownian drivers,
both individual pushes, the two marginal Doob laws, and the conditional
lower law given the whole upper history. -/
theorem actualGreaterYContinuousCoupling_of_both_primalN
    {v : ℝ} (hv : v ∈ I)
    (hL : scalarFellerLowerN a b I c k v = ⊤)
    (hU : scalarFellerUpperN a b I c k v = ⊤)
    (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (x : Upper) (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x' : Upper, 0 < H h x' ∧ H h x' < ∞) :
    ∃ (ν : Measure C(ℝ≥0,V)) (hν : IsProbabilityMeasure ν) (z₀ : Live),
      letI := hν
      HasCanonicalReflectedSDER ν a b I w ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : C(ℝ≥0,V) =>
          canonicalReflectedDriverVector (f t) - canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) ν) ∧
      iIndepFun (fun i (f : C(ℝ≥0,V)) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : C(ℝ≥0,V) => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0,
        (f t).1 ∈ interlacingLiveSet weak I I ∧ (f t).1.1 ∈ Upper) ∧
      HasCanonicalGreaterYInteriorCouplingLaws ν z₀ x (Λ h) (Qh rate h) (Kh rate h) (Kyh rate h) := by
  let η := fellerDoobEigenvalue rate
  let speed := actualPhysicalDualSpeed I a b c k
  have hSpeed : Measurable speed := measurable_actualPhysicalDualSpeed R hc k
  have hSpeedFin (r : ℝ) : speed r ≠ ∞ := actualPhysicalDualSpeed_ne_top r
  let hf : Live → ℝ≥0∞ := h ∘ liveYProjection
  have hfm : Measurable hf := hh.comp measurable_liveYProjection
  let μ := StrictGreaterYInitialFibre.measure (x := x) R.isOpen hSpeedFin hf
  have hStart := greaterYStrictFibre_product_start P R hc h hh x (hH x)
  let _ : IsProbabilityMeasure μ := hStart.1
  let Pj := (μ.prod P).completion
  let _ : IsProbabilityMeasure Pj := completion_probability (Measure.prod μ P)
  let Ξ := InitialProductSpace μ P
  let ℱj := initialProductCompleteFiltration μ P (driverVectorNaturalFiltration D hDm)
  let XB (i : Fin (n+1)) (t : ℝ≥0) (ω : Ξ) := D (.inl i) t ω.2
  let z₀ : Live := (Classical.choice (MeasureTheory.nonempty_of_isProbabilityMeasure μ)).pair
  obtain ⟨C,hPhysical,hStrictFixed⟩ := exists_greaterYProductFixedTimeKernelBasis
    F₀ G₀ R hNull hc hk P D hD hDm hDi x μ hv hL hU Lb Ly K hb hyb hρ hnoise
  let Z := C.observation
  let τ := C.lifetime
  let _ (t : ℝ≥0) : IsSFiniteKernel (Q t) := actualGreaterYFellerBlockKernel_isSFinite F₀ G₀ R hNull hc hk t
  have hS := interlacingLiveSet_measurableSet (isClosed_greaterYInterlacing (n+1))
    R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hK₀ := actualGreaterYFellerBlockKernel_zero (n := n+1) F₀ G₀ R hNull hc hk
  have hKAdd := actualGreaterYFellerBlockKernel_add_of_regular (n := n) F₀ G₀ R hNull hc hk hv hL hU Lb K hb hρ hnoise
  have hPairEigen (d : ℝ≥0) (z : Live) : ∫⁻ z', hf z' ∂Q d z = η d * hf z :=
    eigen_comp_projection measurable_liveYProjection (Q d) (Ky d)
      (actualGreaterYFellerBlockKernel_project_y F₀ G₀ R hNull hc hk hv hL hU d) hh (hEigen d) z
  have hη₀ := fellerDoobEigenvalue_zero rate
  have hη := fellerDoobEigenvalue_pos_finite rate
  have hηAdd := fellerDoobEigenvalue_add rate
  have hHorizons := ReflectedFixedTimeKernelBasis.lowerDoob_horizons μ P D hD hDm hDi
    R.isOpen Q hK₀ hKAdd z₀ hS h hh hPosFin η hη₀ hη hηAdd hPairEigen C
  dsimp only at hHorizons
  obtain ⟨hCoherent,hHorizon⟩ := hHorizons
  let TQ (j : ℕ) := nnrealKilledRandomInitialDoobMeasure Pj z₀ Z τ hf η (j : ℝ≥0)
  have data (j : ℕ) := hHorizon (j : ℝ≥0)
  choose hProb tilt hSurv hDrivers hLower A hPush using data
  let _ (j : ℕ) : IsProbabilityMeasure (TQ j) := hProb j
  have hAC (j : ℕ) : TQ j ≪ Pj := (tilt j).absolutelyContinuous
  have hNullJ (N : Set Ξ) (_ : MeasurableSet N) (hN : Pj N = 0) : MeasurableSet[ℱj 0] N :=
    initialProductCompleteFiltration_null_initial μ P _ N hN
  have hBc (i : Fin (n+1)) : ∀ᵐ ω ∂Pj, Continuous (fun t => XB i t ω) :=
    ((initialProductComplete_brownian μ P (driverVectorNaturalFiltration D hDm)
      (D (.inl i)) (hD (.inl i)) (driverVectorNaturalFiltration_adapted D hDm (.inl i))).1).cont
  have hPhysicalQ (j : ℕ) : ∀ᵐ ω ∂TQ j, ∀ t ≤ (j : ℝ≥0),
      Z t ω ∈ interlacingLiveSet weak I I := by
    filter_upwards [(hAC j).ae_le hPhysical,hSurv j] with ω hLive hs t ht
    exact hLive t ((WithTop.coe_le_coe.mpr ht).trans_lt hs)
  obtain ⟨ν,F,hν,hF,hWindow,hLaw⟩ := exists_reflectedPathMeasure_of_coherent_horizons
    Pj ℱj Z C.lowerPush C.upperPush XB τ C.lifetime_isStoppingTime hNullJ C.adapted
    C.lowerPush_adapted C.upperPush_adapted (tilt 0).adapted C.continuous_live
    C.regulator_continuous_live hBc TQ hAC hSurv
    (fun m j hj => hCoherent m j (Nat.cast_le.mpr hj))
  let _ : IsProbabilityMeasure ν := hν
  let Wr := reflectedPathValues Z C.lowerPush C.upperPush XB
  have hFm (j : ℕ) : Measurable (F j) := (hF j).mono (ℱj.le _) le_rfl
  have hEq (j : ℕ) : ∀ᵐ ω ∂TQ j, ∀ t : Iic (j : ℝ≥0), F j ω t = Wr t ω := by
    filter_upwards [(hAC j).ae_le hWindow,hSurv j] with ω hw hs t
    exact hw j hs t
  have hDist (j : ℕ) : IdentDistrib (F j) (ContinuousPathHorizon.restrict j) (TQ j) ν :=
    ⟨(hFm j).aemeasurable,(measurable_restrict j).aemeasurable,(hLaw j).symm⟩
  have hSDER := hasCanonicalReflectedSDER_of_horizons R w ν TQ F hFm hLaw
    Z C.lowerPush C.upperPush XB hEq C.adapted C.lowerPush_adapted C.upperPush_adapted
    (tilt 0).adapted (fun j => (tilt j).brownian) (fun j => (tilt j).coordinate_increment_indep)
    (fun j => greaterYContact_to_reflectedHorizon (A j)) hPush
    (fun j => (hPhysicalQ j).mono fun _ hp t ht => (hp t ht).2.2.1)
  have hVInd := vector_increment_indep_canonicalFiltration_of_windows TQ Wr F hEq hDist
    canonicalReflectedDriverVector ℱj
    (reflectedPathValues_adapted C.adapted C.lowerPush_adapted C.upperPush_adapted (tilt 0).adapted)
    (fun j => (tilt j).vector_increment_indep)
  have hDInd := iIndepFun_components_of_horizon_laws ν TQ F hFm hLaw Wr hEq canonicalReflectedDriver hDrivers
  have hYInd := indepFun_components_of_horizon_laws ν TQ F hFm hLaw Wr hEq
    canonicalReflectedDriverVector canonicalReflectedLowerRow hLower
  have hAllPhysical : ∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ interlacingLiveSet weak I I :=
    ae_all_time_mem_locallyClosed_of_windows TQ Wr F hEq hDist
      ((interlacingLiveSet_isLocallyClosed (isClosed_greaterYInterlacing (n+1))
        R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed).preimage continuous_fst) hPhysicalQ
  have hInit : Pj.map (liveCarrierPath z₀ Z 0) = Λ h x := by
    have he : liveCarrierPath z₀ Z 0 = fun ω : Ξ => ω.1.pair := by
      funext ω
      apply Subtype.ext
      have hPair : Z 0 ω = ω.1.pair.val :=
        (C.initial ω).trans (Prod.ext ω.1.upper_eq.symm rfl)
      exact (liveCarrierPath_coe_of_mem z₀ Z 0 ω (by
        rw [Real.toNNReal_zero,hPair]
        exact ω.1.pair.property)).trans (by simpa only [Real.toNNReal_zero] using hPair)
    rw [he]
    exact hStart.2.map_eq
  have hInitial : Pj.map (liveCarrierPath z₀ Z 0) = (Λ h) ∘ₘ Measure.dirac x := by
    rwa [Measure.dirac_bind (Λ h).measurable]
  have hInter (t : ℝ≥0) := actualGreaterYNormalizedIntertwining
    F₀ G₀ R hNull hc hk hv hL hU rate h hh hPosFin hEigen hH t
  let _ : IsMarkovKernel (Λ h) := (hInter 0).1
  have hSupport (a : Upper) : ∀ᵐ z ∂Λ h a, physicalUpperProjection x z = a :=
    ae_normalizedPhysicalWeightedFibreKernel_projection R.isOpen (isClosed_greaterYInterlacing (n+1))
      hSpeed hSpeedFin hfm x a
  have hUpper := actualGreaterYUpperDoob_semigroup F₀ G₀ R hNull hc hk hv hL hU rate h hh hEigen hH
  have hLowerSemi := actualFellerKMDoobKernel_semigroup G₀ R.dual hNull hc kD η h hh hPosFin
    hη hη₀ hηAdd hEigen
  have hKV (t : ℝ≥0) := (actualGreaterYLowerDoob_projection
    F₀ G₀ R hNull hc hk hv hL hU rate h hh hPosFin hEigen t).2.2
  have hReadout : HasCanonicalGreaterYInteriorCouplingLaws ν z₀ x (Λ h) (Qh rate h) (Kh rate h) (Kyh rate h) :=
    hasCanonicalGreaterYInteriorCouplingLaws_of_horizons x R.isOpen z₀ Q hK₀ hKAdd C h hh hPosFin
      η hη₀ hη hηAdd hPairEigen (Λ h) hSupport hInit (Kh rate h) (Kyh rate h)
      hUpper hLowerSemi (fun d => (hInter d).2.2.2) hKV hStrictFixed ν F hFm hLaw hEq
  have hTau (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} :=
    ℱj.le t _ (C.lifetime_isStoppingTime.measurableSet_gt t)
  have hAdapt (t : ℝ≥0) : Measurable[ℱj t] (liveCarrierPath z₀ Z t) :=
    @liveCarrierPath_measurable_at Ξ _ (ℱj t) _ _ hS z₀ Z t (C.adapted t).measurable
  let Xobs (j : ℕ) (t : ℝ≥0) (ω : Ξ) :=
    physicalUpperProjection x (liveCarrierPath z₀ Z (min t (j : ℝ≥0) : ℝ≥0) ω)
  have hXlaw (j : ℕ) := markovFunctions_randomKilledDoob_at_horizon Pj z₀ Z τ ℱj hTau hAdapt
    Q hK₀ hKAdd hf hfm (fun z => hPosFin (liveYProjection z)) η hη₀ hη hηAdd hPairEigen
    (C.killed z₀) C.lifetime_pos (Kh rate h) hUpper.2.1 hUpper.1 hUpper.2.2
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
  let Λ₀ := physicalWeightedFibreKernel R.isOpen (isClosed_greaterYInterlacing (n+1)) speed
  let _ : IsSFiniteKernel Λ₀ :=
    physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_greaterYInterlacing (n+1)) hSpeedFin
  have hHm : Measurable (H h) := measurable_kernelNormalizer Λ₀ hfm
  have hHEigen := actualGreaterYNormalizer_eigen F₀ G₀ R hNull hc hk hv hL hU rate h hh hEigen
  have hStrict := ae_canonical_upperStrict_of_actualFellerKMDoob_horizons F₀ R hNull hc hk μ P
    (D ∘ Sum.inl) (fun i => hD (.inl i)) (fun i => hDm (.inl i))
    (hDi.precomp Sum.inl_injective) x (H h) hHm hH η hη₀ hη hηAdd hHEigen ν TQ F hFm hLaw
    Wr hEq raw Xobs hXphysical (fun j => (hXlaw j).2.1) (fun j => by
      obtain ⟨hX,hMarkovX⟩ := (hXlaw j).2.2
      exact ⟨_,hX,fun _ _ => rfl,hMarkovX⟩)
  exact ⟨ν,hν,z₀,hSDER,hVInd,hDInd,hYInd,
    by filter_upwards [hAllPhysical,hStrict] with f hp hs t; exact ⟨hp t,hs t⟩,hReadout⟩


end ScalarStartLaw
end InterlacingDiffusions.Stochastic
