module

public import InterlacingDiffusions.Stochastic.RandomInitialUnequalProductBasis
public import InterlacingDiffusions.Stochastic.RandomInitialDriverTilt
public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltConsistency
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerYDoob
public import InterlacingDiffusions.Stochastic.ReflectedCouplingPathLaw
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalObservations
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalSDER
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalJointLaw

/-! Joint reflected Doob laws from arbitrary starts in a strict unequal fibre. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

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
  (D : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hD : ∀ i, IsBrownianReal (D i) P)
  (hDm : ∀ i t, Measurable (D i t))
  (hDi : iIndepFun (fun i ω t => D i t ω) P)

set_option quotPrecheck false
set_option Elab.async false
local notation "Yset" => interiorStrictChamber I (n+1)
local notation "S" => UnequalInitialLive I (n+1)
local notation "pKilled" => actualUnequalFellerBlockKernel (n := n+1) F₀ G₀ R hNull hc hk
local notation "yKilled" => actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

variable (x : interiorStrictChamber I (n+2)) (rate : ℝ)
  (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
local notation "hPair" => h ∘ (liveYProjection : S → Yset)
local notation "η" => fellerDoobEigenvalue rate

open ContinuousPathHorizon
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))

include hD hDi in
set_option maxHeartbeats 1800000 in
/-- An arbitrary initial distribution in a strict fibre gives a continuous joint
reflected Doob law. The law carries the original drivers and two separate pushes
from the reflected equations at each finite horizon. The pre-tilt compact
prefixes witness the same original coordinates and regulators. -/
theorem actualFellerUnequalJointContinuousCoupling_nonregular_BC
    (μ : Measure (StrictUnequalInitialFibre x)) [IsProbabilityMeasure μ]
    (z₀ : S)
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂yKilled t y = η t * h y) :
    let Ξ := InitialProductSpace μ P
    let Pj := (Measure.prod μ P).completion
    let ℱj := initialProductCompleteFiltration μ P (driverVectorNaturalFiltration D hDm)
    let DL := D ∘ Sum.inr
    let ℱL := initialProductCompleteFiltration μ P
      (driverVectorNaturalFiltration DL (fun i => hDm (.inr i)))
    let XB (i : Fin (n+2)) (t : ℝ≥0) (ω : Ξ) := D (.inl i) t ω.2
    letI : IsProbabilityMeasure Pj := completion_probability (Measure.prod μ P)
    ∃ (C : UnequalCouplingBasis Pj ℱj ℱL XB a b x (fun ω => ω.1.val) pKilled)
      (ν : Measure C(ℝ≥0,V)) (F : ∀ m : ℕ, Ξ → ContinuousPathHorizon.Segment V m),
      let B (i : Fin (n+2) ⊕ Fin (n+1)) (t : ℝ≥0) (ω : Ξ) := D i t ω.2
      let W := reflectedPathValues C.observation C.lowerPush C.upperPush XB
      let Q (m : ℕ) := nnrealKilledRandomInitialDoobMeasure Pj z₀
        C.observation C.lifetime hPair η (m : ℝ≥0)
      let Jobs (t : ℝ≥0) (f : C(ℝ≥0,V)) := observationIn z₀ (fun z : V => z.1) (f t)
      ∃ hν : IsProbabilityMeasure ν,
      letI := hν
      letI (d : ℝ≥0) : IsFiniteKernel (pKilled d) :=
        actualUnequalFellerBlockKernel_isFinite F₀ G₀ R hNull hc hk hv hLower hUpper d
      HasCanonicalReflectedSDER ν a b I (InterlacingWallIndices.unequal (n+1)) ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : C(ℝ≥0,V) => (f t).2.2.2 - (f s).2.2.2) inferInstance)
        (canonicalFiltration (E := V) s) ν) ∧
      iIndepFun (fun (i : Fin (n+2)) (f : C(ℝ≥0,V)) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : C(ℝ≥0,V) => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, unequalInterlaces (f t).1.1 (f t).1.2 ∧ StrictMono (f t).1.2) ∧
      (∀ m : ℕ, Measurable[ℱj (m : ℝ≥0)] (F m)) ∧
      (∀ᵐ ω ∂Pj, ∀ m : ℕ, ((m : ℝ≥0) : WithTop ℝ≥0) < C.lifetime ω →
        ∀ t : Iic (m : ℝ≥0), F m ω t = W t ω) ∧
      (∀ m, ν.map (ContinuousPathHorizon.restrict m) = (Q m).map (F m)) ∧
      (∀ m : ℕ, IsProbabilityMeasure (Q m) ∧
        BrownianVectorTilt Pj (Q m) XB (initialDriverInput (D ∘ Sum.inr)) ℱj ∧
        (∀ᵐ ω ∂Q m, ((m : ℝ≥0) : WithTop ℝ≥0) < C.lifetime ω)) ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, (Jobs t f).val = (f t).1) ∧
      ν.map (Jobs 0) = Pj.map (liveCarrierPath z₀ C.observation 0) ∧
      (∃ (M : MarkovTransitionFamily S) (hJ : ∀ t, StronglyMeasurable (Jobs t)),
        (∀ s t, M.kernel s t = hTransform (pKilled (t-s)) (η (t-s)) hPair) ∧
        HasNaturalMarkovProperty ν Jobs hJ M) ∧
      ∃ (hB : ∀ i, IsBrownianReal (B i) Pj)
        (hBa : ∀ i, StronglyAdapted ℱj (B i))
        (hInd : ∀ i s t, s ≤ t →
          Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱj s) Pj),
        Nonempty (TwoLevelInteriorPrefixData Pj ℱj
          (fun i => B (.inl i)) (fun i => hB (.inl i)) (fun i => hBa (.inl i)) (fun i => hInd (.inl i))
          (fun i => B (.inr i)) (fun i => hB (.inr i)) (fun i => hBa (.inr i)) (fun i => hInd (.inr i))
          a b I c (InterlacingWallIndices.unequal (n+1))
          C.observation C.lowerPush C.upperPush C.lifetime) := by
  intro Ξ Pj ℱj DL ℱL XB
  let _ : IsProbabilityMeasure Pj := completion_probability (Measure.prod μ P)
  obtain ⟨C,hB,hBa,hInd,hPrefix⟩ :=
    exists_unequalProductCouplingBasis_nonregular_BC_withPrefixes F₀ G₀ R hNull hc hk P D hD hDm hDi x μ
    hv hLower hUpper Lb Ly K hb hyb hρ hnoise
  let Z := C.observation
  let τ := C.lifetime
  let Q (m : ℕ) := nnrealKilledRandomInitialDoobMeasure Pj z₀ Z τ hPair η (m : ℝ≥0)
  have hCar := interlacingLiveSet_measurableSet (isClosed_unequalInterlacing (n+1))
    R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hτ (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} := by
    have hm := (ℱj.le t _ (C.lifetime_isStoppingTime t)).compl
    simpa only [Set.compl_ofPred, not_le] using hm
  have hAdapt (t : ℝ≥0) : Measurable[ℱj t] (liveCarrierPath z₀ Z t) :=
    @liveCarrierPath_measurable_at Ξ _ (ℱj t) _ _ hCar z₀ Z t (C.adapted t).measurable
  let _ (d : ℝ≥0) : IsFiniteKernel (pKilled d) :=
    actualUnequalFellerBlockKernel_isFinite F₀ G₀ R hNull hc hk hv hLower hUpper d
  have hKZero : pKilled 0 = Kernel.id := by
    unfold actualUnequalFellerBlockKernel
    exact actualFellerBlockKernel_zero F₀ G₀ R hNull hc hk _ _ _
  have hPairEigen (d : ℝ≥0) (z : S) : ∫⁻ z', hPair z' ∂pKilled d z = η d * hPair z :=
    eigen_comp_projection measurable_liveYProjection (pKilled d) (yKilled d)
      (actualUnequalFellerBlockKernel_project_y F₀ G₀ R hNull hc hk hv hLower hUpper d) hh (hEigen d) z
  have hCoherent (s T : ℝ≥0) (hs : s ≤ T) (A : Set Ξ) (hA : MeasurableSet[ℱj s] A) :=
    nnrealKilledRandomInitialDoobMeasure_consistent Pj z₀ Z τ ℱj hτ hAdapt pKilled
      hPair (hh.comp measurable_liveYProjection) (fun z => hPosFin (liveYProjection z))
      η (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_add rate) hPairEigen (C.killed z₀)
      s T hs A hA
  have hProb (m : ℕ) : IsProbabilityMeasure (Q m) :=
    (nnrealKilledRandomInitialDoobMeasure_joint_natural_markov Pj z₀ Z τ ℱj hτ hAdapt
      pKilled hKZero C.kernel_add hPair (hh.comp measurable_liveYProjection)
      (fun z => hPosFin (liveYProjection z)) η (fellerDoobEigenvalue_zero rate)
      (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_add rate)
      hPairEigen (C.killed z₀) C.lifetime_pos (m : ℝ≥0)).1
  let _ (m : ℕ) : IsProbabilityMeasure (Q m) := hProb m
  have tilt (m : ℕ) := initialProductComplete_driverTilt_randomInitialKilledDoob μ P D hD hDm hDi
    R.isOpen z₀ Z (fun t ω => (Z t ω).2) τ C.lowerLifetime
    C.lower_adapted C.lowerLifetime_isStoppingTime C.lifetime_eq_lower C.lifetime_pos C.live
    (Eventually.of_forall fun _ _ _ => rfl) h hh η (m : ℝ≥0) (hProb m)
  have hXInd (m : ℕ) := (tilt m).iIndepFun_paths
    (initialProductComplete_iIndepFun_paths μ P (D ∘ Sum.inl)
      (fun i => hDm (.inl i)) (hDi.precomp Sum.inl_injective))
  have hIndY (m : ℕ) := (tilt m).indep_autonomous_path (fun t ω => (Z t ω).2)
    (fun t => (C.lower_adapted t).measurable)
    (initialProductComplete_driverFiltration_le_input μ P DL (fun i => hDm (.inr i)))
  have hAlive (m : ℕ) : ∀ᵐ ω ∂Q m, ((m : ℝ≥0) : WithTop ℝ≥0) < τ ω := by
    exact (ae_survives_under_nnrealKilledRandomInitialDoobMeasure Pj z₀ Z τ hPair η (m : ℝ≥0) (hτ m)).mono
      fun _ hs => hs _ le_rfl
  have hReflected (m : ℕ) :=
    C.reflected (Q m) (tilt m).brownian (tilt m).adapted (tilt m).coordinate_increment_indep
      (tilt m).absolutelyContinuous (m : ℝ≥0) (hAlive m)
  have hAC (m : ℕ) : Q m ≪ Pj := (tilt m).absolutelyContinuous
  have hNullJ (N : Set Ξ) (_ : MeasurableSet N) (hN : Pj N = 0) : MeasurableSet[ℱj 0] N :=
    initialProductCompleteFiltration_null_initial μ P _ N hN
  have hBc (i : Fin (n+2)) : ∀ᵐ ω ∂Pj, Continuous (fun t => XB i t ω) :=
    ((initialProductComplete_brownian μ P (driverVectorNaturalFiltration D hDm)
      (D (.inl i)) (hD (.inl i)) (driverVectorNaturalFiltration_adapted D hDm (.inl i))).1).cont
  obtain ⟨ν,F,hν,hF,hFPath,hLaw⟩ := exists_reflectedPathMeasure_of_coherent_horizons Pj ℱj Z
    C.lowerPush C.upperPush XB τ C.lifetime_isStoppingTime hNullJ C.adapted
    C.lowerPush_adapted C.upperPush_adapted (tilt 0).adapted C.continuous_live
    C.regulator_continuous_live hBc Q hAC hAlive
    (fun m l hml => hCoherent m l (Nat.cast_le.mpr hml))
  let _ : IsProbabilityMeasure ν := hν
  let W := reflectedPathValues Z C.lowerPush C.upperPush XB
  have hFm (m : ℕ) : Measurable (F m) := (hF m).mono (ℱj.le _) le_rfl
  have hEq (m : ℕ) : ∀ᵐ ω ∂Q m, ∀ t : Iic (m : ℝ≥0), F m ω t = W t ω := by
    filter_upwards [(hAC m).ae_le hFPath, hAlive m] with ω he hl t
    exact he m hl t
  have hInside (m : ℕ) : ∀ᵐ ω ∂Q m, ∀ t ≤ (m : ℝ≥0), ∀ i, (Z t ω).1 i ∈ I := by
    filter_upwards [(hAC m).ae_le C.live, hAlive m] with ω hl ha t ht i
    exact (hl t ((WithTop.coe_le_coe.mpr ht).trans_lt ha)).2.2.1 i
  choose Rf hLf hUf using hReflected
  have hSDER := hasCanonicalReflectedSDER_of_horizons R (InterlacingWallIndices.unequal (n+1))
    ν Q F hFm hLaw Z C.lowerPush C.upperPush XB hEq C.adapted C.lowerPush_adapted
    C.upperPush_adapted (tilt 0).adapted (fun m => (tilt m).brownian)
    (fun m => (tilt m).coordinate_increment_indep) Rf (fun m => ⟨hLf m,hUf m⟩) hInside
  have hBB := iIndepFun_components_of_horizon_laws ν Q F hFm hLaw W hEq canonicalReflectedDriver hXInd
  have hBY := indepFun_components_of_horizon_laws ν Q F hFm hLaw W hEq
    canonicalReflectedDriverVector canonicalReflectedLowerRow hIndY
  have hDist (m : ℕ) : IdentDistrib (F m) (ContinuousPathHorizon.restrict m) (Q m) ν :=
    ⟨(hFm m).aemeasurable, (measurable_restrict m).aemeasurable, (hLaw m).symm⟩
  have hVInd := vector_increment_indep_canonicalFiltration_of_windows Q W F hEq hDist
    canonicalReflectedDriverVector ℱj
    (reflectedPathValues_adapted C.adapted C.lowerPush_adapted C.upperPush_adapted (tilt 0).adapted)
    (fun m => (tilt m).vector_increment_indep)
  obtain ⟨hJPhys,hInitJ,hMJ⟩ := canonicalJointDoobMarkov_of_horizons
    (interlacingLiveSet_isLocallyClosed (isClosed_unequalInterlacing (n+1))
      R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed)
    z₀ (fun z : V => z.1) continuous_fst Pj ℱj W Z (fun _ _ => rfl) τ
    C.lifetime_isStoppingTime C.adapted C.live pKilled hKZero C.kernel_add hPair
    (hh.comp measurable_liveYProjection) (fun z => hPosFin (liveYProjection z)) η
    (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_pos_finite rate)
    (fellerDoobEigenvalue_add rate) hPairEigen (C.killed z₀) C.lifetime_pos Q (fun _ => rfl)
    ν F hFm hLaw hEq
  have hLivePath : ∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ interlacingLiveSet (unequalInitialWeak (n+1)) I I := by
    filter_upwards [hJPhys] with f hf t
    exact hf t ▸ (observationIn z₀ (fun z : V => z.1) (f t)).property
  have hInterlacing : ∀ᵐ f ∂ν, ∀ t : ℝ≥0, unequalInterlaces (f t).1.1 (f t).1.2 ∧ StrictMono (f t).1.2 :=
    hLivePath.mono fun _ hf t => ⟨(hf t).1,(hf t).2.1⟩
  exact ⟨C,ν,F,hν,hSDER,hVInd,hBB,hBY,hInterlacing,hF,hFPath,hLaw,(fun m => ⟨hProb m,tilt m,hAlive m⟩),hJPhys,hInitJ,hMJ,hB,hBa,hInd,hPrefix⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
