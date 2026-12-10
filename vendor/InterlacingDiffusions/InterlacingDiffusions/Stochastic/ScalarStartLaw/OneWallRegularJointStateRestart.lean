module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobFiniteHorizons
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobSourceReference
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPathMixture
public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalCouplingLaw
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalJointLaw

/-! Deterministic strict joint restarts for an unequal pair at one regular wall. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw ContinuousPathHorizon

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω - B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion I isLower wall} {E₀ : ScalarInteriorExhaustion I c}
  (X₀ : OneWallLifetimeKernelFamily a b W hB₀ ℱ₀ hB₀a hind₀)
  (Y₀ : LifetimeScalarKernelFamily a (fun r => deriv a r-b r) E₀ hB₀ ℱ₀ hB₀a hind₀)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
    else scalarFellerLowerSigma a b I c k q₀.val = ⊤)
  {n : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
  (B : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hB : ∀ i, IsBrownianReal (B i) P) (hBm : ∀ i t, Measurable (B i t))
  (hBi : iIndepFun (fun i ω t => B i t ω) P)
  (x : interiorStrictChamber I (n+2)) (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞)

local notation "Y" => interiorStrictChamber I (n+1)
local notation "Xi" => interiorStrictChamber I (n+2)
local notation "Live" => interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I
local notation "hf" => (h ∘ (liveYProjection : Live → Y))
local notation "η" => fellerDoobEigenvalue rate
local notation "Kdual" => actualFellerKMKernel (n := n+1) Y₀ R.dual hNull₀ hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "K" => actualOneWallUnequalSemigroupKernel (n := n)
  X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise u v

local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))
local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "XA" => Fin (n+2) → ℝ
local notation "Qh" => X₀.actualOneWallUnequalYDoobKernel (n := n) Y₀ R D hNull₀ hc hk
  L hb hρ hNoise q₀ u v huv hSigma
include hB hBm hBi q₀ huv hSigma in
/-- A strict deterministic joint pair has a continuous path law of the
original positions, both separate regulators and the original drivers.
The path law is stitched from the actual killed lower-only tilts and
its joint finite-dimensional laws are the literal Doob block rows.
The original basis also supplies the joint equations, with the same
two pushes, up to every admissible compact interior chart exit. -/
theorem exists_actualOneWallUnequalJointStartFullLaw
    (y : StrictUnequalInitialFibre x) (z₀ : Live)
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η t * h y) :
    let z := regularStrictFibrePair (wall := wall) x R.ordConnected y
    let μ : Measure (StrictUnequalInitialFibre x) := Measure.dirac y
    let Pj := (Measure.prod μ P).completion
    let Ξ := InitialProductSpace μ P
    let ℱj := initialProductCompleteFiltration μ P (driverVectorNaturalFiltration B hBm)
    let BL := B ∘ Sum.inr
    let ℱL := initialProductCompleteFiltration μ P (driverVectorNaturalFiltration BL (fun i => hBm (.inr i)))
    let XB (i : Fin (n+2)) (t : ℝ≥0) (ω : Ξ) := B (.inl i) t ω.2
    letI : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
    letI : IsProbabilityMeasure Pj := completion_probability (μ.prod P)
    ∃ (C : RegularUnequalCouplingBasis Pj ℱj ℱL XB a b isLower wall x (fun ω => ω.1.val) K)
      (ν : Measure C(ℝ≥0,V)) (F : ∀ m : ℕ, Ξ → Segment V m) (hν : IsProbabilityMeasure ν),
      letI := hν
      let Jobs (t : ℝ≥0) (p : C(ℝ≥0,V)) := observationIn z₀ (fun q : V => q.1) (p t)
      let Q (t : ℝ≥0) := nnrealKilledRandomInitialDoobMeasure Pj z₀ C.observation C.lifetime hf η t
      let Wref := reflectedPathValues C.observation C.lowerPush C.upperPush XB
      let Borig (i : Fin (n+2) ⊕ Fin (n+1)) (t : ℝ≥0) (ω : Ξ) := B i t ω.2
      HasCanonicalOneWallReflectedSDER ν a b I w isLower wall ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : C(ℝ≥0,V) =>
          canonicalReflectedDriverVector (f t) - canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) ν) ∧
      iIndepFun (fun i (f : C(ℝ≥0,V)) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : C(ℝ≥0,V) => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ p ∂ν, ∀ t : ℝ≥0, (p t).1 ∈ Live) ∧
      (∀ᵐ p ∂ν, (p 0).1 = z.val) ∧
      (∀ m : ℕ, Measurable[ℱj (m : ℝ≥0)] (F m)) ∧
      (∀ᵐ ω ∂Pj, ∀ m : ℕ, ((m : ℝ≥0) : WithTop ℝ≥0) < C.lifetime ω →
        ∀ t : Iic (m : ℝ≥0), F m ω t = Wref t ω) ∧
      (∀ m, ν.map (ContinuousPathHorizon.restrict m) = (Q m).map (F m)) ∧
      (∀ (t : ℝ≥0), IsProbabilityMeasure (Q t) ∧
        BrownianVectorTilt Pj (Q t) XB (initialDriverInput BL) ℱj ∧
        (∀ᵐ ω ∂Q t, (t : WithTop ℝ≥0) < C.lifetime ω)) ∧
      (∀ᵐ ω ∂Pj, C.observation 0 ω = z.val) ∧
      (∀ᵐ ω ∂Pj, liveCarrierPath z₀ C.observation 0 ω = z) ∧
      (∀ t : ℝ≥0, Q t = Pj.withDensity ({ω | (t : WithTop ℝ≥0) < C.lifetime ω}.indicator
        fun ω => ((η t)⁻¹ / hf z) * hf (liveCarrierPath z₀ C.observation t ω))) ∧
      (∃ M : MarkovTransitionFamily Live,
        (∀ s t, M.kernel s t = Qh (t-s) (η (t-s)) h) ∧
        HasMarkovFiniteDimensionalLaws ν Jobs (Measure.dirac z) M) ∧
      ∃ (hBorig : ∀ i, IsBrownianReal (Borig i) Pj)
        (hBorigA : ∀ i, StronglyAdapted ℱj (Borig i))
        (hBorigInd : ∀ i s t, s ≤ t →
          Indep (MeasurableSpace.comap (fun ω => Borig i t ω-Borig i s ω) inferInstance) (ℱj s) Pj)
        (κ : ℕ → Ξ → ℝ≥0), ∀ {l u : ℝ}, Icc l u ⊆ I → (∀ i, x.val i ∈ Ioo l u) →
          ∀ {T : ℝ≥0}, 0 < T → Nonempty (TwoLevelInteriorChartPrefixData Pj ℱj Borig
            hBorig hBorigA hBorigInd a b w C.observation C.lowerPush C.upperPush κ C.lifetime l u T) := by
  intro z μ Pj Ξ ℱj BL ℱL XB
  let : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  let : IsProbabilityMeasure Pj := completion_probability (Measure.prod μ P)
  obtain ⟨C,hBorig,hBorigA,hBorigInd,κ,hCharts⟩ :=
    exists_regularUnequalProductCouplingBasis_withInteriorCharts X₀ Y₀ R D hNull₀ hc hk
      L hb hρ hNoise q₀ u v huv hSigma P B hB hBm hBi x μ Ly hyb
  let Z := C.observation
  let τ := C.lifetime
  let Q (T : ℝ≥0) := nnrealKilledRandomInitialDoobMeasure Pj z₀ Z τ hf η T
  have hτ (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} :=
    measurableSet_lt measurable_const C.lifetime_isStoppingTime.measurable'
  have hCar : MeasurableSet (Live : Set ((Fin (n+2) → ℝ) × (Fin (n+1) → ℝ))) :=
    OneWallLifetimeKernelFamily.measurableSet_oneWallBlockLiveCarrier (wall := wall)
      (unequalInitialWeak (n+1)) R.isOpen (isClosed_unequalInterlacing (n+1))
  have hAdapt (t : ℝ≥0) : Measurable[ℱj t] (liveCarrierPath z₀ Z t) :=
    @liveCarrierPath_measurable_at Ξ _ (ℱj t) _ _ hCar z₀ Z t (C.adapted t).measurable
  let _ (t : ℝ≥0) : IsFiniteKernel (K t) :=
    X₀.actualOneWallUnequalSemigroupKernel_isFinite Y₀ R D hNull₀ hc hk L hb hρ hNoise q₀ u v huv hSigma t
  have hPairEigen (t : ℝ≥0) (z : Live) : ∫⁻ z', hf z' ∂K t z = η t * hf z :=
    eigen_comp_projection measurable_liveYProjection (K t) (Kdual t)
      (X₀.actualOneWallUnequalSemigroupKernel_project_y Y₀ R D hNull₀ hc hk L hb hρ hNoise
        u v q₀ huv hSigma t) hh (hEigen t) z
  have hK₀ := actualOneWallUnequalSemigroupKernel_zero (n := n) X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise u v
  have hKadd := actualOneWallUnequalSemigroupKernel_add (n := n) X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
    q₀ u v huv hSigma
  have hHm : Measurable hf := hh.comp measurable_liveYProjection
  have hHf (z : Live) : 0 < hf z ∧ hf z < ∞ := hPosFin _
  have hCoherent := nnrealKilledRandomInitialDoobMeasure_consistent Pj z₀ Z τ ℱj hτ hAdapt
    K hf hHm hHf η (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_add rate)
    hPairEigen (C.killed z₀)
  have horizonData (T : ℝ≥0) :
      ∃ (hP : IsProbabilityMeasure (Q T))
        (tilt : BrownianVectorTilt Pj (Q T) XB (initialDriverInput BL) ℱj),
        letI := hP
        (∀ᵐ ω ∂Q T, (T : WithTop ℝ≥0) < τ ω) ∧
        iIndepFun (fun i ω t => XB i t ω) (Q T) ∧
        IndepFun (fun ω t i => XB i t ω) (fun ω t => (Z t ω).2) (Q T) ∧
        ∃ A : ReflectedContactHorizon (Q T) tilt.brownian ℱj tilt.adapted
          tilt.coordinate_increment_indep a b
          (oneWallLowerContactGap w isLower wall) (oneWallUpperContactGap w isLower wall) Z T,
          A.lowerPush = C.lowerPush ∧ A.upperPush = C.upperPush := by
    have hProb : IsProbabilityMeasure (Q T) :=
      (nnrealKilledRandomInitialDoobMeasure_finite_laws Pj z₀ Z τ ℱj hτ hAdapt K hK₀ hKadd
        hf hHm hHf η (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_pos_finite rate)
        (fellerDoobEigenvalue_add rate) hPairEigen (C.killed z₀) C.lifetime_pos T).1
    let _ : IsProbabilityMeasure (Q T) := hProb
    have hTilt := initialProductComplete_driverTilt_randomInitialKilledDoob μ P B hB hBm hBi
      R.isOpen z₀ Z (fun t ω => (Z t ω).2) τ C.lowerLifetime
      C.lower_adapted C.lowerLifetime_isStoppingTime C.lifetime_eq_lower C.lifetime_pos C.live
      (Eventually.of_forall fun _ _ _ => rfl) h hh η T hProb
    have hUpperIndependent := hTilt.iIndepFun_paths
      (initialProductComplete_iIndepFun_paths μ P (B ∘ Sum.inl)
        (fun i => hBm (.inl i)) (hBi.precomp Sum.inl_injective))
    have hLowerIndependent := hTilt.indep_autonomous_path (fun t ω => (Z t ω).2)
      (fun t => (C.lower_adapted t).measurable)
      (initialProductComplete_driverFiltration_le_input μ P BL (fun i => hBm (.inr i)))
    have hSurv : ∀ᵐ ω ∂Q T, (T : WithTop ℝ≥0) < τ ω :=
      (ae_survives_under_nnrealKilledRandomInitialDoobMeasure Pj z₀ Z τ hf η T (hτ T)).mono
        fun _ h => h T le_rfl
    exact ⟨hProb,hTilt,hSurv,hUpperIndependent,hLowerIndependent,
      C.reflected (Q T) hTilt.brownian hTilt.adapted hTilt.coordinate_increment_indep
        hTilt.absolutelyContinuous T hSurv⟩

  have data (j : ℕ) := horizonData (j : ℝ≥0)
  choose hProb tilt hSurv hDrivers hLower A hPush using data
  let _ (j : ℕ) : IsProbabilityMeasure (Q j) := hProb j
  have hAC (j : ℕ) : Q j ≪ Pj := (tilt j).absolutelyContinuous
  have hNullJ (N : Set Ξ) (_ : MeasurableSet N) (hN : Pj N = 0) : MeasurableSet[ℱj 0] N :=
    initialProductCompleteFiltration_null_initial μ P _ N hN
  have hBc (i : Fin (n+2)) : ∀ᵐ ω ∂Pj, Continuous (fun t => XB i t ω) :=
    ((initialProductComplete_brownian μ P (driverVectorNaturalFiltration B hBm)
      (B (.inl i)) (hB (.inl i)) (driverVectorNaturalFiltration_adapted B hBm (.inl i))).1).cont
  have hSide (r : ℝ) (hr : r ∈ I) := W.strict_side_of_mem R.ordConnected D.endpoint_outside hr
  have hPhysical : IsLocallyClosed (insert wall I) := isLocallyClosed_oneWall_physicalSpace W hSide
  have hCarrier : IsLocallyClosed (Live : Set (XA × (Fin (n+1) → ℝ))) :=
    interlacingLiveSet_isLocallyClosed (isClosed_unequalInterlacing (n+1)) hPhysical R.isOpen.isLocallyClosed
  have hX (j : ℕ) : ∀ᵐ ω ∂Q j, ∀ t ≤ (j : ℝ≥0), ∀ i, (Z t ω).1 i ∈ insert wall I := by
    filter_upwards [(hAC j).ae_le C.live,hSurv j] with ω hL hs t ht
    exact (hL t ((WithTop.coe_le_coe.mpr ht).trans_lt hs)).2.2.1
  obtain ⟨ν,F,hν,hSDER,hVInd,hDInd,hYInd,hF,hWindow,hLaw⟩ :=
    exists_oneWallCanonicalReflectedLaw_of_horizons R w D hPhysical Pj ℱj Z
      C.lowerPush C.upperPush XB τ C.lifetime_isStoppingTime hNullJ C.adapted
      C.lowerPush_adapted C.upperPush_adapted (tilt 0).adapted C.continuous_live
      C.regulator_continuous_live hBc (fun j : ℕ => Q j) hAC hSurv
      (fun m j hj => hCoherent m j (Nat.cast_le.mpr hj))
      (fun j => (tilt j).brownian) (fun j => (tilt j).coordinate_increment_indep)
      (fun j => (tilt j).vector_increment_indep) hDrivers hLower A
      (fun j => ⟨(hPush j).1,(hPush j).2⟩) hX
  let _ : IsProbabilityMeasure ν := hν
  let Wref := reflectedPathValues Z C.lowerPush C.upperPush XB
  have hFm (j : ℕ) : Measurable (F j) := (hF j).mono (ℱj.le _) le_rfl
  have hEq (j : ℕ) : ∀ᵐ ω ∂Q j, ∀ t : Iic (j : ℝ≥0), F j ω t = Wref t ω := by
    filter_upwards [(hAC j).ae_le hWindow,hSurv j] with ω hw hs t
    exact hw j hs t
  obtain ⟨hState,hInit,M,hJ,hM,hNatural⟩ := canonicalJointDoobMarkov_of_horizons
    hCarrier z₀ (fun z : V => z.1) continuous_fst Pj ℱj Wref Z (fun _ _ => rfl) τ
    C.lifetime_isStoppingTime C.adapted C.live K hK₀ hKadd hf (hh.comp measurable_liveYProjection)
    (fun z => hPosFin (liveYProjection z)) η
    (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_pos_finite rate)
    (fellerDoobEigenvalue_add rate) hPairEigen (C.killed z₀) C.lifetime_pos (fun j : ℕ => Q j) (fun _ => rfl)
    ν F hFm hLaw hEq
  let Jobs (t : ℝ≥0) (p : C(ℝ≥0,V)) := observationIn z₀ (fun q : V => q.1) (p t)
  have hDirac : ∀ᵐ p ∂μ, p = y := by simp [μ,ae_dirac_eq]
  have hFactor := initialProductCompleteFiltration_initial_hasLaw μ P
  have hSample : ∀ᵐ ω : Ξ ∂Pj, ω.1 = y :=
    ae_of_ae_map hFactor.aemeasurable (hFactor.map_eq.symm ▸ hDirac)
  have hRawInit : ∀ᵐ ω ∂Pj, Z 0 ω = z.val :=
    hSample.mono fun ω hω => by
      change C.observation 0 ω = z.val
      rw [C.initial ω,hω]
      rfl
  have hCarrierInit : ∀ᵐ ω ∂Pj, liveCarrierPath z₀ Z 0 ω = z := by
    filter_upwards [hRawInit] with ω hω
    have hMem : Z (0 : ℝ).toNNReal ω ∈ Live := by
      rw [Real.toNNReal_zero,hω]
      exact z.property
    apply Subtype.ext
    rw [liveCarrierPath_coe_of_mem _ _ _ _ hMem,Real.toNNReal_zero,hω]
  have hZzero : Pj.map (liveCarrierPath z₀ Z 0) = Measure.dirac z := by
    rw [Measure.map_congr hCarrierInit,Measure.map_const]
    simp
  have hνzero : ν.map (Jobs 0) = Measure.dirac z := hInit.trans hZzero
  have hFDD := markovFDD_of_natural_markov ν Jobs hJ M hNatural
  rw [hνzero] at hFDD
  have hLive : ∀ᵐ f ∂ν, ∀ t, (f t).1 ∈ Live :=
    hState.mono fun f hs t => hs t ▸ (Jobs t f).property
  have hAtZero : ∀ᵐ p ∂ν, (p 0).1 = z.val := by
    have hz : ∀ᵐ q ∂(Measure.dirac z : Measure Live), q = z := by simp [ae_dirac_eq]
    filter_upwards [ae_of_ae_map (hJ 0).aemeasurable (hνzero.symm ▸ hz),hState] with p hp hs
    exact (hs 0).symm.trans (congrArg Subtype.val hp)
  have hDensity (t : ℝ≥0) :
      Q t = Pj.withDensity ({ω | (t : WithTop ℝ≥0) < τ ω}.indicator fun ω =>
        ((η t)⁻¹ / hf z) * hf (liveCarrierPath z₀ Z t ω)) := by
    unfold Q nnrealKilledRandomInitialDoobMeasure
    apply withDensity_congr_ae
    filter_upwards [hCarrierInit] with ω hω
    by_cases hs : ω ∈ {ω | (t : WithTop ℝ≥0) < τ ω}
    · simp only [indicator_of_mem hs,hω]
    · simp only [indicator_of_notMem hs]
  refine ⟨C,ν,F,hν,hSDER,hVInd,hDInd,hYInd,hLive,hAtZero,hF,hWindow,hLaw,?_,
    hRawInit,hCarrierInit,hDensity,⟨M,fun s t => hM s t,hFDD⟩,hBorig,hBorigA,hBorigInd,κ,hCharts⟩
  intro t
  obtain ⟨hP,tilt,hS,_,_,_⟩ := horizonData t
  exact ⟨hP,tilt,hS⟩

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
