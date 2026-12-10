module

public import InterlacingDiffusions.Stochastic.GreaterYRandomCouplingBasis
public import InterlacingDiffusions.Stochastic.RandomInitialLowerMarkov
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPathMixture

/-! Specialize the actual reflected basis to the independent initial
product and the split vector Brownian filtration. -/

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
  (D : (Fin (n+1) ⊕ Fin (n+2)) → ℝ≥0 → Ω → ℝ)
  (hD : ∀ i, IsBrownianReal (D i) P)
  (hDm : ∀ i t, Measurable (D i t))
  (hDi : iIndepFun (fun i ω t => D i t ω) P)
  (x : interiorStrictChamber I (n+1)) (μ : Measure (StrictGreaterYInitialFibre x))
  [IsProbabilityMeasure μ]

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 3800000
local notation "Upper" => interiorStrictChamber I (n+1)
local notation "Lower" => interiorStrictChamber I (n+2)
local notation "weak" => {z : (Fin (n+1) → ℝ) × (Fin (n+2) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak I I
local notation "Ξ" => InitialProductSpace μ P
local notation "Pj" => (Measure.prod μ P).completion
local notation "ℱj" => initialProductCompleteFiltration μ P (driverVectorNaturalFiltration D hDm)
local notation "ℱl" => initialProductCompleteFiltration μ P
  (driverVectorNaturalFiltration (D ∘ Sum.inr) (fun i => hDm (.inr i)))
local notation "pKilled" => actualGreaterYFellerBlockKernel (n := n+1) F₀ G₀ R hNull hc hk

include hD hDi in
/-- The generic normalized-fibre initial construction uses the same joint
and lower filtrations as the independent-input Doob driver theorem. -/
theorem exists_greaterYProductFixedTimeKernelBasis
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperN a b I c k v = ⊤)
    (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|) :
    let _ : IsProbabilityMeasure Pj := completion_probability (Measure.prod μ P)
    ∃ C : ReflectedFixedTimeKernelBasis Pj ℱj ℱl
      (fun i t (ω : Ξ) => D (.inl i) t ω.2) a b greaterYLowerContactGap greaterYUpperContactGap
      x.val (fun ω => ω.1.lowerState) pKilled,
      (∀ᵐ ω ∂Pj, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.lifetime ω →
        C.observation t ω ∈ Live) ∧
      (∀ t : ℝ≥0, ∀ᵐ ω ∂Pj, (t : WithTop ℝ≥0) < C.lifetime ω →
        (C.observation t ω).1 ∈ Upper) := by
  let _ : IsProbabilityMeasure Pj := completion_probability (Measure.prod μ P)
  let B (i : Fin (n+1) ⊕ Fin (n+2)) (t : ℝ≥0) (ω : Ξ) := D i t ω.2
  let DL := D ∘ Sum.inr
  let hDLm : ∀ i t, Measurable (DL i t) := fun i => hDm (.inr i)
  have hLe : ℱl ≤ ℱj := initialProductComplete_driverFiltration_precomp_le μ P D hDm Sum.inr
  obtain ⟨hB,hBa,hInd,hCross,hJoint⟩ := initialProductComplete_driverVector_contract μ P D hD hDm hDi
  obtain ⟨_,hLBa,hLInd,_,_⟩ := initialProductComplete_driverVector_contract μ P DL
    (fun i => hD (.inr i)) hDLm (hDi.precomp Sum.inr_injective)
  have hNullJ (N : Set Ξ) (hN : Pj N = 0) : MeasurableSet[ℱj 0] N :=
    initialProductCompleteFiltration_null_initial μ P _ N hN
  have hNullL (N : Set Ξ) (hN : Pj N = 0) : MeasurableSet[ℱl 0] N :=
    initialProductCompleteFiltration_null_initial μ P _ N hN
  have hPathInd (i : Fin (n+1)) (j : Fin (n+2)) :
      IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) Pj := by
    have hs := initialProductComplete_indepFun_snd_initial_snd μ P
      (fun ω t => D (.inl i) t ω) (fun ω t => D (.inr j) t ω)
      (Measurable.of_eval (hDm (.inl i))) (Measurable.of_eval (hDm (.inr j)))
      (hDi.indepFun (show Sum.inl i ≠ Sum.inr j from Sum.inl_ne_inr))
    exact hs.comp measurable_id measurable_snd
  exact exists_greaterYRandomFixedTimeKernelBasis F₀ G₀ R hNull hc hk B hB ℱj hBa hInd
    ℱl hLe hLBa hLInd x (fun ω => ω.1) hNullJ hNullL hPathInd hCross hJoint
    (initialProductCompleteFiltration_initial_measurable μ P _) hv hLower hUpper Lb Ly K hb hyb hρ hnoise


local notation "Λ" => actualGreaterYNormalizedLink (n := n) (c := c) (k := k) R
local notation "H" => actualGreaterYNormalizer (n := n) (c := c) (k := k) R
local notation "kd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "Ky" => actualFellerKMKernel (n := n+2) G₀ R.dual hNull hc kd
local notation "Qh" => actualGreaterYJointDoobKernel (n := n) F₀ G₀ R hNull hc hk
local notation "KXh" => fun rate h t =>
  actualFellerKMDoobKernel F₀ R hNull hc hk t (fellerDoobEigenvalue rate t) (H h)
local notation "KYh" => fun rate h t =>
  actualFellerKMDoobKernel G₀ R.dual hNull hc kd t (fellerDoobEigenvalue rate t) h

include hD hDi in
/-- The strict-fibre source construction has coherent normalized horizons,
with its original upper drivers and contact regulators. Its joint and
both marginal positions have the literal Doob finite-dimensional laws. -/
theorem actualGreaterYRandomDoobHorizons
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperN a b I c k v = ⊤)
    (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x' : Upper, 0 < H h x' ∧ H h x' < ∞) :
    let hf (z : ℝ) : actualPhysicalDualSpeed I a b c k z ≠ ∞ := actualPhysicalDualSpeed_ne_top z
    let μf := StrictGreaterYInitialFibre.measure (x := x) R.isOpen hf (h ∘ (liveYProjection : Live → Lower))
    letI : IsProbabilityMeasure μf := (greaterYStrictFibre_product_start P R hc h hh x (hH x)).1
    let Ωj := InitialProductSpace μf P
    let Pjoint := (Measure.prod μf P).completion
    letI : IsProbabilityMeasure Pjoint := completion_probability (Measure.prod μf P)
    let 𝒥 := initialProductCompleteFiltration μf P (driverVectorNaturalFiltration D hDm)
    let DL := D ∘ Sum.inr
    let 𝒢 := initialProductCompleteFiltration μf P
      (driverVectorNaturalFiltration DL (fun i => hDm (.inr i)))
    let XB (i : Fin (n+1)) (t : ℝ≥0) (ω : Ωj) := D (.inl i) t ω.2
    let η := fellerDoobEigenvalue rate
    ∃ (z₀ : Live) (C : ReflectedFixedTimeKernelBasis Pjoint 𝒥 𝒢 XB a b
        greaterYLowerContactGap greaterYUpperContactGap x.val (fun ω => ω.1.lowerState) pKilled),
      let Q (T : ℝ≥0) := nnrealKilledRandomInitialDoobMeasure Pjoint z₀ C.observation C.lifetime
        (h ∘ liveYProjection) η T
      Pjoint.map (liveCarrierPath z₀ C.observation 0) = Λ h x ∧
      (∀ᵐ ω ∂Pjoint, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.lifetime ω → C.observation t ω ∈ Live) ∧
      (∀ t : ℝ≥0, ∀ᵐ ω ∂Pjoint, (t : WithTop ℝ≥0) < C.lifetime ω →
        (C.observation t ω).1 ∈ Upper) ∧
      (∀ s T : ℝ≥0, s ≤ T → ∀ A, MeasurableSet[𝒥 s] A → Q T A = Q s A) ∧
      ∀ T : ℝ≥0,
        let obs (t : ℝ≥0) := liveCarrierPath z₀ C.observation (min t T : ℝ≥0)
        ∃ (hQ : IsProbabilityMeasure (Q T))
          (tilt : BrownianVectorTilt Pjoint (Q T) XB (initialDriverInput DL) 𝒥),
          letI := hQ
          (∀ᵐ ω ∂Q T, (T : WithTop ℝ≥0) < C.lifetime ω) ∧
          iIndepFun (fun i ω t => XB i t ω) (Q T) ∧
          IndepFun (fun ω t i => XB i t ω) (fun ω t => (C.observation t ω).2) (Q T) ∧
          (∃ A : ReflectedContactHorizon (Q T) tilt.brownian 𝒥 tilt.adapted
              tilt.coordinate_increment_indep a b greaterYLowerContactGap greaterYUpperContactGap C.observation T,
            A.lowerPush = C.lowerPush ∧ A.upperPush = C.upperPush) ∧
          (∃ M : MarkovTransitionFamily Live,
            (∀ s t, M.kernel s t = Qh rate h (min t T-min s T)) ∧
            HasMarkovFiniteDimensionalLaws (Q T) obs (Λ h x) M) ∧
          (∃ M : MarkovTransitionFamily Upper,
            (∀ s t, M.kernel s t = KXh rate h (min t T-min s T)) ∧
            HasMarkovFiniteDimensionalLaws (Q T) (fun t => physicalUpperProjection x ∘ obs t)
              (Measure.dirac x) M) ∧
          (∃ M : MarkovTransitionFamily Lower,
            (∀ s t, M.kernel s t = KYh rate h (min t T-min s T)) ∧
            HasMarkovFiniteDimensionalLaws (Q T) (fun t => liveYProjection ∘ obs t)
              ((Λ h x).map liveYProjection) M) := by
  intro hf μf
  let _ : IsProbabilityMeasure μf := (greaterYStrictFibre_product_start P R hc h hh x (hH x)).1
  intro Ωj Pjoint
  let _ : IsProbabilityMeasure Pjoint := completion_probability (Measure.prod μf P)
  intro 𝒥 DL 𝒢 XB η
  obtain ⟨C,hLive,hStrict⟩ := exists_greaterYProductFixedTimeKernelBasis
    F₀ G₀ R hNull hc hk P D hD hDm hDi x μf hv hLower hUpper Lb Ly K hb hyb hρ hnoise
  let z₀ : Live := (Classical.choice (MeasureTheory.nonempty_of_isProbabilityMeasure μf)).pair
  let Z := C.observation
  let τ := C.lifetime
  let weight : Live → ℝ≥0∞ := h ∘ liveYProjection
  have hWeight : Measurable weight := hh.comp measurable_liveYProjection
  have hPos (z : Live) : 0 < weight z ∧ weight z < ∞ := hPosFin _
  let Q (T : ℝ≥0) := nnrealKilledRandomInitialDoobMeasure Pjoint z₀ Z τ weight η T
  have hAtZero : liveCarrierPath z₀ Z 0 = (fun ω : Ωj => ω.1.pair) := by
    funext ω
    apply Subtype.ext
    have hPoint : Z 0 ω = ω.1.pair.val :=
      (C.initial ω).trans (Prod.ext ω.1.upper_eq.symm rfl)
    exact (liveCarrierPath_coe_of_mem z₀ Z 0 ω (by
      rw [Real.toNNReal_zero,hPoint]
      exact ω.1.pair.property)).trans (by simpa only [Real.toNNReal_zero] using hPoint)
  have hInitial : Pjoint.map (liveCarrierPath z₀ Z 0) = Λ h x := by
    rw [hAtZero]
    exact (greaterYStrictFibre_product_start P R hc h hh x (hH x)).2.map_eq
  let _ (t : ℝ≥0) : IsSFiniteKernel (pKilled t) :=
    actualGreaterYFellerBlockKernel_isSFinite F₀ G₀ R hNull hc hk t
  have hCar := interlacingLiveSet_measurableSet (isClosed_greaterYInterlacing (n+1))
    R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hK₀ : pKilled 0 = Kernel.id := actualGreaterYFellerBlockKernel_zero F₀ G₀ R hNull hc hk
  have hKadd := actualGreaterYFellerBlockKernel_add_of_regular (n := n)
    F₀ G₀ R hNull hc hk hv hLower hUpper Lb K hb hρ hnoise
  have hη₀ := fellerDoobEigenvalue_zero rate
  have hη := fellerDoobEigenvalue_pos_finite rate
  have hηAdd := fellerDoobEigenvalue_add rate
  have hProj (t : ℝ≥0) := actualGreaterYFellerBlockKernel_project_y (n := n+1)
    F₀ G₀ R hNull hc hk hv hLower hUpper t
  have hPairEigen (t : ℝ≥0) (z : Live) : ∫⁻ z', weight z' ∂pKilled t z = η t * weight z :=
    eigen_comp_projection measurable_liveYProjection (pKilled t) (Ky t) (hProj t) hh (hEigen t) z
  obtain ⟨hCoherent,hHorizons⟩ := ReflectedFixedTimeKernelBasis.lowerDoob_horizons μf P D hD hDm hDi
    R.isOpen pKilled hK₀ hKadd z₀ hCar h hh hPosFin η hη₀ hη hηAdd hPairEigen C
  have hτ (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} :=
    𝒥.le t _ (C.lifetime_isStoppingTime.measurableSet_gt t)
  have hAdapt (t : ℝ≥0) : Measurable[𝒥 t] (liveCarrierPath z₀ Z t) :=
    @liveCarrierPath_measurable_at Ωj _ (𝒥 t) _ _ hCar z₀ Z t (C.adapted t).measurable
  have hJ := actualGreaterYJointDoobKernel_semigroup (n := n) F₀ G₀ R hNull hc hk
    hv hLower hUpper Lb K hb hρ hnoise rate h hh hPosFin hEigen
  have hX := actualGreaterYUpperDoob_semigroup (n := n) F₀ G₀ R hNull hc hk
    hv hLower hUpper rate h hh hEigen hH
  have hInter (t : ℝ≥0) := actualGreaterYNormalizedIntertwining (n := n) F₀ G₀ R hNull hc hk
    hv hLower hUpper rate h hh hPosFin hEigen hH t
  let _ : IsMarkovKernel (Λ h) := (hInter 0).1
  refine ⟨z₀,C,hInitial,hLive,hStrict,hCoherent,?_⟩
  intro T obs
  obtain ⟨hProb,tilt,hSurv,hDrivers,hLowerInd,hRef⟩ := hHorizons T
  let _ : IsProbabilityMeasure (Q T) := hProb
  let MJ := MarkovTransitionFamily.ofStoppedSemigroup (Qh rate h) hJ.2.1 hJ.1 hJ.2.2 T
  let MX := MarkovTransitionFamily.ofStoppedSemigroup (KXh rate h) hX.2.1 hX.1 hX.2.2 T
  have hFDD : HasMarkovFiniteDimensionalLaws (Q T) obs (Λ h x) MJ := by
    have hd := (nnrealKilledRandomInitialDoobMeasure_finite_laws Pjoint z₀ Z τ 𝒥 hτ hAdapt
      pKilled hK₀ hKadd weight hWeight hPos η hη₀ hη hηAdd hPairEigen (C.killed z₀) C.lifetime_pos T).2
    rw [hInitial] at hd
    exact hd
  have hObsM (t : ℝ≥0) : Measurable (obs t) := (hAdapt _).mono (𝒥.le _) le_rfl
  let πX : Live → Upper := physicalUpperProjection x
  have hπX : Measurable πX := measurable_physicalUpperProjection R.isOpen x
  have hObsX (t : ℝ≥0) : StronglyMeasurable (πX ∘ obs t) :=
    (hπX.comp (hObsM t)).stronglyMeasurable
  have hSupport (x' : Upper) : ∀ᵐ z ∂Λ h x', πX z = x' :=
    ae_normalizedPhysicalWeightedFibreKernel_projection R.isOpen (isClosed_greaterYInterlacing (n+1))
      (measurable_actualPhysicalDualSpeed R hc k) hf hWeight x x'
  have hJointInitial : HasMarkovFiniteDimensionalLaws (Q T) obs ((Λ h) ∘ₘ Measure.dirac x) MJ := by
    rw [Measure.dirac_bind (Λ h).measurable]
    exact hFDD
  obtain ⟨hXInitial,hMarkovX⟩ := markovFunctions_process (Q T) (Measure.dirac x) MX MJ
    (Λ h) πX hπX hSupport (fun s t _ => (hInter (min t T-min s T)).2.2.2) obs hObsM hObsX hJointInitial
  have hXFDD := ContinuousPathHorizon.markovFDD_of_natural_markov (Q T) _ hObsX MX hMarkovX
  change (Q T).map (πX ∘ obs 0) = Measure.dirac x at hXInitial
  rw [hXInitial] at hXFDD
  let _ (t : ℝ≥0) : IsFiniteKernel (Ky t) := actualFellerKMKernel_isFinite G₀ R.dual hNull hc kd t
  obtain ⟨_,hYInitial,MY,hObsY,hMY,hMarkovY⟩ :=
    nnrealKilledRandomInitialDoobMeasure_projected_natural_markov Pjoint z₀ Z τ 𝒥 hτ hAdapt
      pKilled hK₀ Ky (actualFellerKMKernel_zero G₀ R.dual hNull hc kd)
      (actualFellerKMKernel_add G₀ R.dual hNull hc kd)
      liveYProjection measurable_liveYProjection hProj h hh hPosFin η hη₀ hη hηAdd hEigen
      (C.killed z₀) C.lifetime_pos T
  have hYFDD := ContinuousPathHorizon.markovFDD_of_natural_markov (Q T) _ hObsY MY hMarkovY
  change (Q T).map (liveYProjection ∘ obs 0) = Pjoint.map (liveYProjection ∘ liveCarrierPath z₀ Z 0) at hYInitial
  change HasMarkovFiniteDimensionalLaws (Q T) (fun t => liveYProjection ∘ obs t)
    ((Q T).map (liveYProjection ∘ obs 0)) MY at hYFDD
  have hYStart : ((Q T).map (liveYProjection ∘ obs 0)) = (Λ h x).map liveYProjection := by
    rw [hYInitial]
    have hM₀ : Measurable (liveCarrierPath z₀ Z 0) := by
      simpa only [NNReal.coe_zero] using (hAdapt 0).mono (𝒥.le 0) le_rfl
    rw [← Measure.map_map measurable_liveYProjection hM₀,hInitial]
  rw [hYStart] at hYFDD
  exact ⟨hProb,tilt,hSurv,hDrivers,hLowerInd,hRef,⟨MJ,fun _ _ => rfl,hFDD⟩,
    ⟨MX,fun _ _ => rfl,hXFDD⟩,⟨MY,hMY,hYFDD⟩⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
