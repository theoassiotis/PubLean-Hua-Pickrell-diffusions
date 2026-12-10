module

public import InterlacingDiffusions.Stochastic.CanonicalEqualInteriorCoupling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedRandomProductBasis
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedMarginalDoobSemigroup
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualInteriorFibreProduct
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularCanonicalCouplingLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedUpperDoobPaths

/-! The continuous equal-size coupling on a finite interval with
opposite mixed regular endpoints for the diffusion and its dual. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 4500000
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
open ScalarStartLaw ContinuousPathHorizon
open OneWallLifetimeKernelFamily

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B : ℝ≥0 → Ω₀ → ℝ} {hB : IsBrownianReal B P₀} {ℱ : Filtration ℝ≥0 mΩ₀}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {A : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P₀) (hB := hB) (ℱ := ℱ) (hBa := hBa)
    (hind := hind) A)
  {E₁ : ScalarOneWallExhaustion (Ioo l u) false u} {E₂ : ScalarOneWallExhaustion (Ioo l u) true l}
  (X : OneWallLifetimeKernelFamily a b E₁ hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a A.dualDrift E₂ hB ℱ hBa hind)
  (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (Y₀ : ScalarTwoRegularSiegmundFamily P₀ B hB ℱ hBa hind (A.swap Dₗ Dᵤ hlu))
  (hNull : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (RY : ScalarDiffusionRegularOn a A.dualDrift (Ioo l u))
  (DY : ScalarRegularEndpointLimits a A.dualDrift (Ioo l u) l)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (LY : ℝ≥0) (hbY : LipschitzOnWith LY A.dualDrift (Ioo l u))
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

variable (X₀ : ScalarTwoRegularSiegmundFamily P₀ B hB ℱ hBa hind A)

local notation "I" => Ioo l u

variable {n : ℕ}

local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "weak" => {z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak I I
local notation "Upper" => interiorStrictChamber I (n+1)
local notation "Physical" => interlacingLiveSet weak (Icc l u) (Ico l u)
local notation "Q" => actualFiniteMixedEqualInteriorKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} (P' : Measure Ω') [IsProbabilityMeasure P']
  (B' : (Fin (n+1) ⊕ Fin (n+1)) → ℝ≥0 → Ω' → ℝ) (hB' : ∀ i, IsBrownianReal (B' i) P')
  (hBm : ∀ i t, Measurable (B' i t)) (hBi : iIndepFun (fun i ω t => B' i t ω) P')

local notation "V" => ReflectedPathValues (Fin (n+1)) (Fin (n+1))
local notation "w" => InterlacingWallIndices.equal (n+1)
local notation "Ky" => actualFiniteMixedUpperInteriorKernel Y Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise (m := n+1)
local notation "H" => actualFiniteMixedEqualNormalizer (n := n) R
local notation "Λ" => actualFiniteMixedEqualNormalizedLink (n := n) R
local notation "Qh" => actualFiniteMixedEqualJointDoobKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "Kh" => actualFiniteMixedEqualUpperDoobKernel (n := n) X hlu Dᵤ hNull R L hb hρ hNoise X₀
local notation "Kyh" => actualFiniteMixedEqualLowerDoobKernel (n := n)
  Y hlu Dₗ Dᵤ Y₀ hNull RY DY LY hbY hρ hNoise

include F hB' hBm hBi in
/-- The actual finite mixed source coupling with its strict initial
fibre law, original reflected equation, and normalized Doob laws. -/
theorem actualFiniteMixedEqualContinuousCoupling
    (x : Upper) (rate : ℝ) (h : Upper → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x' : Upper, 0 < H h x' ∧ H h x' < ∞) :
    ∃ (ν : Measure C(ℝ≥0,V)) (hν : IsProbabilityMeasure ν) (z₀ : Live),
      letI := hν
      HasCanonicalTwoRegularReflectedSDER ν a b l u w ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : C(ℝ≥0,V) =>
          canonicalReflectedDriverVector (f t) - canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) ν) ∧
      iIndepFun (fun i (f : C(ℝ≥0,V)) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : C(ℝ≥0,V) => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ Physical ∧ (f t).1.1 ∈ interiorStrictChamber (Ioc l u) (n+1)) ∧
      HasCanonicalEqualInteriorCouplingLaws ν z₀ x (Λ h) (Qh rate h) (Kh rate h) (Kyh rate h) := by
  let η := fellerDoobEigenvalue rate
  let z₀ : Live := ⟨(x.val,x.val),
    ⟨fun _ => le_rfl,fun i j hij => x.property.1.monotone (show i.val ≤ j.val by omega)⟩,
    x.property.1,x.property.2,x.property.2⟩
  let mid := (l+u)/2
  have hMid : mid ∈ I := ⟨by dsimp [mid]; linarith,by dsimp [mid]; linarith⟩
  let speed := actualPhysicalDualSpeed I a b mid 1
  have hSpeed : Measurable speed := measurable_actualPhysicalDualSpeed R hMid 1
  have hSpeedFin (r : ℝ) : speed r ≠ ∞ := actualPhysicalDualSpeed_ne_top r
  let hf : Live → ℝ≥0∞ := h ∘ liveYProjection
  have hfm : Measurable hf := hh.comp measurable_liveYProjection
  let μ := StrictEqualInitialFibre.measure (x := x) R.isOpen hSpeedFin hf
  let _ : IsProbabilityMeasure μ :=
    (finiteMixedEqualStrictFibre_product_start P' hlu R h hh x (hH x)).1
  let Pj := (μ.prod P').completion
  let _ : IsProbabilityMeasure Pj := completion_probability (μ.prod P')
  let Ξ := InitialProductSpace μ P'
  let ℱj := initialProductCompleteFiltration μ P' (driverVectorNaturalFiltration B' hBm)
  let XB (i : Fin (n+1)) (t : ℝ≥0) (ω : Ξ) := B' (.inl i) t ω.2
  have hBasis := F.exists_finiteMixedEqualProductCouplingBasis X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise
    X₀ P' B' hB' hBm hBi x μ
  obtain ⟨C,hPhysical,hStrictFixed⟩ := hBasis
  let Z := C.observation
  let τ := C.lifetime
  let _ (t : ℝ≥0) : IsSFiniteKernel (Q t) := actualFiniteMixedEqualInteriorKernel_isSFinite
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ t
  have hS := interlacingLiveSet_measurableSet (isClosed_equalInterlacing (n+1))
    R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hK₀ := actualFiniteMixedEqualInteriorKernel_zero (n := n)
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
  have hKAdd := actualFiniteMixedEqualInteriorKernel_add (n := n)
    F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
  have hPairEigen (d : ℝ≥0) (z : Live) : ∫⁻ z', hf z' ∂Q d z = η d * hf z :=
    eigen_comp_projection measurable_liveYProjection (Q d) (Ky d)
      (actualFiniteMixedEqualInteriorKernel_project_y F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY
        L hb LY hbY hρ hNoise X₀ d) hh (hEigen d) z
  have hη₀ := fellerDoobEigenvalue_zero rate
  have hη := fellerDoobEigenvalue_pos_finite rate
  have hηAdd := fellerDoobEigenvalue_add rate
  have hHorizons := ReflectedFixedTimeKernelBasis.lowerDoob_horizons μ P' B' hB' hBm hBi
    R.isOpen Q hK₀ hKAdd z₀ hS h hh hPosFin η hη₀ hη hηAdd hPairEigen C
  dsimp only at hHorizons
  obtain ⟨hCoherent,hHorizon⟩ := hHorizons
  let TQ (j : ℕ) := nnrealKilledRandomInitialDoobMeasure Pj z₀ Z τ hf η (j : ℝ≥0)
  have data (j : ℕ) := hHorizon (j : ℝ≥0)
  choose hProb tilt hSurv hDrivers hLower Aref hPush using data
  let _ (j : ℕ) : IsProbabilityMeasure (TQ j) := hProb j
  have hAC (j : ℕ) : TQ j ≪ Pj := (tilt j).absolutelyContinuous
  have hNullJ (N : Set Ξ) (_ : MeasurableSet N) (hN : Pj N = 0) : MeasurableSet[ℱj 0] N :=
    initialProductCompleteFiltration_null_initial μ P' _ N hN
  have hBc (i : Fin (n+1)) : ∀ᵐ ω ∂Pj, Continuous (fun t => XB i t ω) :=
    ((initialProductComplete_brownian μ P' (driverVectorNaturalFiltration B' hBm)
      (B' (.inl i)) (hB' (.inl i)) (driverVectorNaturalFiltration_adapted B' hBm (.inl i))).1).cont
  have hPhysicalQ (j : ℕ) : ∀ᵐ ω ∂TQ j, ∀ t ≤ (j : ℝ≥0),
      Z t ω ∈ Physical := by
    filter_upwards [(hAC j).ae_le hPhysical,hSurv j] with ω hL hs t ht
    exact hL t ((WithTop.coe_le_coe.mpr ht).trans_lt hs)
  obtain ⟨ν,Seg,hν,hSDER,hVInd,hDInd,hYInd,hF,hWindow,hLaw⟩ :=
    exists_twoRegularCanonicalReflectedLaw_of_horizons A w Pj ℱj Z
      C.lowerPush C.upperPush XB τ C.lifetime_isStoppingTime hNullJ C.adapted
      C.lowerPush_adapted C.upperPush_adapted (tilt 0).adapted C.continuous_live
      C.regulator_continuous_live hBc TQ hAC hSurv
      (fun m j hj => hCoherent m j (Nat.cast_le.mpr hj))
      (fun j => (tilt j).brownian) (fun j => (tilt j).coordinate_increment_indep)
      (fun j => (tilt j).vector_increment_indep) hDrivers hLower Aref hPush
      (fun j => (hPhysicalQ j).mono fun _ hL t ht => (hL t ht).2.2.1)
  let _ : IsProbabilityMeasure ν := hν
  let Wr := reflectedPathValues Z C.lowerPush C.upperPush XB
  have hFm (j : ℕ) : Measurable (Seg j) := (hF j).mono (ℱj.le _) le_rfl
  have hEq (j : ℕ) : ∀ᵐ ω ∂TQ j, ∀ t : Iic (j : ℝ≥0), Seg j ω t = Wr t ω := by
    filter_upwards [(hAC j).ae_le hWindow,hSurv j] with ω hw hs t
    exact hw j hs t
  have hDist (j : ℕ) : IdentDistrib (Seg j) (ContinuousPathHorizon.restrict j) (TQ j) ν :=
    ⟨(hFm j).aemeasurable,(measurable_restrict j).aemeasurable,(hLaw j).symm⟩
  have hIco : IsLocallyClosed (Ico l u) := by
    rw [← Set.Iio_inter_Ici]
    exact isOpen_Iio.isLocallyClosed.inter isClosed_Ici.isLocallyClosed
  have hAllPhysical : ∀ᵐ f ∂ν, ∀ t : ℝ≥0,
      (f t).1 ∈ Physical :=
    ae_all_time_mem_locallyClosed_of_windows TQ Wr Seg hEq hDist
      ((interlacingLiveSet_isLocallyClosed (isClosed_equalInterlacing (n+1)) isClosed_Icc.isLocallyClosed hIco).preimage continuous_fst)
      hPhysicalQ
  have hInitial := StrictEqualInitialFibre.product_liveCarrierPath_initial_map_eq_comp_dirac
    R.isOpen hSpeed hSpeedFin hf P' z₀ Z C.initial
  change Pj.map (liveCarrierPath z₀ Z 0) = (Λ h) ∘ₘ Measure.dirac x at hInitial
  have hInit : Pj.map (liveCarrierPath z₀ Z 0) = Λ h x := by
    rwa [Measure.dirac_bind (Λ h).measurable] at hInitial

  have hInter (t : ℝ≥0) := actualFiniteMixedEqualNormalizedIntertwining
    F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
    rate h hh hPosFin hEigen hH t
  let _ : IsMarkovKernel (Λ h) := (hInter 0).1
  have hSupport (y : Upper) : ∀ᵐ z ∂Λ h y, physicalUpperProjection x z = y :=
    ae_normalizedPhysicalWeightedFibreKernel_projection R.isOpen (isClosed_equalInterlacing (n+1))
      hSpeed hSpeedFin hfm x y
  have hSemi := finiteMixedEqualDoobMarginalSemigroups F X Y hlu Dₗ Dᵤ Y₀ hNull
    R RY DY L hb LY hbY hρ hNoise X₀ rate h hh hPosFin hEigen hH
  have hLower (t : ℝ≥0) := actualFiniteMixedEqualLowerDoob_projection F X Y hlu Dₗ Dᵤ Y₀ hNull
    R RY DY L hb LY hbY hρ hNoise X₀ rate h hh hPosFin hEigen t
  have hReadout : HasCanonicalEqualInteriorCouplingLaws ν z₀ x (Λ h) (Qh rate h)
      (Kh rate h) (Kyh rate h) :=
    hasCanonicalEqualInteriorCouplingLaws_of_horizons x R.isOpen z₀ Q hK₀ hKAdd C h hh hPosFin
      η hη₀ hη hηAdd hPairEigen (Λ h) hSupport hInit (Kh rate h) (Kyh rate h)
      ⟨hSemi.1.1,fun t => (hInter t).2.1,hSemi.1.2⟩ ⟨hSemi.2.1,fun t => (hLower t).2.1,hSemi.2.2⟩
      (fun t => (hInter t).2.2.2) (fun t => (hLower t).2.2) hStrictFixed ν Seg hFm hLaw hEq
  let Λ₀ := physicalWeightedFibreKernel R.isOpen (isClosed_equalInterlacing (n+1)) speed
  let _ : IsSFiniteKernel Λ₀ :=
    physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_equalInterlacing (n+1)) hSpeedFin
  have hHm : Measurable (H h) := measurable_kernelNormalizer Λ₀ hfm
  have hHEigen := actualFiniteMixedEqualNormalizer_eigen F X Y hlu Dₗ Dᵤ Y₀ hNull
    R RY DY L hb LY hbY hρ hNoise X₀ rate h hh hEigen
  obtain ⟨M,hX,hMK,hX₀,hXMarkov,hXLit⟩ := hReadout.upper_markov
  have hStrict := ae_finiteMixedUpperDoob_path_strict X X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
    (H h) hHm hH η hη₀ hη hηAdd hHEigen ν x _ hX M hXMarkov hMK hX₀
    (fun t f => (f t).1.1)
    (fun t => measurable_fst.comp (measurable_fst.comp (ContinuousMap.measurable_eval t)))
    (fun t => (hXLit t).mono fun _ he => he.symm)
    (Eventually.of_forall (fun f => continuous_fst.comp (continuous_fst.comp f.continuous)))
  exact ⟨ν,hν,z₀,hSDER,hVInd,hDInd,hYInd,
    by
      filter_upwards [hAllPhysical,hStrict] with f hp hs t
      exact ⟨hp t,(hs t).1,fun i => ⟨(hs t).2 i,((hp t).2.2.1 i).2⟩⟩,hReadout⟩

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
