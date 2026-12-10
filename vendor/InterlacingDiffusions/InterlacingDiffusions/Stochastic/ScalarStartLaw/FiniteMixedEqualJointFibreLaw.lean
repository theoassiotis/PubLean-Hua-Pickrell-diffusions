module

public import InterlacingDiffusions.Stochastic.FiniteMixedEqualCanonicalLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualJointStateSupport
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelPairMixturePathKernel

/-! Deterministic and distributed strict lower starts use the original
finite mixed reflected solution on the independent initial product. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw OneWallLifetimeKernelFamily ContinuousPathHorizon PositiveTimePathLaw

/-- The actual reflected law with a prescribed initial strict-fibre
distribution under the literal finite mixed joint semigroup. -/
structure FiniteMixedEqualJointFibreLaw {l u : ℝ} {m : ℕ} (a b : ℝ → ℝ)
    (zRef : EqualInitialLive (Ioo l u) m) (μ : Measure (EqualInitialLive (Ioo l u) m))
    (M : MarkovTransitionFamily (EqualInitialLive (Ioo l u) m))
    (ν : Measure C(ℝ≥0,ReflectedPathValues (Fin m) (Fin m))) : Prop where
  probability : IsProbabilityMeasure ν
  continuation : letI := probability
    FiniteMixedEqualCanonicalContinuation ν a b l u
  vectorIndependent : ∀ s t : ℝ≥0, s ≤ t → Indep
    (MeasurableSpace.comap (fun p : C(ℝ≥0,ReflectedPathValues (Fin m) (Fin m)) =>
      (p t).2.2.2-(p s).2.2.2) inferInstance) (canonicalFiltration s) ν
  driversIndependent : iIndepFun (fun (i : Fin m)
    (p : C(ℝ≥0,ReflectedPathValues (Fin m) (Fin m))) => (canonicalReflectedDriver i).comp p) ν
  lowerIndependent : IndepFun (fun p : C(ℝ≥0,ReflectedPathValues (Fin m) (Fin m)) =>
    canonicalReflectedDriverVector.comp p) (fun p => canonicalReflectedLowerRow.comp p) ν
  physical : ∀ᵐ p ∂ν, ∀ t : ℝ≥0,
    (p t).1 ∈ interlacingLiveSet (equalInitialWeak m) (Icc l u) (Ico l u)
  fixedTime : ∀ t : ℝ≥0, ∀ᵐ p ∂ν,
    (p t).1 ∈ interlacingLiveSet (equalInitialWeak m) (Ioo l u) (Ioo l u)
  jointFDD : HasMarkovFiniteDimensionalLaws ν
    (fun t p => observationIn zRef (fun q : ReflectedPathValues (Fin m) (Fin m) => q.1) (p t)) μ M

section Uniqueness

variable {a b : ℝ → ℝ} {l u : ℝ} {m : ℕ}

local notation "V" => ReflectedPathValues (Fin m) (Fin m)
local notation "Pair" => (Fin m → ℝ) × (Fin m → ℝ)
local notation "PPath" => C(ℝ≥0,Pair)
local notation "FPath" => C(ℝ≥0,V)
local notation "Carrier" => interlacingLiveSet (equalInitialWeak m) (Ioo l u) (Ioo l u)

/-- The literal joint laws determine the full finite mixed reflected law.
Interior membership is used at each deterministic time only. -/
theorem finiteMixedEqualFullLaw_eq_of_jointFDD
    (E : ScalarTwoRegularExtension a b l u) (z₀ : Carrier) (μ : Measure Carrier)
    (M : MarkovTransitionFamily Carrier) (ν ν' : Measure FPath)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hν : FiniteMixedEqualCanonicalContinuation ν a b l u)
    (hν' : FiniteMixedEqualCanonicalContinuation ν' a b l u)
    (hFixed : ∀ t : ℝ≥0, ∀ᵐ p ∂ν, (p t).1 ∈ Carrier)
    (hFixed' : ∀ t : ℝ≥0, ∀ᵐ p ∂ν', (p t).1 ∈ Carrier)
    (hLaw : HasMarkovFiniteDimensionalLaws ν
      (fun t p => observationIn z₀ (fun q : V => q.1) (p t)) μ M)
    (hLaw' : HasMarkovFiniteDimensionalLaws ν'
      (fun t p => observationIn z₀ (fun q : V => q.1) (p t)) μ M) : ν = ν' := by
  let read : FPath → PPath := canonicalReflectedPositions
  have hRead : Measurable read := measurable_canonicalReflectedPositions
  have hS : MeasurableSet (Carrier : Set Pair) := interlacingLiveSet_measurableSet
    (isClosed_equalInterlacing m) isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed
  let O (t : ℝ≥0) (p : PPath) := observationIn z₀ id (p t)
  have hO (t : ℝ≥0) : Measurable (O t) :=
    (measurable_observationIn hS z₀ measurable_id).comp (ContinuousMap.measurable_eval t)
  have hRaw (ξ : Measure FPath) (hξ : ∀ t : ℝ≥0, ∀ᵐ p ∂ξ, (p t).1 ∈ Carrier)
      (t : ℝ≥0) : (fun p => (O t p).val) =ᵐ[ξ.map read] fun p => p t := by
    apply (ae_map_iff hRead.aemeasurable (measurableSet_eq_fun
      (measurable_subtype_coe.comp (hO t)) (ContinuousMap.measurable_eval t))).mpr
    exact (hξ t).mono fun p hp => observationIn_coe_of_mem z₀ id (p t).1 hp
  let : IsProbabilityMeasure (ν.map read) :=
    (Measure.isProbabilityMeasure_map_iff hRead.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (ν'.map read) :=
    (Measure.isProbabilityMeasure_map_iff hRead.aemeasurable).2 inferInstance
  have hEq : ν.map read = ν'.map read :=
    measure_eq_of_common_markovFDD_readout _ _ O O hO hO Subtype.val measurable_subtype_coe
      (hRaw ν hFixed) (hRaw ν' hFixed') μ M
      (hLaw.map_base read hRead (fun t => (hO t).comp hRead) hO (fun _ _ => rfl))
      (hLaw'.map_base read hRead (fun t => (hO t).comp hRead) hO (fun _ _ => rfl))
  exact finiteMixedEqualCanonicalReflectedLaw_eq_of_position_law E ν ν' hν hν' hEq

/-- Source laws with the same initial fibre measure and joint transitions
coincide as full laws, including both separate pushes and drivers. -/
theorem FiniteMixedEqualJointFibreLaw.law_eq
    (E : ScalarTwoRegularExtension a b l u) {z₀ : Carrier} {μ : Measure Carrier}
    {M : MarkovTransitionFamily Carrier} {ν ν' : Measure FPath}
    (h : FiniteMixedEqualJointFibreLaw a b z₀ μ M ν)
    (h' : FiniteMixedEqualJointFibreLaw a b z₀ μ M ν') : ν = ν' := by
  let := h.probability
  let := h'.probability
  exact finiteMixedEqualFullLaw_eq_of_jointFDD E z₀ μ M ν ν' h.continuation h'.continuation
    h.fixedTime h'.fixedTime h.jointFDD h'.jointFDD

end Uniqueness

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
local notation "Values" => ReflectedPathValues (Fin (n+1)) (Fin (n+1))
local notation "Kdual" => actualFiniteMixedUpperInteriorKernel (m := n+1) Y Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "J" => actualFiniteMixedEqualJointDoobKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀

local notation "Path" => C(ℝ≥0,Values)
local notation "PositionPath" => C(ℝ≥0,Pair)
local notation "read" => canonicalReflectedPositions (ι := Fin (n+1)) (κ := Fin (n+1))


local notation "Ki" => actualFiniteMixedEqualInteriorKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "w" => InterlacingWallIndices.equal (n+1)

include F in
/-- The actual full Doob law, its exact finite-horizon tilts and compact
interior chart equations all use the same strict-fibre product basis. -/
theorem exists_actualFiniteMixedEqualDoobFullLaw_on_strictFibre_withInteriorCharts
    (x : Xi) (μ : Measure (StrictEqualInitialFibre x)) [IsProbabilityMeasure μ]
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = fellerDoobEigenvalue rate t * h y)
    (z₀ : Live) :
    let Ids := Fin (n+1) ⊕ Fin (n+1)
    let Pdrv := constructedBrownianDriverMeasure Ids
    let Bdrv := constructedBrownianDriver Ids
    let hBdrvm := constructedCouplingDriver_measurable Ids
    let Pj := (μ.prod Pdrv).completion
    let Ξ := InitialProductSpace μ Pdrv
    let ℱj := initialProductCompleteFiltration μ Pdrv (driverVectorNaturalFiltration Bdrv hBdrvm)
    let ℱl := initialProductCompleteFiltration μ Pdrv
      (driverVectorNaturalFiltration (Bdrv ∘ Sum.inr) (fun i => hBdrvm (.inr i)))
    let Borig (i : Ids) (t : ℝ≥0) (ω : Ξ) := Bdrv i t ω.2
    letI : IsProbabilityMeasure Pdrv := constructedBrownianDriverMeasure_probability Ids
    letI : IsProbabilityMeasure Pj := completion_probability (μ.prod Pdrv)
    ∃ (C : ReflectedFixedTimeKernelBasis Pj ℱj ℱl (fun i => Borig (.inl i)) a b
        (TwoRegularJointRandomStage.twoRegularLowerContactGap w l)
        (TwoRegularJointRandomStage.twoRegularUpperContactGap w u)
        x.val (fun ω => ω.1.lowerState) Ki)
      (ν : Measure Path) (Seg : ∀ m : ℕ, Ξ → Segment Values m) (M : MarkovTransitionFamily Live),
      let Q (t : ℝ≥0) := nnrealKilledRandomInitialDoobMeasure Pj z₀ C.observation C.lifetime
        (h ∘ liveYProjection) (fellerDoobEigenvalue rate) t
      let raw := reflectedPathValues C.observation C.lowerPush C.upperPush (fun i => Borig (.inl i))
      (∀ s t, M.kernel s t = J rate h (t-s)) ∧
      FiniteMixedEqualJointFibreLaw a b z₀ (μ.map StrictEqualInitialFibre.pair) M ν ∧
      (∀ m : ℕ, Measurable[ℱj (m : ℝ≥0)] (Seg m)) ∧
      (∀ m : ℕ, ν.map (ContinuousPathHorizon.restrict m) = (Q m).map (Seg m)) ∧
      (∀ m : ℕ, ∀ᵐ ω ∂Q m, ∀ t : Iic (m : ℝ≥0), Seg m ω t = raw t ω) ∧
      (∀ T : ℝ≥0, IsProbabilityMeasure (Q T) ∧
        BrownianVectorTilt Pj (Q T) (fun i => Borig (.inl i)) (initialDriverInput (Bdrv ∘ Sum.inr)) ℱj ∧
        (∀ᵐ ω ∂Q T, (T : WithTop ℝ≥0) < C.lifetime ω)) ∧
      ∃ (hB : ∀ i, IsBrownianReal (Borig i) Pj) (hBa : ∀ i, StronglyAdapted ℱj (Borig i))
        (hind : ∀ i s t, s ≤ t → Indep
          (MeasurableSpace.comap (fun ω => Borig i t ω-Borig i s ω) inferInstance) (ℱj s) Pj),
        (∀ i k : Ids, i ≠ k → ∀ s t, s ≤ t →
          IndepFun (fun ω => Borig i t ω-Borig i s ω) (fun ω => Borig k t ω-Borig k s ω) Pj) ∧
        (∀ i k : Ids, i ≠ k → ∀ s t, s ≤ t →
          Indep (MeasurableSpace.comap (fun ω => (Borig i t ω-Borig i s ω,Borig k t ω-Borig k s ω)) inferInstance)
            (ℱj s) Pj) ∧
        ∃ κ : ℕ → Ξ → ℝ≥0,
          Nonempty (FiniteMixedEqualRawPrefixData Pj ℱj Borig hB hBa hind a b A.dualDrift l u
            C.observation C.lowerPush C.upperPush κ C.lifetime) ∧
          ∀ {r s : ℝ}, Icc r s ⊆ Ioo l u → (∀ i, x.val i ∈ Ioo r s) →
            (∀ᵐ ω ∂Pj, ∀ i, ω.1.lowerState i ∈ Ioo r s) → ∀ {T : ℝ≥0}, 0 < T →
            Nonempty (TwoLevelInteriorChartPrefixData Pj ℱj Borig hB hBa hind a b w
              C.observation C.lowerPush C.upperPush κ C.lifetime r s T) := by
  intro Ids Pdrv Bdrv hBdrvm Pj Ξ ℱj ℱl Borig
  let η := fellerDoobEigenvalue rate
  let : IsProbabilityMeasure Pdrv := constructedBrownianDriverMeasure_probability _
  have hBdrv := (constructedBrownianDrivers_contract Ids).1
  have hBdrvi := constructedBrownianDrivers_iIndepFun_paths Ids
  let hf : Live → ℝ≥0∞ := h ∘ liveYProjection
  have hfm : Measurable hf := hh.comp measurable_liveYProjection
  let _ : IsProbabilityMeasure Pj := completion_probability (μ.prod Pdrv)
  let XB (i : Fin (n+1)) (t : ℝ≥0) (ω : Ξ) := Bdrv (.inl i) t ω.2
  obtain ⟨C,hPhysical,_hStrictFixed,hBorig,hAorig,hIorig,hCross,hJoint,κ,hRaw,hCharts⟩ :=
    F.exists_finiteMixedEqualProductCouplingBasis_withInteriorCharts X Y hlu Dₗ Dᵤ Y₀ hNull
      R RY DY L hb LY hbY hρ hNoise X₀ Pdrv Bdrv hBdrv hBdrvm hBdrvi x μ
  let Z := C.observation
  let τ := C.lifetime
  let _ (t : ℝ≥0) : IsSFiniteKernel (Ki t) := actualFiniteMixedEqualInteriorKernel_isSFinite
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ t
  have hS := interlacingLiveSet_measurableSet (isClosed_equalInterlacing (n+1))
    R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  have hK₀ := actualFiniteMixedEqualInteriorKernel_zero (n := n)
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
  have hKAdd := actualFiniteMixedEqualInteriorKernel_add (n := n)
    F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
  have hPairEigen (d : ℝ≥0) (z : Live) : ∫⁻ z', hf z' ∂Ki d z = η d * hf z :=
    eigen_comp_projection measurable_liveYProjection (Ki d) (Kdual d)
      (actualFiniteMixedEqualInteriorKernel_project_y F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY
        L hb LY hbY hρ hNoise X₀ d) hh (hEigen d) z
  have hη₀ := fellerDoobEigenvalue_zero rate
  have hη := fellerDoobEigenvalue_pos_finite rate
  have hηAdd := fellerDoobEigenvalue_add rate
  have hHorizons := ReflectedFixedTimeKernelBasis.lowerDoob_horizons μ Pdrv Bdrv hBdrv hBdrvm hBdrvi
    R.isOpen Ki hK₀ hKAdd z₀ hS h hh hPosFin η hη₀ hη hηAdd hPairEigen C
  dsimp only at hHorizons
  obtain ⟨hCoherent,hHorizon⟩ := hHorizons
  let TQ (j : ℕ) := nnrealKilledRandomInitialDoobMeasure Pj z₀ Z τ hf η (j : ℝ≥0)
  have data (j : ℕ) := hHorizon (j : ℝ≥0)
  choose hProb tilt hSurv hDrivers hLower Aref hPush using data
  let _ (j : ℕ) : IsProbabilityMeasure (TQ j) := hProb j
  have hAC (j : ℕ) : TQ j ≪ Pj := (tilt j).absolutelyContinuous
  have hNullJ (N : Set Ξ) (_ : MeasurableSet N) (hN : Pj N = 0) : MeasurableSet[ℱj 0] N :=
    initialProductCompleteFiltration_null_initial μ Pdrv _ N hN
  have hBc (i : Fin (n+1)) : ∀ᵐ ω ∂Pj, Continuous (fun t => XB i t ω) :=
    ((initialProductComplete_brownian μ Pdrv (driverVectorNaturalFiltration Bdrv hBdrvm)
      (Bdrv (.inl i)) (hBdrv (.inl i)) (driverVectorNaturalFiltration_adapted Bdrv hBdrvm (.inl i))).1).cont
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
  let O (t : ℝ≥0) (p : Path) := observationIn z₀ (fun q : Values => q.1) (p t)
  obtain ⟨hRead,hInitial,M,hO,hM,hMarkov⟩ := canonicalJointDoobMarkov_of_fixedTime_horizons
    hS z₀ (fun q : Values => q.1) measurable_fst Pj ℱj Wr Z (fun _ _ => rfl)
    τ C.lifetime_isStoppingTime C.adapted C.fixedTime_live Ki hK₀ hKAdd hf hfm
    (fun z => hPosFin (liveYProjection z)) η hη₀ hη hηAdd hPairEigen (C.killed z₀)
    C.lifetime_pos ν Seg hFm hLaw hEq
  have hZ₀ (p : Ξ) : Z 0 p = (x.val,p.1.lowerState) := C.initial p
  have hPath : liveCarrierPath z₀ Z 0 = fun p : Ξ => p.1.pair := by
    funext p
    apply Subtype.ext
    have he : Z (0 : ℝ).toNNReal p = p.1.pair.val := by
      rw [Real.toNNReal_zero,hZ₀ p]
      exact Prod.ext p.1.upper_eq.symm rfl
    have hm : Z (0 : ℝ).toNNReal p ∈ Live := by rw [he]; exact p.1.pair.property
    rw [liveCarrierPath_coe_of_mem _ _ _ _ hm,he]
  have hInitialLaw : Pj.map (liveCarrierPath z₀ Z 0) = μ.map StrictEqualInitialFibre.pair := by
    rw [hPath]
    let hf : StrictEqualInitialFibre x → Live := StrictEqualInitialFibre.pair
    have hm : Measurable hf := StrictEqualInitialFibre.pair_embedding.measurable
    have hLaw : HasLaw hf (μ.map hf) μ := ⟨hm.aemeasurable,rfl⟩
    exact (hLaw.fun_comp (initialProductCompleteFiltration_initial_hasLaw μ Pdrv)).map_eq
  have hFDD : HasMarkovFiniteDimensionalLaws ν O (μ.map StrictEqualInitialFibre.pair) M := by
    have he := markovFDD_of_natural_markov ν O hO M hMarkov
    rwa [hInitial,hInitialLaw] at he
  have hFixed (t : ℝ≥0) : ∀ᵐ p ∂ν, (p t).1 ∈ Live := by
    filter_upwards [hRead t] with p hp
    exact hp ▸ (O t p).property
  have hN (t : ℝ≥0) (ht : 0 < t) (i j : Fin (n+1)) :
      ∀ᵐ p ∂ν, (p t).1.1 i ≠ (p t).1.2 j := by
    have hEval : ν.map (O t) = J rate h t ∘ₘ (μ.map StrictEqualInitialFibre.pair) := by
      have he := hFDD [] (by simp) t (by simp) (fun _ => univ) (fun _ => MeasurableSet.univ)
      have hMt : M.kernel 0 t = J rate h t := by
        simpa only [tsub_zero] using (show M.kernel 0 t = J rate h (t-0) from hM 0 t)
      simpa [markovCylinder,markovFiniteObservationKernel,markovTimePairs,markovLastTime,
        observedChain,hMt] using he
    have hN : ∀ᵐ z ∂J rate h t ∘ₘ (μ.map StrictEqualInitialFibre.pair),
        z ∈ finiteMixedEqualStrictStates l u (n+1) :=
      Measure.ae_comp_of_ae_ae (measurableSet_finiteMixedEqualStrictStates l u _)
        (ae_of_all _ (actualFiniteMixedEqualJointDoobKernel_ae_strict
          X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ rate h hh ht))
    filter_upwards [ae_of_ae_map (hO t).aemeasurable (hEval.symm ▸ hN),hRead t] with p hn hp
    have he := hn.2 i j
    change (O t p).val.1 i ≠ (O t p).val.2 j at he
    rwa [hp] at he
  have hCont : FiniteMixedEqualCanonicalContinuation ν a b l u := by
    refine ⟨hSDER,?_,hN,?_⟩
    · exact hAllPhysical.mono fun _ hp t => ⟨(hp t).2.1,fun j => ((hp t).2.2.2 j).2⟩
    · intro t _ i
      exact (hFixed t).mono fun _ hp => (hp.2.2.1 i).2.ne
  refine ⟨C,ν,Seg,M,hM,⟨hν,hCont,hVInd,hDInd,hYInd,hAllPhysical,hFixed,hFDD⟩,
    hF,hLaw,hEq,?_,hBorig,hAorig,hIorig,hCross,hJoint,κ,hRaw,hCharts⟩
  intro T
  obtain ⟨hQT,hTilt,hLive,_,_,_,_⟩ := hHorizon T
  exact ⟨hQT,hTilt,hLive⟩

include F in
/-- The same strict-fibre product construction gives the original joint
Doob path under any initial strict lower fibre law, including a point mass. -/
theorem exists_actualFiniteMixedEqualDoobFullLaw_on_strictFibre
    (x : Xi) (μ : Measure (StrictEqualInitialFibre x)) [IsProbabilityMeasure μ]
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = fellerDoobEigenvalue rate t * h y)
    (z₀ : Live) :
    ∃ (ν : Measure Path) (M : MarkovTransitionFamily Live),
      (∀ s t, M.kernel s t = J rate h (t-s)) ∧
      FiniteMixedEqualJointFibreLaw a b z₀ (μ.map StrictEqualInitialFibre.pair) M ν := by
  obtain ⟨_,ν,_,M,hM,hRow,_⟩ := F.exists_actualFiniteMixedEqualDoobFullLaw_on_strictFibre_withInteriorCharts
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ x μ rate h hh hPosFin hEigen z₀
  exact ⟨ν,M,hM,hRow⟩

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
