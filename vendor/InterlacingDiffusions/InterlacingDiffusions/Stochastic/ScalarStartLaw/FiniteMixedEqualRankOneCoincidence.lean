module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualConfluentPositivePositions

/-! In rank one the common upper point is already a strict chamber start.
Its actual finite mixed Doob path therefore supplies the entrance at zero. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2000000

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw OneWallLifetimeKernelFamily ContinuousPathHorizon PositiveTimePathLaw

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

local notation "Row" => Fin 1 → ℝ
local notation "Pair" => Row × Row
local notation "weak" => {z : Pair | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak (Ioo l u) (Ioo l u)
local notation "Physical" => interlacingLiveSet weak (Icc l u) (Ico l u)
local notation "Xi" => interiorStrictChamber (Ioo l u) 1
local notation "Xphysical" => interiorStrictChamber (Ioc l u) 1
local notation "Kdual" => actualFiniteMixedUpperInteriorKernel (m := 1) Y Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "H" => actualFiniteMixedEqualNormalizer (n := 0) R
local notation "Λ" => actualFiniteMixedEqualNormalizedLink (n := 0) R
local notation "J" => actualFiniteMixedEqualJointDoobKernel (n := 0)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "U" => actualFiniteMixedEqualUpperDoobKernel (n := 0) X hlu Dᵤ hNull R L hb hρ hNoise X₀
local notation "Interior" => Ioo l u
local notation "Ki" => X.actualFiniteMixedUpperInteriorKernel (m := 1) X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "scalarP" => X.actualFiniteMixedDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "density" => X.finiteMixedConfluentScalarDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "ref" => interiorChamberReferenceMeasure (n := 1) volume Interior
local notation "η" => fellerDoobEigenvalue

local notation "V" => ReflectedPathValues (Fin 1) (Fin 1)
local notation "Path" => C(ℝ≥0,V)
local notation "D" => actualFiniteMixedEqualLowerDoobKernel (n := 0)
  Y hlu Dₗ Dᵤ Y₀ hNull RY DY LY hbY hρ hNoise

/-- The one-coordinate common upper value is in the strict interior chamber. -/
def finiteMixedRankOneAnchor {l u x₀ : ℝ} (hx₀ : x₀ ∈ Ioo l u) :
    interiorStrictChamber (Ioo l u) 1 :=
  ⟨fun _ => x₀,fun i j h => (ne_of_lt h (Subsingleton.elim i j)).elim,fun _ => hx₀⟩

/-- In dimension one the literal Appendix Wronskian row is the actual
upper transformed transition from the specified interior point. -/
theorem finiteMixedEqualRankOne_confluentMeasure_eq_upperDoob
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ⊤)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Interior) (g : Fin 1 → ℝ → ℝ)
    (hDet : ∀ x : Xi, ENNReal.ofReal (evaluationDeterminant g x.val) = H h x)
    {t : ℝ≥0} (ht : 0 < t) :
    confluentDoobDeterminantMeasure ref density g rate x₀ t =
      U rate h t (finiteMixedRankOneAnchor hx₀) := by
  let x := finiteMixedRankOneAnchor hx₀
  let : IsSFiniteKernel (Ki t) :=
    X.actualFiniteMixedUpperInteriorKernel_isSFinite X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise t
  let : SigmaFinite ref := sigmaFinite_interiorChamberReferenceMeasure volume isOpen_Ioo
  have hgPos (z : Xi) : 0 < evaluationDeterminant g z.val :=
    ENNReal.ofReal_pos.mp ((hDet z).symm ▸ (hH z).1)
  have hHMeas : Measurable (H h) := by
    let speed := actualPhysicalDualSpeed Interior a b ((l+u)/2) 1
    let _ : IsSFiniteKernel (physicalWeightedFibreKernel R.isOpen (isClosed_equalInterlacing 1) speed) :=
      physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_equalInterlacing 1)
        (fun z => actualPhysicalDualSpeed_ne_top z)
    unfold actualFiniteMixedEqualNormalizer
    exact measurable_kernelNormalizer _ (hh.comp measurable_liveYProjection)
  have hgMeas : Measurable (fun z : Xi => evaluationDeterminant g z.val) := by
    have he : (fun z : Xi => evaluationDeterminant g z.val) = ENNReal.toReal ∘ H h := by
      funext z
      change _ = (H h z).toReal
      rw [← hDet z,ENNReal.toReal_ofReal (hgPos z).le]
    rw [he]
    exact ENNReal.measurable_toReal.comp hHMeas
  have hScalar := X.measurable_finiteMixedConfluentScalarDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise t
  have hRow (z : Xi) :
      Ki t z = (ref).withDensity
        (fun y => ENNReal.ofReal (determinantKernel (density t) z.val y.val)) := by
    let z' : interiorStrictChamber (insert u Interior) 1 :=
      ⟨z.val,z.property.1,fun i => Or.inr (z.property.2 i)⟩
    have he : (Ki t z).map Subtype.val =
        ((volume : Measure Row).restrict (Xi : Set Row)).withDensity
          (fun y => ENNReal.ofReal (determinantKernel (scalarP t) z.val y)) := by
      rw [X.map_actualFiniteMixedUpperInteriorKernel_eq_ambient X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise ht z]
      exact X.actualFiniteMixedUpperAmbientKernel_apply X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise ht z'
    refine (interiorMeasure_eq_withDensity_of_map isOpen_Ioo (Ki t z) _ he).trans ?_
    congr 1
    funext y
    apply congrArg ENNReal.ofReal
    unfold determinantKernel
    congr 1
    ext i j
    exact (X.finiteMixedConfluentScalarDensity_eq_of_mem X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise ht
      (Ioo_subset_Icc_self (z.property.2 i)) (y.property.2 j)).symm
  have hStrict := strictDoobDeterminantKernel_eq_hTransform_of_killed_rows g rate ref (Ki t)
    hScalar hgMeas hgPos hRow
  have hMeas := measurable_strictDoobDeterminantDensity_of_scalar g rate hScalar hgMeas
  have hDen : confluentDoobDeterminantDensity (I := Interior) density g rate x₀ t =
      strictDoobDeterminantDensity density g rate t x := by
    funext y
    simp only [confluentDoobDeterminantDensity,ite_eq_right ht.ne',strictDoobDeterminantDensity,
      doobDeterminantDensity,derivativeDeterminant,evaluationDeterminant,Matrix.det_fin_one,
      Matrix.of_apply,Fin.val_zero,iteratedDeriv_zero,x,finiteMixedRankOneAnchor]
  change (ref).withDensity (confluentDoobDeterminantDensity density g rate x₀ t) = _
  rw [hDen,← densityKernel_apply ref hMeas x,hStrict,funext hDet]
  rfl

include F in
/-- The actual finite mixed equal-size rank-one coupling from its
common upper anchor. The first lower value has the literal normalized
speed-weighted fibre law. The positive-time law has the exact Appendix
entrance marginals and the actual joint Doob transitions. -/
theorem exists_finiteMixedEqualRankOneDoob_actualSDER_from_coincidence
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ⊤)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ⊤)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Interior) (g : Fin 1 → ℝ → ℝ)
    (hDet : ∀ x : Xi, ENNReal.ofReal (evaluationDeterminant g x.val) = H h x) :
    let x := finiteMixedRankOneAnchor hx₀
    let ν := confluentDoobDeterminantMeasure ref density g rate x₀
    ∃ (P : Measure Path) (hP : IsProbabilityMeasure P) (z₀ : Live)
      (M : MarkovTransitionFamily Live),
      letI := hP
      HasCanonicalTwoRegularReflectedSDER P a b l u (InterlacingWallIndices.equal 1) ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : Path =>
          canonicalReflectedDriverVector (f t) - canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) P) ∧
      iIndepFun (fun i (f : Path) => (canonicalReflectedDriver i).comp f) P ∧
      IndepFun (fun f : Path => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) P ∧
      (∀ᵐ f ∂P, ∀ t : ℝ≥0, (f t).1 ∈ Physical ∧ (f t).1.1 ∈ Xphysical) ∧
      HasCanonicalEqualInteriorCouplingLaws P z₀ x (Λ h) (J rate h) (U rate h) (D rate h) ∧
      P.map (fun f : Path => (f 0).1.2 0) = (Λ h x).map (fun z : Live => z.val.2 0) ∧
      (∀ s t, M.kernel s t = J rate h (t-s)) ∧
      HasEntranceFiniteDimensionalLaws
        (P.map (fun f : Path => puncture (canonicalReflectedPair.comp f)))
        (observe (observationIn z₀ id) z₀) (fun t => Λ h ∘ₘ ν t) M := by
  intro x ν
  let IDs := Fin 1 ⊕ Fin 1
  let Pdrv := constructedBrownianDriverMeasure IDs
  let Bdrv := constructedBrownianDriver IDs
  let : IsProbabilityMeasure Pdrv := constructedBrownianDriverMeasure_probability _
  obtain ⟨P,hP,z₀,hSder,hVector,hCoord,hLower,hPhysical,hLaws⟩ :=
    F.actualFiniteMixedEqualContinuousCoupling X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY
      hρ hNoise X₀ Pdrv Bdrv (constructedBrownianDrivers_contract IDs).1
      (constructedCouplingDriver_measurable IDs) (constructedBrownianDrivers_iIndepFun_paths IDs)
      x rate h hh hPos hEigen hH
  let : IsProbabilityMeasure P := hP
  obtain ⟨M,hM,hFdd⟩ := hLaws.joint_markov
  let O (t : ℝ≥0) (p : Path) := observationIn z₀ (fun v : V => v.1) (p t)
  let C (p : Path) := puncture (canonicalReflectedPair.comp p)
  have hCM : Measurable C :=
    measurable_puncture.comp (canonicalReflectedPair.continuous_postcomp (X := ℝ≥0)).measurable
  have hLive : MeasurableSet (Live : Set Pair) := interlacingLiveSet_measurableSet
    (isClosed_equalInterlacing 1) isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed
  have hOm (t : ℝ≥0) : Measurable (O t) :=
    (measurable_observationIn hLive z₀ continuous_fst.measurable).comp (ContinuousMap.measurable_eval t)
  have hObs := measurable_observationIn hLive z₀ (measurable_id (α := Pair))
  let : IsMarkovKernel (Λ h) := (actualFiniteMixedEqualNormalizedIntertwining F X Y hlu Dₗ Dᵤ Y₀ hNull
    R RY DY L hb LY hbY hρ hNoise X₀ rate h hh hPos hEigen hH 0).1
  have hFirst : P.map (fun f : Path => (f 0).1.2 0) = (Λ h x).map (fun z : Live => z.val.2 0) := by
    let read (z : Live) := z.val.2 0
    have hm : Measurable read := ((measurable_pi_apply 0).comp measurable_snd).comp measurable_subtype_coe
    have he : read ∘ O 0 =ᵐ[P] fun f : Path => (f 0).1.2 0 :=
      (hLaws.lower_observation 0).mono fun _ hp => congrArg (fun r : Row => r 0) hp
    have hInit : P.map (O 0) = Λ h x := hFdd.initial
    rw [← Measure.map_congr he,← Measure.map_map hm (hOm 0),hInit]
  refine ⟨P,hP,z₀,M,hSder,hVector,hCoord,hLower,hPhysical,hLaws,hFirst,hM,?_⟩
  intro s hs
  have hν : ν s = U rate h s x :=
    finiteMixedEqualRankOne_confluentMeasure_eq_upperDoob X hlu Dᵤ hNull R L hb hρ hNoise X₀
      rate h hh hH hx₀ g hDet hs
  have hInter := (actualFiniteMixedEqualNormalizedIntertwining F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY
    L hb LY hbY hρ hNoise X₀ rate h hh hPos hEigen hH s).2.2.2
  have hS : M.kernel 0 s ∘ₘ Λ h x = Λ h ∘ₘ ν s := by
    rw [hν,hM,tsub_zero,← Kernel.comp_apply,← hInter,Kernel.comp_apply]
  have hTail := hasMarkovFiniteDimensionalLaws_time_shift P (Λ h x) M O
    (fun t => (hOm t).stronglyMeasurable) hFdd s
  rw [hS] at hTail
  exact hTail.map_base C hCM (fun t => hOm (s+t))
    (fun t => measurable_observe (observationIn z₀ id) hObs z₀ (s+t)) (fun t p => by
      rw [observe,dite_eq_left (hs.trans_le (show s ≤ s+t from le_self_add))]
      rfl)

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
