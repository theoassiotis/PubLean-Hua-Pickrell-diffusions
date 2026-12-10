module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualConfluentPositionRestarts
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ReflectedOneWallConfluentPrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallDoobRestartLocalization
public import InterlacingDiffusions.Stochastic.PositiveTimePositionRestartsRaw
public import InterlacingDiffusions.Stochastic.PositiveTimeRestartExit
public import InterlacingDiffusions.Stochastic.PositiveTimeAttachZero
public import InterlacingDiffusions.Reflection.InitialContactRegulatorsLimit

/-! The literal common-start entrance of the finite mixed equal-size
coupling gives continuous positive-time joint positions and a continuous
upper row starting from the interior coincidence configuration. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw OneWallLifetimeKernelFamily ContinuousPathHorizon PositiveTimePathLaw
open Reflection (initialContactTime initialContactTime_pos initialContactTime_antitone initialContactTime_tendsto)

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
local notation "Xphysical" => interiorStrictChamber (Ioc l u) (n+1)
local notation "Kdual" => actualFiniteMixedUpperInteriorKernel (m := n+1) Y Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "H" => actualFiniteMixedEqualNormalizer (n := n) R
local notation "Λ" => actualFiniteMixedEqualNormalizedLink (n := n) R
local notation "J" => actualFiniteMixedEqualJointDoobKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "U" => actualFiniteMixedEqualUpperDoobKernel (n := n) X hlu Dᵤ hNull R L hb hρ hNoise X₀
local notation "Interior" => Ioo l u
local notation "Ki" => X.actualFiniteMixedUpperInteriorKernel (m := n+1) X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "scalarP" => X.actualFiniteMixedDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "density" => X.finiteMixedConfluentScalarDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "ref" => interiorChamberReferenceMeasure (n := n+1) volume Interior
local notation "η" => fellerDoobEigenvalue

include F in
/-- The actual finite mixed equal-size confluent entrance has the
normalized positive-time joint restart laws and a continuous upper row
with the given coincident initial point. At an equal-size entrance the
weak interlacing only squeezes the lower coordinates after the first.
The typed observations retain the literal positions at each fixed time. -/
theorem exists_finiteMixedEqualDoob_continuousUpper_from_coincidence_with_readout
    {Cd : ℝ≥0} (hDual : LipschitzOnWith Cd (fun z => deriv a z-b z) Interior)
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ⊤)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ⊤)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Interior) (g : Fin (n+1) → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ Interior, ContDiffAt ℝ ((n+1)-1 : ℕ) (fun z => scalarP t z y) x₀)
    (hDet : ∀ x : Xi, ENNReal.ofReal (evaluationDeterminant g x.val) = H h x)
    (xRef : Xi) (zRef : Live) :
    let ν := confluentDoobDeterminantMeasure ref density g rate x₀
    (∀ t > 0, IsProbabilityMeasure (ν t)) ∧
    ∃ (κ : Kernel Xi C(ℝ≥0,Pair)) (joint : Measure C(PositiveTime,Pair))
      (Q : Measure C(ℝ≥0,Row)) (M : MarkovTransitionFamily Live),
      IsMarkovKernel κ ∧ IsProbabilityMeasure joint ∧ IsProbabilityMeasure Q ∧
      (∀ᵐ p ∂Q, p 0 = (fun _ => x₀)) ∧
      Q.map puncture = joint.map (fun p => (⟨Prod.fst,continuous_fst⟩ : C(Pair,Row)).comp p) ∧
      (∀ s t, M.kernel s t = J rate h (t-s)) ∧
      (∀ x, (∀ᵐ p ∂κ x, ∀ t, p t ∈ Physical ∧ (p t).1 ∈ Xphysical) ∧
        HasMarkovFiniteDimensionalLaws (κ x) (fun t p => observationIn zRef id (p t)) (Λ h x) M) ∧
      (∀ t : PositiveTime, joint.map (PositiveTimePathLaw.restrict t) = κ ∘ₘ ν t.val) ∧
      HasEntranceFiniteDimensionalLaws joint (observe (observationIn zRef id) zRef)
        (fun t => Λ h ∘ₘ ν t) M ∧
      (∀ x t, (fun p => (observationIn zRef id (p t)).val) =ᵐ[κ x] fun p => p t) ∧
      ∀ t : PositiveTime, (fun p => (observationIn zRef id (p t)).val) =ᵐ[joint] fun p => p t := by
  intro ν
  let (t : ℝ≥0) : IsSFiniteKernel (Ki t) :=
    X.actualFiniteMixedUpperInteriorKernel_isSFinite X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise t
  let : SigmaFinite ref := sigmaFinite_interiorChamberReferenceMeasure volume isOpen_Ioo
  let H₁ (x : Xi) := ENNReal.ofReal (evaluationDeterminant g x.val)
  have hEq : H₁ = H h := funext hDet
  have hgPos (x : Xi) : 0 < evaluationDeterminant g x.val :=
    ENNReal.ofReal_pos.mp ((hDet x).symm ▸ (hH x).1)
  have hHMeas : Measurable (H h) := by
    let speed := actualPhysicalDualSpeed Interior a b ((l+u)/2) 1
    let _ : IsSFiniteKernel (physicalWeightedFibreKernel R.isOpen (isClosed_equalInterlacing (n+1)) speed) :=
      physicalWeightedFibreKernel_isSFinite R.isOpen (isClosed_equalInterlacing (n+1))
        (fun z => actualPhysicalDualSpeed_ne_top z)
    unfold actualFiniteMixedEqualNormalizer
    exact measurable_kernelNormalizer _ (hh.comp measurable_liveYProjection)
  have hgMeas : Measurable (fun x : Xi => evaluationDeterminant g x.val) := by
    have he : (fun x : Xi => evaluationDeterminant g x.val) = ENNReal.toReal ∘ H h := by
      funext x
      change evaluationDeterminant g x.val = (H h x).toReal
      rw [← congrFun hEq x, show H₁ x = ENNReal.ofReal (evaluationDeterminant g x.val) from rfl,
        ENNReal.toReal_ofReal (hgPos x).le]
    rw [he]
    exact ENNReal.measurable_toReal.comp hHMeas
  have hgEig (t : ℝ≥0) (x : Xi) : ∫⁻ z, H₁ z ∂Ki t x = η rate t * H₁ x := by
    rw [hEq]
    exact actualFiniteMixedEqualNormalizer_eigen F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY
      L hb LY hbY hρ hNoise X₀ rate h hh hEigen t x
  obtain ⟨hν,hEntrance,hWeak⟩ := X.finiteMixedConfluentDoob_entranceLaw_of_killed_eigenrelation
    X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise hDual hx₀ g rate hg hW hJet hgMeas hgPos hgEig
  have hEnt : IsKernelEntranceLaw (U rate h) ν := by
    intro s t hs ht
    have hD := strictDoobDeterminantKernel_eq_hTransform_of_killed_rows g rate ref (Ki t)
      (X.measurable_finiteMixedConfluentScalarDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise t) hgMeas hgPos
    have hRow (z : Xi) :
        Ki t z = (ref).withDensity (fun y => ENNReal.ofReal (determinantKernel (density t) z.val y.val)) := by
      let z' : interiorStrictChamber (insert u Interior) (n+1) :=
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
    have he := hD hRow
    change densityKernel ref (strictDoobDeterminantDensity (I := Interior) density g rate t) =
      hTransform (Ki t) (η rate t) H₁ at he
    rw [hEq] at he
    change hTransform (Ki t) (η rate t) (H h) ∘ₘ ν s = ν (s+t)
    rw [← he]
    exact hEntrance s t hs ht
  have hInter (t : ℝ≥0) := actualFiniteMixedEqualNormalizedIntertwining F X Y hlu Dₗ Dᵤ Y₀ hNull
    R RY DY L hb LY hbY hρ hNoise X₀ rate h hh hPos hEigen hH t
  let : IsMarkovKernel (Λ h) := (hInter 0).1
  let (t : ℝ≥0) : IsMarkovKernel (U rate h t) := (hInter t).2.1
  let (t : ℝ≥0) : IsMarkovKernel (J rate h t) := (hInter t).2.2.1
  let νPair (t : ℝ≥0) := Λ h ∘ₘ ν t
  have hνPair (t : ℝ≥0) (ht : 0 < t) : IsProbabilityMeasure (νPair t) := by
    let : IsProbabilityMeasure (ν t) := hν t ht
    exact inferInstanceAs (IsProbabilityMeasure (Λ h ∘ₘ ν t))
  have hJointEnt : IsKernelEntranceLaw (J rate h) νPair :=
    hEnt.comp_intertwining (Λ h) (fun t _ => (hInter t).2.2.2)
  obtain ⟨κ,M,N,hκ,hM,hN,hLaws⟩ := F.exists_actualFiniteMixedEqualDoobPositionRestartKernel
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ rate h hh hPos hEigen hH xRef zRef
  let : IsMarkovKernel κ := hκ
  have hCons (s t : ℝ≥0) (hs : 0 < s) (hst : s ≤ t) : M.kernel s t ∘ₘ νPair s = νPair t :=
    hJointEnt.consistency_of_elapsed_family M (fun r q _ => hM r q) hs hst
  have hLiveM : MeasurableSet (Live : Set Pair) := interlacingLiveSet_measurableSet
    (isClosed_equalInterlacing (n+1)) isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed
  let obs := observationIn zRef (id : Pair → Pair)
  have hObs : Measurable obs := measurable_observationIn hLiveM zRef measurable_id
  obtain ⟨joint,hJoint,hTail,hLaw⟩ := exists_entrance_of_mixed_continuous_positionKernel_ae_readout
    obs hObs zRef Subtype.val measurable_subtype_coe κ (Λ h) M
    (entranceShiftTransitions_eq_of_elapsed_family M (J rate h) hM)
    (fun x => (hLaws x).2.1) (fun x => (hLaws x).2.2.1) ν hν hνPair hCons
    initialContactTime initialContactTime_antitone initialContactTime_pos initialContactTime_tendsto
  let : IsProbabilityMeasure joint := hJoint
  let read : C(Pair,Row) := ⟨Prod.fst,continuous_fst⟩
  let Zpath (x : Xi) (t : ℝ≥0) (p : C(ℝ≥0,Pair)) := observationIn x Prod.fst (p t)
  have hZ (x : Xi) (t : ℝ≥0) : StronglyMeasurable (Zpath x t) :=
    ((measurable_observationIn (isOpen_interiorStrictChamber isOpen_Ioo (n+1)).measurableSet
      x continuous_fst.measurable).comp (ContinuousMap.measurable_eval t)).stronglyMeasurable
  have hNK (s t : ℝ≥0) : N.kernel s t = hTransform (Ki (t-s)) (η rate (t-s)) H₁ := by
    rw [hEq]
    exact hN s t
  let paths := constructedOneWallUpperFamilies (W := E₁) (n := n) R Dᵤ L hb hρ hNoise
  have hPrefix (ε : ℝ) (hε : 0 < ε) (q : ℝ≥0∞) (hq : q < 1) :
      OneWallUniformShortDoobPrefix paths Ki x₀ g rate ε q :=
    X.exists_finiteMixedDoob_uniform_short_raw_prefix_survival X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
      hDual hx₀ g rate hg hW hgMeas hgPos hgEig hε hq
  have hExit := oneWallDoob_restartKernel_uniform_exit_of_prefix paths Ki x₀ g rate hPrefix
    κ read Zpath hZ (fun x => (hLaws x).2.2.2.1) N hNK (fun x => (hLaws x).2.2.2.2)
  have hMap (t : ℝ≥0) (ht : 0 < t) :
      (ambientConfluentEntranceProbability ν x₀ hν t : Measure Row) = (ν t).map Subtype.val := by
    ext S hS
    rw [ambientConfluentEntranceProbability_apply_pos ν x₀ hν ht hS,
      Measure.map_apply measurable_subtype_coe hS]
    rfl
  have hLim := ae_tendsto_zero_of_weak_concentration_and_kernel_exit joint κ ν hν
    (Subtype.val : Xi → Row) measurable_subtype_coe read (fun _ => x₀)
    (ambientConfluentEntranceProbability ν x₀ hν) hMap hWeak hExit
    initialContactTime initialContactTime_antitone initialContactTime_pos initialContactTime_tendsto
    (fun j => hTail ⟨initialContactTime j,initialContactTime_pos j⟩)
  classical
  let proj (p : C(PositiveTime,Pair)) := read.comp p
  let xStart : Row := fun _ => x₀
  obtain ⟨Bbad,hBad,hBadm,hBad0⟩ := exists_measurable_superset_of_null (ae_iff.mp hLim)
  have hGood (p : C(PositiveTime,Pair)) (hp : p ∉ Bbad) : Tendsto (proj p) zeroGerm (𝓝 xStart) := by
    by_contra h
    exact hp (hBad h)
  let attach (p : C(PositiveTime,Pair)) : C(ℝ≥0,Row) :=
    if hp : p ∈ Bbad then ContinuousMap.const _ xStart else
      ⟨atZero xStart (proj p),continuous_atZero xStart (proj p) (hGood p hp)⟩
  have hAttach : Measurable attach := ContinuousMap.measurable_iff_eval.mpr fun t => by
    have hFun : (fun p => attach p t) =
        Bbad.piecewise (fun _ => xStart) (fun p => atZero xStart (proj p) t) := by
      funext p
      by_cases hp : p ∈ Bbad <;> simp [attach,hp]
    rw [hFun]
    apply measurable_const.piecewise hBadm
    by_cases ht : 0 < t
    · rw [show (fun p : C(PositiveTime,Pair) => atZero xStart (proj p) t) =
          (fun p => read (p (⟨t,ht⟩ : PositiveTime))) from
          funext fun p => atZero_pos xStart (proj p) ⟨t,ht⟩]
      exact read.continuous.measurable.comp (ContinuousMap.measurable_eval (⟨t,ht⟩ : PositiveTime))
    · simpa only [atZero,dite_eq_right ht] using (measurable_const :
        Measurable (fun _ : C(PositiveTime,Pair) => xStart))
  let Q := joint.map attach
  have hQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hAttach.aemeasurable).2 hJoint
  refine ⟨hν,κ,joint,Q,M,hκ,hJoint,hQ,?_,?_,hM,
    fun x => ⟨(hLaws x).1,(hLaws x).2.2.1⟩,hTail,hLaw,fun x => (hLaws x).2.1,?_⟩
  · apply (ae_map_iff hAttach.aemeasurable (measurableSet_eq_fun (ContinuousMap.measurable_eval 0)
      measurable_const)).2
    exact ae_of_all _ fun p => by
      change attach p 0 = xStart
      by_cases hp : p ∈ Bbad <;> simp [attach,hp]
  · have hBadAe : ∀ᵐ p ∂joint, p ∉ Bbad := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_mem_eq] using hBad0
    have he : puncture ∘ attach =ᵐ[joint] proj := by
      filter_upwards [hBadAe] with p hp
      ext t
      simp [attach,hp,puncture,proj]
    rw [Measure.map_map measurable_puncture hAttach,Measure.map_congr he]
  · intro t
    let good : Set C(ℝ≥0,Pair) := {p | (obs (p 0)).val = p 0}
    have hm : MeasurableSet good := measurableSet_eq_fun
      ((measurable_subtype_coe.comp hObs).comp (ContinuousMap.measurable_eval 0))
      (ContinuousMap.measurable_eval 0)
    have hMix : ∀ᵐ p ∂κ ∘ₘ ν t.val, p ∈ good :=
      Measure.ae_comp_of_ae_ae hm (ae_of_all _ fun x => (hLaws x).2.1 0)
    rw [← hTail t] at hMix
    filter_upwards [ae_of_ae_map (measurable_restrict t).aemeasurable hMix] with p hp
    change (obs (PositiveTimePathLaw.restrict t p 0)).val = _ at hp
    simpa only [PositiveTimePathLaw.restrict_apply,add_zero] using hp

include F in
/-- The actual finite mixed equal-size confluent entrance has the
normalized positive-time joint restart laws and a continuous upper row
with the given coincident initial point. At an equal-size entrance the
weak interlacing only squeezes the lower coordinates after the first. -/
theorem exists_finiteMixedEqualDoob_continuousUpper_from_coincidence
    {Cd : ℝ≥0} (hDual : LipschitzOnWith Cd (fun z => deriv a z-b z) Interior)
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ⊤)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ⊤)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Interior) (g : Fin (n+1) → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ Interior, ContDiffAt ℝ ((n+1)-1 : ℕ) (fun z => scalarP t z y) x₀)
    (hDet : ∀ x : Xi, ENNReal.ofReal (evaluationDeterminant g x.val) = H h x)
    (xRef : Xi) (zRef : Live) :
    let ν := confluentDoobDeterminantMeasure ref density g rate x₀
    (∀ t > 0, IsProbabilityMeasure (ν t)) ∧
    ∃ (κ : Kernel Xi C(ℝ≥0,Pair)) (joint : Measure C(PositiveTime,Pair))
      (Q : Measure C(ℝ≥0,Row)) (M : MarkovTransitionFamily Live),
      IsMarkovKernel κ ∧ IsProbabilityMeasure joint ∧ IsProbabilityMeasure Q ∧
      (∀ᵐ p ∂Q, p 0 = (fun _ => x₀)) ∧
      Q.map puncture = joint.map (fun p => (⟨Prod.fst,continuous_fst⟩ : C(Pair,Row)).comp p) ∧
      (∀ s t, M.kernel s t = J rate h (t-s)) ∧
      (∀ x, (∀ᵐ p ∂κ x, ∀ t, p t ∈ Physical ∧ (p t).1 ∈ Xphysical) ∧
        HasMarkovFiniteDimensionalLaws (κ x) (fun t p => observationIn zRef id (p t)) (Λ h x) M) ∧
      (∀ t : PositiveTime, joint.map (PositiveTimePathLaw.restrict t) = κ ∘ₘ ν t.val) ∧
      HasEntranceFiniteDimensionalLaws joint (observe (observationIn zRef id) zRef)
        (fun t => Λ h ∘ₘ ν t) M := by
  intro ν
  obtain ⟨hν,κ,joint,Q,M,hκ,hJoint,hQ,hQ0,hView,hM,hRows,hRest,hFDD,_,_⟩ :=
    exists_finiteMixedEqualDoob_continuousUpper_from_coincidence_with_readout
      F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
      hDual rate h hh hPos hEigen hH hx₀ g hg hW hJet hDet xRef zRef
  exact ⟨hν,κ,joint,Q,M,hκ,hJoint,hQ,hQ0,hView,hM,hRows,hRest,hFDD⟩

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
