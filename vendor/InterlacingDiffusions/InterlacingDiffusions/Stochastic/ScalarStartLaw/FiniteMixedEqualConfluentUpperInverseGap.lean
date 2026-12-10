module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualConfluentPositionRestarts
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallDoobPuncturedChartUpper
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.PuncturedEntranceInverseGap
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ReflectedOneWallConfluentPrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallDoobRestartLocalization
public import InterlacingDiffusions.Stochastic.PositiveTimePositionRestartsRaw
public import InterlacingDiffusions.Stochastic.PositiveTimeRestartExit
public import InterlacingDiffusions.Stochastic.PositiveTimeAttachZero
public import InterlacingDiffusions.Reflection.InitialContactRegulatorsLimit

/-! Finite mixed equal-size entrance: actual upper inverse-gap occupation
on a compact interior chart through time zero.  The actual joint entrance
and restart kernel are retained for the original SDER lift. -/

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
attribute [local instance] constructedBrownianDriverMeasure_probability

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
theorem exists_finiteMixedEqualDoob_upper_local_inverseGap_occupation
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
      (M : MarkovTransitionFamily Live) (N : MarkovTransitionFamily Xi),
      IsMarkovKernel κ ∧ IsProbabilityMeasure joint ∧
      (∀ s t, M.kernel s t = J rate h (t-s)) ∧
      (∀ s t, N.kernel s t = U rate h (t-s)) ∧
      (∀ x, (∀ᵐ p ∂κ x, ∀ t, p t ∈ Physical ∧ (p t).1 ∈ Xphysical) ∧
        HasMarkovFiniteDimensionalLaws (κ x) (fun t p => observationIn zRef id (p t)) (Λ h x) M ∧
        (∀ t, (fun p => (observationIn zRef id (p t)).val) =ᵐ[κ x] fun p => p t) ∧
        (∀ t, (fun p => (observationIn x Prod.fst (p t)).val) =ᵐ[κ x] fun p => (p t).1) ∧
        HasMarkovFiniteDimensionalLaws (κ x) (fun t p => observationIn x Prod.fst (p t)) (Measure.dirac x) N) ∧
      (∀ t : PositiveTime, joint.map (PositiveTimePathLaw.restrict t) = κ ∘ₘ ν t.val) ∧
      HasEntranceFiniteDimensionalLaws joint (observe (observationIn zRef id) zRef)
        (fun t => Λ h ∘ₘ ν t) M ∧
      (∀ t : PositiveTime, (fun p => (observationIn zRef id (p t)).val) =ᵐ[joint] fun p => p t) ∧
      ∃ l' u' : ℝ, x₀ ∈ Ioo l' u' ∧ Icc l' u' ⊆ Interior ∧ ∃ C Kφ : ℝ≥0,
        LipschitzOnWith Kφ (scalarLampertiPrimitive a x₀) (Icc l' u') ∧
        ∀ (T : ℝ), 0 < T → T < 1 → ∀ i j : Fin (n+1), i < j →
          let read : C(Pair,Row) := ⟨Prod.fst,continuous_fst⟩
          let D := puncturedChartSurvivalReal read (interiorStrictChamber (Ioo l' u') (n+1))
          let W (t : ℝ) (p : C(PositiveTime,Pair)) := (D t).indicator
            (fun q => ((q (positiveTimeOfReal t)).1 j - (q (positiveTimeOfReal t)).1 i)⁻¹) p
          Integrable (fun q : ℝ × C(PositiveTime,Pair) => W q.1 q.2)
            ((volume.restrict (Ioc 0 T)).prod joint) ∧
          Integrable (fun p => ∫ t in Ioc 0 T, W t p) joint ∧
          (∫ p, (∫ t in Ioc 0 T, W t p) ∂joint) ≤
            (Kφ : ℝ)*(C : ℝ) * ∫ t in Ioc 0 T,
              brownianEntranceInverseGapExpectation i j (scalarLampertiPrimitive a x₀ x₀) t := by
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
  have hDensity (t : ℝ≥0) (ht : 0 < t) :
      densityKernel ref (strictDoobDeterminantDensity (I := Interior) density g rate t) =
        hTransform (Ki t) (η rate t) H₁ := by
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
    exact he
  have hJetD (t : ℝ≥0) (ht : 0 < t) (y : ℝ) (hy : y ∈ Interior) :
      ContDiffAt ℝ ((n+1)-1 : ℕ) (fun z => density t z y) x₀ := by
    have hN : ∀ᶠ z in 𝓝 x₀, z ∈ Interior := R.isOpen.mem_nhds hx₀
    exact (hJet t ht y hy).congr_of_eventuallyEq (hN.mono fun _ hz =>
      X.finiteMixedConfluentScalarDensity_eq_of_mem X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise ht
        (Ioo_subset_Icc_self hz) hy)
  let Cdrv := constructedBrownianDrivers_contract (Fin (n+1))
  have hRef := finiteMixedUpperKilledCarrierReference X X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
    Cdrv.2.2.2.2.2 (constructedBrownianDrivers_iIndepFun_paths (Fin (n+1)))
    (constructedBrownianDrivers_vector_increment_indep (Fin (n+1))) paths
  obtain ⟨l',u',hxChart,hseg,Cext,gφ,hCext,hgφ,hGφ,hDom⟩ :=
    oneWallDoob_punctured_chart_terminalMeasure_le_gaussianEntrance R Dᵤ L hb hρ hNoise Ki
      (X.actualFiniteMixedUpperInteriorKernel_zero X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise) hRef
      hx₀ hDual hx₀ g rate hg hW density
      (X.measurable_finiteMixedConfluentScalarDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise)
      hJetD hgMeas hgPos hgEig hDensity hν κ read Zpath hZ
      (fun x => (hLaws x).2.2.2.1)
      (fun x => (hLaws x).1.mono fun p hp t => (hp t).2.1)
      N hNK (fun x => (hLaws x).2.2.2.2) joint hTail
  obtain ⟨Kφ,hKφ⟩ := exists_lipschitzOnWith_lampertiPrimitive_Icc R hx₀ hseg
  let C := Cext.toNNReal
  have hC : (C : ℝ≥0∞) = Cext := ENNReal.coe_toNNReal hCext
  have hJointRead (t : PositiveTime) :
      (fun p => (observationIn zRef id (p t)).val) =ᵐ[joint] fun p => p t := by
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
  refine ⟨hν,κ,joint,M,N,hκ,hJoint,hM,hN,?_,hTail,hLaw,hJointRead,l',u',hxChart,hseg,C,Kφ,hKφ,?_⟩
  · intro x
    exact ⟨(hLaws x).1,(hLaws x).2.2.1,(hLaws x).2.1,(hLaws x).2.2.2.1,(hLaws x).2.2.2.2⟩
  · intro T hT hT₁ i j hij
    apply puncturedEntrance_inverseGap_timeIntegral_bound joint read R hx₀ hseg hKφ xRef hGφ x₀ C
      (fun s hs => by rw [hC]; exact hDom s hs) hT hT₁ hij

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
