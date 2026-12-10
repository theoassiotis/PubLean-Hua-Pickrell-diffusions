module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedRandomConditionalReadout
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualInteriorChartPrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualRawPrefix
public import InterlacingDiffusions.Stochastic.RandomInitialFixedTimeDoobHorizons
public import InterlacingDiffusions.Stochastic.RandomInitialEqualFibreProduct

/-! The actual random-start finite mixed system on the completed
independent product, with exactly the basis needed for horizon tilts. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2600000

open Set Filter MeasureTheory ProbabilityTheory Matrix Function
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualFiniteMixedRandomStage
open InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
  (twoRegularLowerContactGap twoRegularUpperContactGap)

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw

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
local notation "J" => Icc l u


variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
  (P : Measure Ω) [IsProbabilityMeasure P]
  (D : (Fin (n+1) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hD : ∀ i, IsBrownianReal (D i) P) (hDm : ∀ i t, Measurable (D i t))
  (hDi : iIndepFun (fun i ω t => D i t ω) P)
  (x : interiorStrictChamber (Ioo l u) (n+1))
  (μ : Measure (StrictEqualInitialFibre x)) [IsProbabilityMeasure μ]

local notation "Idx" => Fin (n+1) ⊕ Fin (n+1)
local notation "Ξ" => InitialProductSpace μ P
local notation "Pj" => (μ.prod P).completion
local notation "ℱj" => initialProductCompleteFiltration μ P (driverVectorNaturalFiltration D hDm)
local notation "ℱl" => initialProductCompleteFiltration μ P
  (driverVectorNaturalFiltration (D ∘ Sum.inr) (fun i => hDm (.inr i)))
local notation "Pair" => (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)
local notation "weak" => {z : Pair | equalInterlaces z.1 z.2}
local notation "Icar" => interlacingLiveSet weak I I
local notation "Phys" => interlacingLiveSet weak (Icc l u) (Ico l u)
local notation "Ki" => actualFiniteMixedEqualInteriorKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "ranked" => InterlacingWallIndices.equal (n+1)
local notation "y" => (fun ω : Ξ => ω.1.lowerState)

include F hD hDi in
/-- The actual finite mixed source solution on the completed independent
product retains the original joint Brownian basis and compact equations. -/
theorem exists_finiteMixedEqualProductCouplingBasis_withInteriorCharts :
    let _ : IsProbabilityMeasure Pj := completion_probability (μ.prod P)
    let B (i : Idx) (t : ℝ≥0) (ω : Ξ) := D i t ω.2
    ∃ S : ReflectedFixedTimeKernelBasis Pj ℱj ℱl
      (fun i => B (.inl i)) a b
      (twoRegularLowerContactGap ranked l) (twoRegularUpperContactGap ranked u)
      x.val y Ki,
      (∀ᵐ ω ∂Pj, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < S.lifetime ω → S.observation t ω ∈ Phys) ∧
      (∀ t : ℝ≥0, ∀ᵐ ω ∂Pj, (t : WithTop ℝ≥0) < S.lifetime ω →
        (S.observation t ω).1 ∈ interiorStrictChamber I (n+1)) ∧
      ∃ (hB : ∀ i, IsBrownianReal (B i) Pj) (hBa : ∀ i, StronglyAdapted ℱj (B i))
        (hind : ∀ i s t, s ≤ t → Indep
          (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱj s) Pj),
        (∀ i k : Idx, i ≠ k → ∀ s t, s ≤ t →
          IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B k t ω-B k s ω) Pj) ∧
        (∀ i k : Idx, i ≠ k → ∀ s t, s ≤ t →
          Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B k t ω-B k s ω)) inferInstance)
            (ℱj s) Pj) ∧
        ∃ κ : ℕ → Ξ → ℝ≥0,
          Nonempty (FiniteMixedEqualRawPrefixData Pj ℱj B hB hBa hind a b A.dualDrift l u
            S.observation S.lowerPush S.upperPush κ S.lifetime) ∧
          ∀ {r s : ℝ}, Icc r s ⊆ I → (∀ i, x.val i ∈ Ioo r s) →
            (∀ᵐ ω ∂Pj, ∀ i, y ω i ∈ Ioo r s) → ∀ {T : ℝ≥0}, 0 < T →
            Nonempty (TwoLevelInteriorChartPrefixData Pj ℱj B hB hBa hind a b ranked
              S.observation S.lowerPush S.upperPush κ S.lifetime r s T) := by
  let _ : IsProbabilityMeasure Pj := completion_probability (μ.prod P)
  let B (i : Idx) (t : ℝ≥0) (ω : Ξ) := D i t ω.2
  let BL := D ∘ Sum.inr
  let hBLm : ∀ i t, Measurable (BL i t) := fun i => hDm (.inr i)
  have hLe : ℱl ≤ ℱj := initialProductComplete_driverFiltration_precomp_le μ P D hDm Sum.inr
  obtain ⟨hB',hBa',hInd,hCross,hJoint⟩ := initialProductComplete_driverVector_contract μ P D hD hDm hDi
  obtain ⟨_,hLBa,hLInd,_,_⟩ := initialProductComplete_driverVector_contract μ P BL
    (fun i => hD (.inr i)) hBLm (hDi.precomp Sum.inr_injective)
  have hNullJ (N : Set Ξ) (hN : Pj N = 0) : MeasurableSet[ℱj 0] N :=
    initialProductCompleteFiltration_null_initial μ P _ N hN
  have hNullL (N : Set Ξ) (hN : Pj N = 0) : MeasurableSet[ℱl 0] N :=
    initialProductCompleteFiltration_null_initial μ P _ N hN
  have hPaths := initialProductComplete_iIndepFun_paths μ P D hDm hDi
  have hPathInd (i : Fin (n+1)) (j : Fin (n+1)) :
      IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) Pj :=
    hPaths.indepFun (show (Sum.inl i : Idx) ≠ Sum.inr j from Sum.inl_ne_inr)
  have hLPaths : iIndepFun (fun i ω t => B (.inr i) t ω) Pj := hPaths.precomp Sum.inr_injective
  have hY₀ : Measurable[ℱl 0] (fun ω : Ξ => ω.1) :=
    initialProductCompleteFiltration_initial_measurable μ P _
  have hyM : Measurable[ℱl 0] y := StrictEqualInitialFibre.lowerState_measurable.comp hY₀
  have hyI (ω : Ξ) (i : Fin (n+1)) : y ω i ∈ I := ω.1.lower_mem_interval i
  obtain ⟨C⟩ := exists_construction
    (YB := fun i => B (.inr i)) (hYB := fun i => hB' (.inr i))
    (hYBa := hLBa) (hindY := hLInd) (XB := fun i => B (.inl i))
    (hXB := fun i => hB' (.inl i)) (hXBa := fun i => hBa' (.inl i)) (hindX := fun i => hInd (.inl i))
    A R Dₗ Dᵤ L LY hb hbY (fun N _ => hNullL N) hLe x.property.2
    (fun ω i => Ioo_subset_Icc_self (hyI ω i)) hyM (fun ω => ω.1.strictMono) (fun ω => ω.1.interlaces)
  have hPatch := C.upperPatch_of_bcPlus R Dₗ Dᵤ L hb
  have hFixed := finiteMixed_random_fixedTime_live C
    (hYJ := fun i => hBa' (.inr i)) (hindYJ := fun i => hInd (.inr i)) hPatch hPathInd x.property.2 hyI
  have hMid : (l+u)/2 ∈ I := ⟨by linarith,by linarith⟩
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected hMid
  obtain ⟨U⟩ := exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind
    (fun N _ => hNull N) R hMid E
  obtain ⟨V₀⟩ := exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind
    (fun N _ => hNull N) RY hMid E
  have hSplit : Sum.elim (fun i => B (.inl i)) (fun i => B (.inr i)) = B := by
    funext i
    cases i <;> rfl
  have hKilled (z₀ : Icar) (s t : ℝ≥0) (hst : s < t) (S : Set Ξ)
      (hS : MeasurableSet[ℱj s] S) :
      nnrealKilledCarrierMeasure ((Pj).restrict S) z₀ C.observation C.lifetime t =
        (nnrealKilledCarrierMeasure ((Pj).restrict S) z₀ C.observation C.lifetime s).bind (Ki (t-s)) := by
    apply finiteMixed_equal_random_killedCarrier_eq_bind X Y hlu Dₗ Dᵤ Y₀ hNull
      R RY DY L hb LY hbY hρ hNoise X₀ C z₀ s t S hFixed
    exact F.finiteMixed_equal_random_killedEventLaw_eq_bind X Y hlu Dₗ Dᵤ Y₀ hNull
      R RY DY L hb LY hbY hρ hNoise X₀ C
      (hYJ := fun i => hBa' (.inr i)) (hindYJ := fun i => hInd (.inr i))
      hPatch U V₀ (fun N _ => hNullJ N) hLPaths (by simpa only [hSplit] using hCross)
      (by simpa only [hSplit] using hJoint) hPathInd s t hst S hS
  have hRegCont :
      ∀ᵐ ω ∂(Pj), ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.lifetime ω →
        ContinuousOn (C.upwardPush · ω) (Iic t) ∧ ContinuousOn (C.downwardPush · ω) (Iic t) :=
    (C.continuous_live hPatch).mono (fun ω h t ht =>
      ⟨fun r hr => (h r ((WithTop.coe_le_coe.mpr (show r ≤ t from hr)).trans_lt ht)).2.1.continuousWithinAt,
        fun r hr => (h r ((WithTop.coe_le_coe.mpr (show r ≤ t from hr)).trans_lt ht)).2.2.continuousWithinAt⟩)
  let S : ReflectedFixedTimeKernelBasis Pj ℱj ℱl (fun i => B (.inl i)) a b
      (twoRegularLowerContactGap ranked l) (twoRegularUpperContactGap ranked u) x.val y Ki :=
    { observation := C.observation
      lowerPush := C.upwardPush
      upperPush := C.downwardPush
      lifetime := C.lifetime
      lowerLifetime := C.lifetime
      initial := C.observation_initial
      adapted := C.observation_adapted
      lower_adapted := C.snd_observation_adapted_lower
      lowerPush_adapted := C.pushes_adapted.1
      upperPush_adapted := C.pushes_adapted.2
      lifetime_isStoppingTime := C.lifetime_isStoppingTime
      lowerLifetime_isStoppingTime := C.lifetime_isStoppingTime_lower
      lifetime_eq_lower := EventuallyEq.rfl
      lifetime_pos := Eventually.of_forall C.lifetime_pos
      continuous_live := (C.continuous_live hPatch).mono fun _ h t ht => (h t ht).1
      regulator_continuous_live := hRegCont
      fixedTime_live := hFixed
      killed := hKilled
      reflected := by
        intro Q _ hBQ _hBaQ hindQ hac T hSurv
        exact ⟨C.reflectedContactHorizon hPatch Q hBQ hindQ hac T hSurv,rfl,rfl⟩ }
  refine ⟨S,finiteMixed_random_mem_physical C hPatch,
    finiteMixed_random_fixedTime_upper_strict C (hYJ := fun i => hBa' (.inr i))
      (hindYJ := fun i => hInd (.inr i)) hPatch hPathInd x.property,
    hB',hBa',hInd,hCross,hJoint,C.cutoff,?_,?_⟩
  · simpa only [hSplit] using C.exists_rawPrefixData (hYJ := fun i => hBa' (.inr i))
      (hindYJ := fun i => hInd (.inr i)) hPatch
  · intro r s hSeg hX hY T hT
    simpa only [hSplit] using C.exists_interiorChartPrefixData (hYJ := fun i => hBa' (.inr i))
      (hindYJ := fun i => hInd (.inr i)) hPatch (fun N _ => hNullJ N) (fun _ hz => A.dual_drift_eq hz)
      hSeg hX hY hT

include F hD hDi in
/-- The actual finite mixed source solution on a completed independent
product with any law supported on the strict source starting fibre. -/
theorem exists_finiteMixedEqualProductCouplingBasis :
    let _ : IsProbabilityMeasure Pj := completion_probability (μ.prod P)
    ∃ S : ReflectedFixedTimeKernelBasis Pj ℱj ℱl
      (fun i t (ω : Ξ) => D (.inl i) t ω.2) a b
      (twoRegularLowerContactGap ranked l) (twoRegularUpperContactGap ranked u)
      x.val y Ki,
      (∀ᵐ ω ∂Pj, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < S.lifetime ω → S.observation t ω ∈ Phys) ∧
      ∀ t : ℝ≥0, ∀ᵐ ω ∂Pj, (t : WithTop ℝ≥0) < S.lifetime ω →
        (S.observation t ω).1 ∈ interiorStrictChamber I (n+1) := by
  obtain ⟨S,hPhysical,hStrict,_⟩ := F.exists_finiteMixedEqualProductCouplingBasis_withInteriorCharts
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ P D hD hDm hDi x μ
  exact ⟨S,hPhysical,hStrict⟩

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
