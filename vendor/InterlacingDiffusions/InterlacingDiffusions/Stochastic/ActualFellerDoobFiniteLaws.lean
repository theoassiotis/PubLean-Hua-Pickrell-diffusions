module

public import InterlacingDiffusions.Stochastic.TwoLevelSourceSemigroup
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerWeightedDoobIntertwining
public import InterlacingDiffusions.Kernel.KilledDoobFiniteLaws

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoLevelCompactStage
open ScalarStartLaw

variable {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω₀}
  {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E₀ : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E₀ hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E₀ hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

set_option quotPrecheck false
local notation "kd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)

private theorem measurable_liveCarrierPath_of_observation
    {Ξ A : Type*} [MeasurableSpace Ξ] [MeasurableSpace A] {S : Set A}
    (hS : MeasurableSet S) (z₀ : S) (U : ℝ≥0 → Ξ → A) (t : ℝ≥0)
    (hU : Measurable (U t)) : Measurable (liveCarrierPath z₀ U t) := by
  have h := liveCarrierPath_measurable hS z₀ (fun _ => U t) (fun _ => hU) (t : ℝ)
  have he : liveCarrierPath z₀ (fun _ => U t) (t : ℝ) = liveCarrierPath z₀ U (t : ℝ) := by
    funext ω
    by_cases hm : U t ω ∈ S
    · have hm' : U (t:ℝ).toNNReal ω ∈ S := by simpa only [Real.toNNReal_coe] using hm
      apply Subtype.ext
      rw [liveCarrierPath_coe_of_mem z₀ (fun _ => U t) t ω hm,
        liveCarrierPath_coe_of_mem z₀ U t ω hm',Real.toNNReal_coe]
    · have hm' : U (t:ℝ).toNNReal ω ∉ S := by simpa only [Real.toNNReal_coe] using hm
      unfold liveCarrierPath
      rw [dite_eq_right hm,dite_eq_right hm']
  exact he ▸ h

section Unequal
variable {n : ℕ}
  (B : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {y : Fin (n+1) → ℝ} {E : ∀ j, ScalarInteriorExhaustion I (y j)}
  (F : ∀ j, ScalarInteriorFamily P (B (.inr j)) (hB (.inr j)) ℱ (hBa (.inr j)) (hind (.inr j))
    a (fun r => deriv a r-b r) (E j))
  (x : Fin (n+2) → I)
  (D : InteriorStageConstruction (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) F
    (InterlacingWallIndices.unequal (n+1)) x)

local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "Z" => (fun t ω =>
  (path F w x D.delta D.outer D.prefixes t ω,DualInterlacingClock.path F t ω))
local notation "τ" => lifetime F w x D.delta D.outer D.inner D.prefixes
local notation "live" => interlacingLiveSet {z | unequalInterlaces z.1 z.2} I I

local notation "K" => actualUnequalFellerBlockKernel (n := n+1) F₀ G₀ R hNull hc hk
local notation "Khat" => actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc kd

set_option maxHeartbeats 2200000 in
/-- The horizon-T Y-only tilted finite-dimensional law of the actual
nonregular reflected pair started at a deterministic live point. -/
theorem unequal_finite_laws_actual_Y_doob_nonregular_BC
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (hNullY : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    (hInd : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (h0 : ((fun i => (x i).val),y) ∈ live)
    (L kY : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ}
    (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (kY : ℝ)*ρ |s-r|)
    (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
    (hh : Measurable h) (hPosFin : ∀ z, 0 < h z ∧ h z < ∞)
    (hEigen : ∀ t z, ∫⁻ z', h z' ∂Khat t z = fellerDoobEigenvalue rate t * h z)
    (T : ℝ≥0) :
    let z₀ : live := ⟨_,h0⟩
    let η := fellerDoobEigenvalue rate
    let μ := nnrealKilledDoobMeasure P z₀ Z τ (h ∘ liveYProjection) η T
    ∃ M : MarkovTransitionFamily live,
      (∀ s t, M.kernel s t =
        actualUnequalFellerYDoobKernel F₀ G₀ R hNull hc hk hv hLower hUpper
          (min t T-min s T) (η (min t T-min s T)) h) ∧
      IsProbabilityMeasure μ ∧
      HasMarkovFiniteDimensionalLaws μ (fun t => liveCarrierPath z₀ Z (min t T : ℝ≥0))
        (Measure.dirac z₀) M := by
  intro z₀ η μ
  let _ (u : ℝ≥0) : IsFiniteKernel (K u) :=
    actualUnequalFellerBlockKernel_isFinite F₀ G₀ R hNull hc hk hv hLower hUpper u
  have hK₀ : K 0 = Kernel.id := by
    unfold actualUnequalFellerBlockKernel
    exact actualFellerBlockKernel_zero F₀ G₀ R hNull hc hk _ _ _
  have hKadd := actualUnequalFellerBlockKernel_add_of_nonregular_BC F₀ G₀ R hNull hc hk
    B hB ℱ hBa hind hv hLower hUpper hNullY hInd hcross hjoint L kY hb hρ hnoise
  have hh' : Measurable (h ∘ (liveYProjection : live → _)) := hh.comp measurable_liveYProjection
  have hPosFin' (z : live) : 0 < h (liveYProjection z) ∧ h (liveYProjection z) < ∞ :=
    hPosFin _
  have hEigen' (t : ℝ≥0) (z : live) : ∫⁻ z', h (liveYProjection z') ∂K t z =
      η t * h (liveYProjection z) :=
    eigen_comp_projection measurable_liveYProjection (K t) (Khat t)
      (actualUnequalFellerBlockKernel_project_y F₀ G₀ R hNull hc hk hv hLower hUpper t) hh (hEigen t) z
  have hη := fellerDoobEigenvalue_pos_finite rate
  have hη₀ := fellerDoobEigenvalue_zero rate
  have hηAdd := fellerDoobEigenvalue_add rate
  have hAd (t : ℝ≥0) : Measurable[ℱ t] (liveCarrierPath z₀ Z t) := by
    let : MeasurableSpace Ω := ℱ t
    apply measurable_liveCarrierPath_of_observation
      (interlacingLiveSet_measurableSet (isClosed_unequalInterlacing (n+1))
        R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed)
    exact ((path_adapted F w x D.delta D.outer D.prefixes t).measurable).prodMk
      ((DualInterlacingClock.path_adapted F t).measurable)
  have hτ (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} := by
    have he := (lifetime_isStoppingTime F w x D.delta D.outer D.inner D.prefixes) t
    simpa only [Set.compl_ofPred,not_le] using (ℱ.le t _ he).compl
  have hAt0 : ∀ᵐ ω ∂P, Z 0 ω = z₀.val := by
    apply Filter.Eventually.of_forall
    intro ω
    dsimp only [z₀]
    rw [path_initial F w x D.delta D.outer D.prefixes ω,DualInterlacingClock.path_initial F ω]
  have hAlive0 : ∀ᵐ ω ∂P, 0 < τ ω :=
    D.lifetime_eq.mono fun ω he => by
      rw [he]
      exact DualInterlacingClock.lifetime_pos F D.delta (D.delta_pos 0) (D.gap 0) ω
  have hT (s t : ℝ≥0) (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
      nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind (K (t-s)) :=
    unequal_killedLaw_eq_bind_block_of_nonregular_BC F₀ G₀ R hNull hc hk
      B hB ℱ hBa hind F x D hv hLower hUpper hNullY hInd hcross hjoint h0 hst A hA
  have hData := nnrealKilledDoobMeasure_finite_laws P z₀ Z τ ℱ hτ hAd K hK₀ hKadd
    (h ∘ liveYProjection) hh' hPosFin' η hη₀ hη hηAdd hEigen' hT
    (nnrealKilledCarrierMeasure_zero_eq_dirac P z₀ Z τ hAt0 hAlive0) T
  let H := hTransform_semigroup K η hh' hPosFin' hη hη₀ hηAdd hK₀ hKadd hEigen'
  let M := MarkovTransitionFamily.ofStoppedSemigroup (fun u => hTransform (K u) (η u) (h ∘ liveYProjection))
    H.2.1 H.1 H.2.2 T
  exact ⟨M,fun _ _ => rfl,hData.1,hData.2⟩

end Unequal

section Equal
variable {n : ℕ}
  (B : (Fin (n+1) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {y : Fin (n+1) → ℝ} {E : ∀ j, ScalarInteriorExhaustion I (y j)}
  (F : ∀ j, ScalarInteriorFamily P (B (.inr j)) (hB (.inr j)) ℱ (hBa (.inr j)) (hind (.inr j))
    a (fun r => deriv a r-b r) (E j))
  (x : Fin (n+1) → I)
  (D : InteriorStageConstruction (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) F
    (InterlacingWallIndices.equal (n+1)) x)

local notation "w" => InterlacingWallIndices.equal (n+1)
local notation "Z" => (fun t ω =>
  (path F w x D.delta D.outer D.prefixes t ω,DualInterlacingClock.path F t ω))
local notation "τ" => lifetime F w x D.delta D.outer D.inner D.prefixes
local notation "live" => interlacingLiveSet {z | equalInterlaces z.1 z.2} I I

local notation "K" => actualEqualFellerBlockKernel (n := n+1) F₀ G₀ R hNull hc hk
local notation "Khat" => actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc kd

set_option maxHeartbeats 2200000 in
/-- The horizon-T Y-only tilted finite-dimensional law of the actual
nonregular reflected pair started at a deterministic live point. -/
theorem equal_finite_laws_actual_Y_doob_nonregular_BC
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (hNullY : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    (hInd : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (h0 : ((fun i => (x i).val),y) ∈ live)
    (L kY : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ}
    (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (kY : ℝ)*ρ |s-r|)
    (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
    (hh : Measurable h) (hPosFin : ∀ z, 0 < h z ∧ h z < ∞)
    (hEigen : ∀ t z, ∫⁻ z', h z' ∂Khat t z = fellerDoobEigenvalue rate t * h z)
    (T : ℝ≥0) :
    let z₀ : live := ⟨_,h0⟩
    let η := fellerDoobEigenvalue rate
    let μ := nnrealKilledDoobMeasure P z₀ Z τ (h ∘ liveYProjection) η T
    ∃ M : MarkovTransitionFamily live,
      (∀ s t, M.kernel s t =
        actualEqualFellerYDoobKernel F₀ G₀ R hNull hc hk hv hLower hUpper
          (min t T-min s T) (η (min t T-min s T)) h) ∧
      IsProbabilityMeasure μ ∧
      HasMarkovFiniteDimensionalLaws μ (fun t => liveCarrierPath z₀ Z (min t T : ℝ≥0))
        (Measure.dirac z₀) M := by
  intro z₀ η μ
  let _ (u : ℝ≥0) : IsFiniteKernel (K u) :=
    actualEqualFellerBlockKernel_isFinite F₀ G₀ R hNull hc hk hv hLower hUpper u
  have hK₀ : K 0 = Kernel.id := by
    unfold actualEqualFellerBlockKernel
    exact actualFellerBlockKernel_zero F₀ G₀ R hNull hc hk _ _ _
  have hKadd := actualEqualFellerBlockKernel_add_of_nonregular_BC F₀ G₀ R hNull hc hk
    B hB ℱ hBa hind hv hLower hUpper hNullY hInd hcross hjoint L kY hb hρ hnoise
  have hh' : Measurable (h ∘ (liveYProjection : live → _)) := hh.comp measurable_liveYProjection
  have hPosFin' (z : live) : 0 < h (liveYProjection z) ∧ h (liveYProjection z) < ∞ :=
    hPosFin _
  have hEigen' (t : ℝ≥0) (z : live) : ∫⁻ z', h (liveYProjection z') ∂K t z =
      η t * h (liveYProjection z) :=
    eigen_comp_projection measurable_liveYProjection (K t) (Khat t)
      (actualEqualFellerBlockKernel_project_y F₀ G₀ R hNull hc hk hv hLower hUpper t) hh (hEigen t) z
  have hη := fellerDoobEigenvalue_pos_finite rate
  have hη₀ := fellerDoobEigenvalue_zero rate
  have hηAdd := fellerDoobEigenvalue_add rate
  have hAd (t : ℝ≥0) : Measurable[ℱ t] (liveCarrierPath z₀ Z t) := by
    let : MeasurableSpace Ω := ℱ t
    apply measurable_liveCarrierPath_of_observation
      (interlacingLiveSet_measurableSet (isClosed_equalInterlacing (n+1))
        R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed)
    exact ((path_adapted F w x D.delta D.outer D.prefixes t).measurable).prodMk
      ((DualInterlacingClock.path_adapted F t).measurable)
  have hτ (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} := by
    have he := (lifetime_isStoppingTime F w x D.delta D.outer D.inner D.prefixes) t
    simpa only [Set.compl_ofPred,not_le] using (ℱ.le t _ he).compl
  have hAt0 : ∀ᵐ ω ∂P, Z 0 ω = z₀.val := by
    apply Filter.Eventually.of_forall
    intro ω
    dsimp only [z₀]
    rw [path_initial F w x D.delta D.outer D.prefixes ω,DualInterlacingClock.path_initial F ω]
  have hAlive0 : ∀ᵐ ω ∂P, 0 < τ ω :=
    D.lifetime_eq.mono fun ω he => by
      rw [he]
      exact DualInterlacingClock.lifetime_pos F D.delta (D.delta_pos 0) (D.gap 0) ω
  have hT (s t : ℝ≥0) (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
      nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind (K (t-s)) :=
    equal_killedLaw_eq_bind_block_of_nonregular_BC F₀ G₀ R hNull hc hk
      B hB ℱ hBa hind F x D hv hLower hUpper hNullY hInd hcross hjoint h0 hst A hA
  have hData := nnrealKilledDoobMeasure_finite_laws P z₀ Z τ ℱ hτ hAd K hK₀ hKadd
    (h ∘ liveYProjection) hh' hPosFin' η hη₀ hη hηAdd hEigen' hT
    (nnrealKilledCarrierMeasure_zero_eq_dirac P z₀ Z τ hAt0 hAlive0) T
  let H := hTransform_semigroup K η hh' hPosFin' hη hη₀ hηAdd hK₀ hKadd hEigen'
  let M := MarkovTransitionFamily.ofStoppedSemigroup (fun u => hTransform (K u) (η u) (h ∘ liveYProjection))
    H.2.1 H.1 H.2.2 T
  exact ⟨M,fun _ _ => rfl,hData.1,hData.2⟩

end Equal

end InterlacingDiffusions.Stochastic.TwoLevelCompactStage
