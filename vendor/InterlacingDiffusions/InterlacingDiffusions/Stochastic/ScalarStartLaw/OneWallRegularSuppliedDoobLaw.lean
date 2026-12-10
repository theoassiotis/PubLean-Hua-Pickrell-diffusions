module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedRandomFibreLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularNormalizedKernel
public import InterlacingDiffusions.Stochastic.RandomInitialJointMarkov
public import InterlacingDiffusions.Kernel.KilledDoobPhysicalUpper

/-! The finite-horizon joint Doob law of the actual supplied regular
unequal system, with a measurable position representative on its own basis. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw

variable {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {mΩ₀ : MeasurableSpace Ω₀}
  {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion I isLower wall} {E₀ : ScalarInteriorExhaustion I c}
  (X₀ : OneWallLifetimeKernelFamily a b W hB₀ ℱ₀ hB₀a hind₀)
  (Y₀ : LifetimeScalarKernelFamily a (fun r => deriv a r-b r) E₀ hB₀ ℱ₀ hB₀a hind₀)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
    else scalarFellerLowerSigma a b I c k q₀.val = ⊤)
  {n : ℕ}
  (B : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ)
  (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)

local notation "weak" => {z : (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ) | unequalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak (insert wall I) I
local notation "w" => InterlacingWallIndices.unequal (n+1)
local notation "Q" => actualOneWallUnequalSemigroupKernel (n := n)
  X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise u v

variable (x : interiorStrictChamber I (n+2)) (initialFibre : Ω → StrictUnequalInitialFibre x)
  (z₀ : interlacingLiveSet
    {p : (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ) | unequalInterlaces p.1 p.2} (insert wall I) I)
  (S : SuppliedOneWallPredeathSystem P B hB ℱ hBa hind a b I
    (InterlacingWallIndices.unequal (n+1)) isLower wall x.val (fun ω => (initialFibre ω).val))
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hInd : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
  (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
  (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
  (hInit : Measurable[ℱ 0] initialFibre)
  (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)

local notation "Y" => interiorStrictChamber I (n+1)
local notation "Kdual" => actualFellerKMKernel (n := n+1) Y₀ R.dual hNull₀ hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))

variable (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞)

local notation "hf" => h ∘ (liveYProjection : Live → Y)
local notation "η" => fellerDoobEigenvalue rate
local notation "Qh" => X₀.actualOneWallUnequalYDoobKernel (n := n) Y₀ R D hNull₀ hc hk
  L hb hρ hNoise q₀ u v huv hSigma
local notation "ν" => nnrealKilledRandomInitialDoobMeasure P z₀ S.observation S.lifetime hf η
local notation "ι" => Fin (n+2) ⊕ Fin (n+1)

/-- Genuine strict survival places the entire supplied observation in the
half-closed live carrier, simultaneously before the lower death. -/
theorem suppliedUnequalRegular_live_carrier :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < S.lifetime ω → S.observation t ω ∈ Live := by
  filter_upwards [S.lower_live,S.upper_live,S.ranked_incidence] with ω hY hX hInc t ht
  have ⟨hy,hMono,_⟩ := hY t ht
  have ⟨hL,hU⟩ := hInc t ht
  exact ⟨InterlacingWallIndices.unequalInterlaces_of_incidence
    (S.upper t ω) (S.lower t ω) hL hU,hMono,hX t ht,hy⟩

include q₀ huv hSigma hNull hInd hcross hjoint hInit hyb in
set_option maxHeartbeats 2650000 in
/-- On the original supplied basis, the literal lower-weight likelihood
gives a probability with the original initial pair law. Its capped joint
observation agrees with the genuine supplied coordinates through the
horizon and has the actual elapsed Doob block transitions. -/
theorem suppliedFibreUnequalRegularDoob_joint_natural_markov
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = η t * h y)
    (T : ℝ≥0) :
    IsProbabilityMeasure (ν T) ∧
    (∀ s, s ≤ T → ∀ A, MeasurableSet[ℱ s] A → ν T A = ν s A) ∧
    ∃ (Obs : ℝ≥0 → Ω → Live) (M : MarkovTransitionFamily Live)
      (hObs : ∀ t, StronglyMeasurable (Obs t)),
      (∀ᵐ ω ∂ν T, (T : WithTop ℝ≥0) < S.lifetime ω ∧
        ∀ t : ℝ≥0, (Obs t ω).val = S.observation (min t T) ω) ∧
      (ν T).map (Obs 0) = P.map (fun ω =>
        regularStrictFibrePair (wall := wall) x R.ordConnected (initialFibre ω)) ∧
      (∀ s t, M.kernel s t = Qh (min t T - min s T) (η (min t T - min s T)) h) ∧
      HasNaturalMarkovProperty (ν T) Obs hObs M := by
  let y := fun ω => (initialFibre ω).val
  have hy : ∀ ω, StrictMono (y ω) := fun ω => (initialFibre ω).strictMono
  have hs : ∀ ω, unequalInterlaces x.val (y ω) := fun ω => (initialFibre ω).interlaces
  have hya : StronglyMeasurable[ℱ 0] y :=
    (measurable_subtype_coe.comp hInit).stronglyMeasurable
  obtain ⟨U⟩ := exists_unequalInitialCharts R.ordConnected E₀ x
  let E := U.dual
  have hG (i : Fin (n+1)) : Nonempty (RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i))
      ℱ (hBa (.inr i)) (hind (.inr i)) a (fun z => deriv a z-b z) E (fun ω => y ω i)) :=
    exists_randomInitialInteriorFamily_yw (hB (.inr i)) ℱ (hBa (.inr i)) (hind (.inr i))
      (fun N _ => hNull N) R.dual Ly hyb hρ 2 (sqrt_two_noise_bound hNoise) E _
      ((continuous_apply i).comp_stronglyMeasurable hya) (fun ω => U.lower_mem_dual 0 (initialFibre ω) i)
  let G := fun i => (hG i).some
  obtain ⟨A'⟩ := exists_suppliedRandomStageConstruction S G hy (fun N _ => hNull N) Ly hyb hρ hNoise
  let C : CommonLowerCharts n isLower wall E x.val :=
    (exists_charts (fun _ : Fin (n+1) => E) x.val R.ordConnected
      (OneWallLifetimeKernelFamily.physicalWall_mem_closure (W := W)) (fun z hz => W.strict_side_of_mem R.ordConnected D.endpoint_outside hz)
      (fun i => mem_insert_of_mem wall (x.property.2 i))).some
  let Z := A'.observation
  let τ := S.lifetime
  have hEq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → S.observation t ω = Z t ω :=
    (A'.observation_eq_supplied_predeath C hy).mono fun _ h t ht => (h t ht).symm
  have hνEq (T : ℝ≥0) : ν T = nnrealKilledRandomInitialDoobMeasure P z₀ Z τ hf η T :=
    nnrealKilledRandomInitialDoobMeasure_congr_live z₀ (EventuallyEq.rfl) hEq hf η T
  have hτ (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} :=
    measurableSet_lt measurable_const S.lifetime_isStoppingTime.measurable'
  have hCar : MeasurableSet (Live : Set ((Fin (n+2) → ℝ) × (Fin (n+1) → ℝ))) :=
    OneWallLifetimeKernelFamily.measurableSet_oneWallBlockLiveCarrier (wall := wall)
      weak R.isOpen (isClosed_unequalInterlacing (n+1))
  have hAdapt (t : ℝ≥0) : Measurable[ℱ t] (liveCarrierPath z₀ Z t) :=
    @liveCarrierPath_measurable_at Ω _ (ℱ t) _ _ hCar z₀ Z t (A'.observation_adapted t).measurable
  have hKilled (A : Set Ω) (t : ℝ≥0) :
      nnrealKilledCarrierMeasure (P.restrict A) z₀ S.observation τ t =
        nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t :=
    nnrealKilledCarrierMeasure_congr_live z₀ (EventuallyEq.rfl) hEq A t
      (by simpa only [Real.toNNReal_coe] using hτ t)
  have hStep (s t : ℝ≥0) (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
      nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ t =
        (nnrealKilledCarrierMeasure (P.restrict A) z₀ Z τ s).bind (Q (t-s)) := by
    rw [← hKilled A t,← hKilled A s]
    exact suppliedRandomUnequalRegular_killedLaw_eq_bind_of_stages X₀ Y₀ R D hNull₀ hc hk
      L hb hρ hNoise q₀ u v huv hSigma B hB ℱ hBa hind z₀ S hInd hcross hjoint A' C hy hs hst.le A hA
  have hZero : P.map (liveCarrierPath z₀ Z 0) =
      P.map (fun ω => regularStrictFibrePair (wall := wall) x R.ordConnected (initialFibre ω)) := by
    have h₀ := suppliedFibreUnequalRegular_killedLaw_zero R B hB ℱ hBa hind x initialFibre z₀ S univ
    have hK := hKilled univ 0
    simp only [NNReal.coe_zero,Measure.restrict_univ] at hK h₀
    have hZ₀ := hK.symm.trans h₀
    have hAlive : ∀ᵐ ω ∂P, ω ∈ {ω | ((0 : ℝ).toNNReal : WithTop ℝ≥0) < τ ω} :=
      S.ae_lifetime_pos.mono fun _ h => by simpa only [mem_ofPred_eq,Real.toNNReal_zero,WithTop.coe_zero] using h
    unfold nnrealKilledCarrierMeasure at hZ₀
    rw [Measure.restrict_eq_self_of_ae_mem hAlive] at hZ₀
    exact hZ₀
  let _ (t : ℝ≥0) : IsFiniteKernel (Q t) :=
    X₀.actualOneWallUnequalSemigroupKernel_isFinite Y₀ R D hNull₀ hc hk L hb hρ hNoise q₀ u v huv hSigma t
  have hJointEigen (t : ℝ≥0) (z : Live) : ∫⁻ z', hf z' ∂Q t z = η t * hf z :=
    eigen_comp_projection measurable_liveYProjection (Q t) (Kdual t)
      (X₀.actualOneWallUnequalSemigroupKernel_project_y Y₀ R D hNull₀ hc hk L hb hρ hNoise
        u v q₀ huv hSigma t) hh (hEigen t) z
  have hK₀ := actualOneWallUnequalSemigroupKernel_zero (n := n) X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise u v
  have hKadd := actualOneWallUnequalSemigroupKernel_add (n := n) X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
    q₀ u v huv hSigma
  have hHm : Measurable hf := hh.comp measurable_liveYProjection
  have hHf (z : Live) : 0 < hf z ∧ hf z < ∞ := hPosFin _
  have hMart := nnrealKilledRandomInitialDoobMeasure_consistent P z₀ Z τ ℱ hτ hAdapt
    Q hf hHm hHf η (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_add rate) hJointEigen hStep
  have hMarkov := nnrealKilledRandomInitialDoobMeasure_joint_natural_markov P z₀ Z τ ℱ
    hτ hAdapt Q hK₀ hKadd hf hHm hHf η (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_pos_finite rate)
    (fellerDoobEigenvalue_add rate) hJointEigen hStep S.ae_lifetime_pos T
  rw [← hνEq T] at hMarkov
  obtain ⟨hProb,hInitLaw,M,hObs,hM,hNatur⟩ := hMarkov
  refine ⟨hProb,?_,fun t => liveCarrierPath z₀ Z (min t T : ℝ≥0),M,hObs,?_,hInitLaw.trans hZero,hM,hNatur⟩
  · intro s hst A hA
    rw [hνEq T,hνEq s]
    exact hMart s T hst A hA
  have hAC : ν T ≪ P := withDensity_absolutelyContinuous _ _
  have hSurv : ∀ᵐ ω ∂ν T, (T : WithTop ℝ≥0) < τ ω :=
    (ae_survives_under_nnrealKilledRandomInitialDoobMeasure P z₀ S.observation τ hf η T (hτ T)).mono
      fun _ h => h T le_rfl
  filter_upwards [hSurv,hAC.ae_le hEq,hAC.ae_le
    (suppliedUnequalRegular_live_carrier B hB ℱ hBa hind x initialFibre S)] with ω hSurvω he hLive
  refine ⟨hSurvω,fun t => ?_⟩
  have ht := (WithTop.coe_le_coe.mpr (min_le_right t T)).trans_lt hSurvω
  have hm : Z ((min t T : ℝ≥0) : ℝ).toNNReal ω ∈ Live := by
    rw [Real.toNNReal_coe,← he (min t T) ht]
    exact hLive (min t T) ht
  rw [liveCarrierPath_coe_of_mem _ _ _ _ hm,Real.toNNReal_coe,← he (min t T) ht]

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
