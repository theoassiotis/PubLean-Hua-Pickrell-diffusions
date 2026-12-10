module

public import InterlacingDiffusions.Stochastic.RandomInitialTwoLevelLampertiStopped
public import InterlacingDiffusions.Stochastic.CompleteFiltrationContinuousVersion
public import InterlacingDiffusions.Stochastic.LocalizedGeneratorIdentification
public import InterlacingDiffusions.Stochastic.StoppedWeightGeneratorMean

/-! The local smooth density generator at a deterministic strict start
is fixed by the true killed density martingale on the original pair. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic

private theorem continuous_unitItoGenerator_pair {J : Type*} [Fintype J] [DecidableEq J]
    {W : ((Unit ⊕ J) → ℝ) → ℝ} (hW : ContDiff ℝ 2 W) :
    Continuous (fun p : (J → ℝ) × ((Unit ⊕ J) → ℝ) => unitItoGenerator p.1 W p.2) := by
  unfold unitItoGenerator
  apply ((vectorPartial_continuous W hW (Sum.inl ())).comp continuous_snd).add
  apply continuous_finsetSum
  intro i _
  exact (((continuous_apply i).comp continuous_fst).mul
    ((vectorPartial_continuous W hW (Sum.inr i)).comp continuous_snd)).add
      (continuous_const.mul ((vectorSecondPartial_continuous W hW (Sum.inr i) (Sum.inr i)).comp continuous_snd))

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {mΩ : MeasurableSpace Ω} {n : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {walls : InterlacingWallIndices ι (Fin (n+1))}
  {Z : ℝ≥0 → Ω → (ι → ℝ) × (Fin (n+1) → ℝ)} {pL pU : ℝ≥0 → Ω → ι → ℝ}
  {τ : Ω → WithTop ℝ≥0}
  {C : TwoLevelInteriorPrefixData P ℱ XB hXB hXBa hindX YB hYB hYBa hindY a b I c walls Z pL pU τ}
  {j : ℕ} (S : TwoLevelLampertiPrefixData C j)

local notation "J" => (ι ⊕ Fin (n+1))
local notation "B" => Sum.elim XB YB

/-- Test the true density stopped in the smooth chart. Its mandatory
martingale normalization identifies the generator at the deterministic
starting state, with the same joint Brownian basis and reflection. -/
theorem TwoLevelLampertiPrefixData.initialWeightGenerator_eq_zero
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hcross : ∀ i j : J, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j : J, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω, B j t ω-B j s ω))
        inferInstance) (ℱ s) P)
    (ρ : Ω → ℝ≥0) (hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (hρpos : ∀ᵐ ω ∂P, 0 < ρ ω) (hCut : ∀ᵐ ω ∂P, ρ ω ≤ C.clock j ω)
    (T : ℝ≥0) (hT : 0 < T)
    (W : ((Unit ⊕ J) → ℝ) → ℝ) (hW : ContDiff ℝ 2 W) (M : ℝ≥0)
    (hBound : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i,
      ‖vectorPartial W (Sum.inr i) (timeSpaceState S.path t ω)‖ ≤ (M : ℝ))
    (hUpperZero : ∀ (i : ι) v, vectorPartial W (Sum.inr (Sum.inl i)) v = 0)
    (D : ℝ≥0 → Ω → ℝ) (hD : Martingale D ℱ P) (hD0 : D 0 =ᵐ[P] 1)
    (hDT : 0 ≤ᵐ[P] D T)
    (hQ : IsProbabilityMeasure (P.withDensity (fun ω => ENNReal.ofReal (D T ω))))
    (hDr : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ContinuousAt (fun s => D s ω) t)
    (hRep : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, D t ω = W (timeSpaceState S.path t ω))
    (d : ℝ) (hd : ∀ᵐ ω ∂P, unitItoGenerator (S.drift 0 ω) W (timeSpaceState S.path 0 ω) = d) :
    d = 0 := by
  let A (t : ℝ≥0) (ω : Ω) :=
    unitItoGenerator (S.drift (min t (ρ ω)) ω) W (timeSpaceState S.path (min t (ρ ω)) ω)
  have hAeq (t : ℝ≥0) (ω : Ω) (ht : t ≤ ρ ω) :
      A t ω = unitItoGenerator (S.drift t ω) W (timeSpaceState S.path t ω) := by simp [A,min_eq_left ht]
  have hRaw : StronglyAdapted ℱ (fun t ω => unitItoGenerator (S.drift t ω) W (timeSpaceState S.path t ω)) := by
    intro t
    exact (continuous_unitItoGenerator_pair hW).comp_stronglyMeasurable
      ((S.drift_adapted t).prodMk (timeSpaceState_stronglyAdapted ℱ S.path S.path_adapted t))
  have hRawC (ω : Ω) : Continuous (fun t => unitItoGenerator (S.drift t ω) W (timeSpaceState S.path t ω)) :=
    (continuous_unitItoGenerator_pair hW).comp ((S.drift_continuous ω).prodMk
      (timeSpaceState_continuous S.path ω (S.path_continuous ω)))
  have hAa : StronglyAdapted ℱ A :=
    stronglyAdapted_min_stop_of_ae_continuous hNull hRaw (Eventually.of_forall hRawC) 0 ρ hρ
  have hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω) :=
    Eventually.of_forall fun ω => (hRawC ω).comp (continuous_id.min continuous_const)
  apply initialGenerator_eq_zero_of_stopped_mean_zero hNull T hT ρ hρ hρpos A hAa hAc d
    (hd.mono fun ω hw => (hAeq 0 ω bot_le).trans hw)
  intro σ hσ hσT hσρ
  have hB (i : J) : IsBrownianReal (B i) P := by cases i <;> first | exact hXB _ | exact hYB _
  have hBa (i : J) : StronglyAdapted ℱ (B i) := by cases i <;> first | exact hXBa _ | exact hYBa _
  have hind (i : J) (s t : ℝ≥0) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P := by
    cases i <;> first | exact hindX _ s t hst | exact hindY _ s t hst
  have hXstop := stronglyAdapted_min_stop_of_ae_continuous hNull S.path_adapted
    (Eventually.of_forall S.path_continuous) 0 σ hσ
  have hBstop (i : J) := stronglyAdapted_min_stop_of_ae_continuous hNull (hBa i) (hB i).cont 0 σ hσ
  have hNC : ∀ᵐ ω ∂P, ∀ i,
      (fun t => vectorPartial W (Sum.inr i) (timeSpaceState S.path t ω))
        =ᵐ[(S.lowerPush i ω).measure.restrict (Icc 0 (σ ω))] (fun _ => 0) ∧
      (fun t => vectorPartial W (Sum.inr i) (timeSpaceState S.path t ω))
        =ᵐ[(S.upperPush i ω).measure.restrict (Icc 0 (σ ω))] (fun _ => 0) := by
    apply Eventually.of_forall
    intro ω i
    cases i with
    | inl i => exact ⟨Eventually.of_forall fun t => hUpperZero i _,Eventually.of_forall fun t => hUpperZero i _⟩
    | inr i =>
      simp only [(S.lowerRow_pushes_zero i ω).1,(S.lowerRow_pushes_zero i ω).2,
        StieltjesFunction.measure_zero,Measure.restrict_zero,ae_zero,Filter.EventuallyEq,Filter.eventually_bot,true_and]
  have h := unitWeight_stopped_generator_mean_zero B hB hBa hind hcross hjoint σ hσ T hσT S.path S.drift
    hXstop (Eventually.of_forall (S.stopped_path_continuous (ρ := σ))) hBstop
    (fun i => Eventually.of_forall (S.drift_integrableOn (ρ := σ) i)) S.lowerPush S.upperPush
    (fun i => Eventually.of_forall fun ω => continuous_stoppedStieltjes _ (S.lower_continuous i ω) _)
    (fun i => Eventually.of_forall fun ω => continuous_stoppedStieltjes _ (S.upper_continuous i ω) _)
    (fun i => Eventually.of_forall (S.lower_zero i)) (fun i => Eventually.of_forall (S.upper_zero i))
    (S.stopped_regulator_adapted hσ)
    (S.stopped_equation (hCut.mono fun ω h => (hσρ ω).trans h)) W hW M
    (hBound.mono fun ω he t ht => he t (ht.trans (hσρ ω))) hNC D hD hD0 hDT hQ
    (hDr.mono fun ω he => (he (σ ω) (hσρ ω)).continuousWithinAt)
    (hRep.mono fun ω he t ht => he t (ht.trans (hσρ ω)))
  have he (ω : Ω) : (∫ t in Ioc (0 : ℝ) (σ ω : ℝ), A t.toNNReal ω) =
      ∫ r in Ioc (0 : ℝ) (σ ω : ℝ), unitItoGenerator (S.drift r.toNNReal ω) W (timeSpaceState S.path r.toNNReal ω) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    exact hAeq t.toNNReal ω ((Real.toNNReal_le_iff_le_coe.mpr ht.2).trans (hσρ ω))
  simpa only [he] using h

end InterlacingDiffusions.Stochastic
