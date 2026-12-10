module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointRandomSupplied
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointRandomSourceLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularRandomInitialFibre
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedKilledLawTransfer

/-! The original supplied strict-fibre random-start two-wall SDER has
the block transitions on its own Brownian basis. -/

@[expose] public section
noncomputable section

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2000000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage

open ScalarStartLaw ScalarTwoRegularSiegmundFamily

variable {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {mΩ₀ : MeasurableSpace Ω₀}
  {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {E₀ : ScalarTwoRegularExtension a b l u}
  (L : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hB₀a hind₀ E₀)
  (hlu : l < u) (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (Dl : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Du : ScalarRegularEndpointLimits a b (Ioo l u) u)
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E₀.diffusion E₀.dualDrift D hB₀ ℱ₀ hB₀a hind₀)
  (hc : c ∈ Ioo l u)
  {n : ℕ} (B : (Fin (n+2) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ)
  (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  (x : interiorStrictChamber (Ioo l u) (n+2)) (initialFibre : Ω → StrictUnequalInitialFibre x)
  (z₀ : ScalarTwoRegularSiegmundFamily.twoRegularUnequalBlockLiveSet l u (n+1))
  (S : SuppliedTwoRegularRandomPredeathSystem P B hB ℱ hBa hind a b l u
    (InterlacingWallIndices.unequal (n+1)) x.val (fun ω => (initialFibre ω).val))

local notation "Q" => L.actualTwoRegularUnequalSemigroupKernel (n := n+1) hlu hNull₀ Lb hb R G hc
local notation "Y" => S.observation
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)
local notation "w" => InterlacingWallIndices.unequal (n+1)

variable
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hInd : ∀ i : Fin (n+2), ∀ j : Fin (n+1),
    IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
  (hcross : ∀ i j : Fin (n+2) ⊕ Fin (n+1), i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
  (hjoint : ∀ i j : Fin (n+2) ⊕ Fin (n+1), i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
  (hInit : Measurable[ℱ 0] initialFibre)
  (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) (Ioo l u))
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

include Dl Du hNull hInd hcross hjoint hInit hyb hρ hNoise

/-- The actual supplied strict-fibre SDER has the same two-wall killed
block transition on every earlier event, at all elapsed times. -/
theorem suppliedRandomUnequalTwoRegular_killedLaw_eq_bind
    {s t : ℝ≥0} (hst : s ≤ t) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    nnrealKilledCarrierMeasure (P.restrict A₀) z₀ Y S.lifetime t =
      (nnrealKilledCarrierMeasure (P.restrict A₀) z₀ Y S.lifetime s).bind (Q (t-s)) := by
  rcases hst.eq_or_lt with rfl | hst
  · rw [tsub_self,actualTwoRegularUnequalSemigroupKernel_zero,Measure.id_comp]
  let y := fun ω => (initialFibre ω).val
  have hy : ∀ ω, StrictMono (y ω) := fun ω => (initialFibre ω).strictMono
  have hya : StronglyMeasurable[ℱ 0] y :=
    (measurable_subtype_coe.comp hInit).stronglyMeasurable
  obtain ⟨U⟩ := exists_unequalInitialCharts R.ordConnected D x
  have hGL (i : Fin (n+1)) : Nonempty (RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i))
      ℱ (hBa (.inr i)) (hind (.inr i)) a (fun r => deriv a r-b r) U.dual (fun ω => y ω i)) :=
    exists_randomInitialInteriorFamily_yw (hB (.inr i)) ℱ (hBa (.inr i)) (hind (.inr i))
      (fun N _ => hNull N) R.dual Ly hyb hρ 2 (sqrt_two_noise_bound hNoise) U.dual _
      ((continuous_apply i).comp_stronglyMeasurable hya)
      (fun ω => U.lower_mem_dual 0 (initialFibre ω) i)
  let Rlow (i : Fin (n+1)) : RandomInitialInteriorFamily P (B (.inr i)) (hB (.inr i))
      ℱ (hBa (.inr i)) (hind (.inr i)) a (fun r => deriv a r-b r) U.dual (fun ω => y ω i) :=
    (hGL i).some
  obtain ⟨A⟩ := exists_stageConstruction
    (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i))
    Rlow w x.val R hlu Dl Du hNull Lb hb hy (fun i => Ioo_subset_Icc_self (x.property.2 i))
    (fun ω => (initialFibre ω).weak_incidence.1) (fun ω => (initialFibre ω).weak_incidence.2)
  obtain ⟨hLife,hObs⟩ :=
    supplied_predeath_agreement S Rlow A R hlu Dl Du Lb Ly hb hyb hρ hNoise hy (fun N _ => hNull N)
  let τ := RandomInitialDualClock.lifetime Rlow
  let Z := StageConstruction.observation Rlow w x.val A
  have hEq (v : ℝ≥0) :
      nnrealKilledCarrierMeasure (P.restrict A₀) z₀ Y S.lifetime v =
        nnrealKilledCarrierMeasure (P.restrict A₀) z₀ Z τ v :=
    nnrealKilledCarrierMeasure_congr_live z₀ hLife hObs A₀ v (by
      simpa only [Real.toNNReal_coe] using
        (measurableSet_lt (f := fun _ : Ω => (v : WithTop ℝ≥0)) measurable_const
          (RandomInitialDualClock.lifetime_isStoppingTime Rlow).measurable'))
  have hSum : Sum.elim (fun i => B (.inl i)) (fun j => B (.inr j)) = B := by
    funext i
    cases i <;> rfl
  rw [hEq t,hEq s]
  exact unequal_killedLaw_eq_bind L hlu hNull₀ Lb hb R G hc Rlow x.val A
    hy hInd (by simpa only [hSum] using hcross) (by simpa only [hSum] using hjoint) z₀ hst A₀ hA₀

omit Dl Du hNull hInd hcross hjoint hInit hyb hρ hNoise in
/-- The supplied lifetime is positive at the original strict-fibre start,
and its time-zero killed law is exactly the initial pair law. -/
theorem suppliedRandomUnequalTwoRegular_killedLaw_zero (A₀ : Set Ω) :
    nnrealKilledCarrierMeasure (P.restrict A₀) z₀ Y S.lifetime 0 =
      (P.restrict A₀).map (fun ω => twoRegularStrictFibrePair x (initialFibre ω)) := by
  have hLife : ∀ᵐ ω ∂P, (0 : WithTop ℝ≥0) < S.lifetime ω := by
    filter_upwards [S.lower_death] with ω h
    by_contra! hD
    have he : S.lifetime ω = (0 : WithTop ℝ≥0) := le_antisymm hD bot_le
    exact (lt_irrefl (0 : ℝ≥0)) ((h 0 he).1)
  have hl : ∀ᵐ ω ∂P.restrict A₀, ω ∈ {ω | ((0 : ℝ).toNNReal : WithTop ℝ≥0) < S.lifetime ω} :=
    (ae_restrict_of_ae hLife).mono fun _ h => by simpa only [mem_ofPred_eq,Real.toNNReal_zero,WithTop.coe_zero] using h
  unfold nnrealKilledCarrierMeasure
  rw [Measure.restrict_eq_self_of_ae_mem hl]
  apply Measure.map_congr
  filter_upwards [ae_restrict_of_ae S.upper_initial,ae_restrict_of_ae S.lower_initial] with ω hX hY
  have he : Y 0 ω = (x.val,(initialFibre ω).val) := Prod.ext (funext hX) hY
  have hObs : Y (0 : ℝ).toNNReal ω ∈ Live := by
    rw [Real.toNNReal_zero,he]
    exact (twoRegularStrictFibrePair x (initialFibre ω)).property
  apply Subtype.ext
  rw [liveCarrierPath_coe_of_mem _ _ _ _ hObs,Real.toNNReal_zero,he]
  rfl

/-- At any deterministic time, the supplied killed law is the actual
strict-fibre initial pair law followed by the two-wall kernel. -/
theorem suppliedRandomUnequalTwoRegular_killedLaw_eq_initial_bind (t : ℝ≥0) :
    nnrealKilledCarrierMeasure P z₀ Y S.lifetime t =
      (P.map (fun ω => twoRegularStrictFibrePair x (initialFibre ω))).bind (Q t) := by
  have h := suppliedRandomUnequalTwoRegular_killedLaw_eq_bind L hlu hNull₀ Lb hb R Dl Du G hc
    B hB ℱ hBa hind x initialFibre z₀ S hNull hInd hcross hjoint hInit Ly hyb hρ hNoise
    (show (0 : ℝ≥0) ≤ t from bot_le) univ MeasurableSet.univ
  have h0 := suppliedRandomUnequalTwoRegular_killedLaw_zero B hB ℱ hBa hind x initialFibre z₀ S univ
  simp only [Measure.restrict_univ,tsub_zero,NNReal.coe_zero] at h
  rw [Measure.restrict_univ] at h0
  exact h.trans (congrArg (fun μ => μ.bind (Q t)) h0)

end InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
