module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointSupplied
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalSourceLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalKernelProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SuppliedKilledLawTransfer

/-! The checked two-wall unequal-size determinant is also the transition
of every supplied fixed-start SDER satisfying the original local equations. -/

@[expose] public section
noncomputable section

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2000000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage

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
  (z : ScalarTwoRegularSiegmundFamily.twoRegularUnequalBlockLiveSet l u (n+1))
  (S : SuppliedTwoRegularPredeathSystem P B hB ℱ hBa hind a b l u
    (InterlacingWallIndices.unequal (n+1)) z.val.1 z.val.2)

local notation "Q" => L.actualTwoRegularUnequalSemigroupKernel (n := n+1) hlu hNull₀ Lb hb R G hc
local notation "Y" => (fun (t : ℝ≥0) (ω : Ω) => (S.upper t ω,S.lower t ω))
local notation "w" => InterlacingWallIndices.unequal (n+1)

variable
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hInd : ∀ i : Fin (n+2), ∀ j : Fin (n+1),
    IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
  (hcross : ∀ i j : Fin (n+2) ⊕ Fin (n+1), i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
  (hjoint : ∀ i j : Fin (n+2) ⊕ Fin (n+1), i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
  (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) (Ioo l u))
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

include Dl Du hNull hInd hcross hjoint hyb hρ hNoise

/-- The supplied unequal-size SDER has the two-wall determinant
transition on every earlier event, with the original strict killing
time and any weakly interlacing live fixed start. -/
theorem suppliedFixedUnequalTwoRegular_killedLaw_eq_bind
    {s t : ℝ≥0} (hst : s ≤ t) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    nnrealKilledCarrierMeasure (P.restrict A₀) z Y S.lifetime t =
      (nnrealKilledCarrierMeasure (P.restrict A₀) z Y S.lifetime s).bind (Q (t-s)) := by
  rcases hst.eq_or_lt with rfl | hst
  · rw [tsub_self,actualTwoRegularUnequalSemigroupKernel_zero,Measure.id_comp]
  obtain ⟨hL,hU⟩ := InterlacingWallIndices.unequal_weak_incidence z.property.1
  obtain ⟨ER,F,A,hLife,hObs⟩ := S.exists_reference_agreement R hlu Dl Du hNull Lb Ly hb hyb hρ hNoise
    z.property.2.1 z.property.2.2.2 z.property.2.2.1 hL hU
  let τ := DualInterlacingClock.lifetime F A.delta
  let Z (t : ℝ≥0) (ω : Ω) := (path F w A.delta z.val.1 A.prefixes t ω,DualInterlacingClock.path F t ω)
  have hView : ∀ᵐ ω ∂P, ∀ v : ℝ≥0, (v : WithTop ℝ≥0) < τ ω → Y v ω = Z v ω := by
    filter_upwards [hObs] with ω h v hv
    exact Prod.ext (funext fun i => congrFun (h v hv) (.inl i))
      (funext fun j => congrFun (h v hv) (.inr j))
  have hEq (v : ℝ≥0) :
      nnrealKilledCarrierMeasure (P.restrict A₀) z Y S.lifetime v =
        nnrealKilledCarrierMeasure (P.restrict A₀) z Z τ v :=
    nnrealKilledCarrierMeasure_congr_live z hLife hView A₀ v (by
      simpa only [Real.toNNReal_coe] using
        (measurableSet_lt (f := fun _ : Ω => (v : WithTop ℝ≥0)) measurable_const
          (DualInterlacingClock.lifetime_isStoppingTime F A.delta).measurable'))
  have hSum : Sum.elim (fun i => B (.inl i)) (fun j => B (.inr j)) = B := by
    funext i
    cases i <;> rfl
  have hT := unequalTwoRegular_killedLaw_eq_bind L hlu hNull₀ Lb hb R Dl Du G hc F z.val.1 A
    hNull (by simpa only [hSum] using hcross) (by simpa only [hSum] using hjoint)
    hInd z.property.1 z.property.2.2.1 z.property.2.1 hst A₀ hA₀
  have hZ : unequalTwoRegularInitialState z.property.1 z.property.2.2.1 z.property.2.1
      (dual_starts_mem (ER := ER)) = z := Subtype.ext rfl
  rw [hEq t,hEq s,L.actualTwoRegularUnequalSemigroupKernel_pos hlu hNull₀ Lb hb R G hc
    (t-s) (tsub_pos_of_lt hst)]
  simpa only [hZ] using hT

/-- At every observation time the supplied killed marginal is the
determinant kernel started from the specified live pair. -/
theorem suppliedFixedUnequalTwoRegular_killedLaw_eq_kernel (t : ℝ≥0) :
    nnrealKilledCarrierMeasure P z Y S.lifetime t = Q t z := by
  have hInit : ∀ᵐ ω ∂P, Y 0 ω = z.val := by
    filter_upwards [S.upper_initial,S.lower_initial] with ω hX hY
    exact Prod.ext (funext hX) hY
  have hLive : ∀ᵐ ω ∂P, (0 : WithTop ℝ≥0) < S.lifetime ω := by
    filter_upwards [S.lower_death] with ω h
    by_contra! hD
    have he : S.lifetime ω = (0 : WithTop ℝ≥0) := le_antisymm hD bot_le
    exact (lt_irrefl (0 : ℝ≥0)) ((h 0 he).1)
  have h0 := nnrealKilledCarrierMeasure_zero_eq_dirac P z Y S.lifetime hInit hLive
  rcases eq_zero_or_pos t with rfl | ht
  · rw [NNReal.coe_zero,h0,actualTwoRegularUnequalSemigroupKernel_zero,Kernel.id_apply]
  have hT := suppliedFixedUnequalTwoRegular_killedLaw_eq_bind L hlu hNull₀ Lb hb R Dl Du G hc
    B hB ℱ hBa hind z S hNull hInd hcross hjoint Ly hyb hρ hNoise (s := 0)
    ht.le univ MeasurableSet.univ
  simp only [Measure.restrict_univ,NNReal.coe_zero,h0,tsub_zero] at hT
  exact hT.trans (Measure.dirac_bind (Kernel.measurable _) z)

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
