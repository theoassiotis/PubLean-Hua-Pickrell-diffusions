module

public import InterlacingDiffusions.Stochastic.TwoLevelInteriorKilledLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYConditionalTransition
public import InterlacingDiffusions.Stochastic.GreaterYCompactStageConditionalMean
public import InterlacingDiffusions.Kernel.KilledDoobTransition

/-! The actual reflected diffusion with an additional lower coordinate
has the literal opposite unequal block as its live killed transition. -/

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
variable {n : ℕ}
  (B : (Fin (n+1) ⊕ Fin (n+2)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {y : Fin (n+2) → ℝ} {E : ∀ j, ScalarInteriorExhaustion I (y j)}
  (F : ∀ j, ScalarInteriorFamily P (B (.inr j)) (hB (.inr j)) ℱ (hBa (.inr j)) (hind (.inr j))
    a (fun r => deriv a r-b r) (E j))
  (x : Fin (n+1) → I)
  (D : InteriorStageConstruction (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) F
    (InterlacingWallIndices.greaterY (n+1)) x)

local notation "w" => (InterlacingWallIndices.greaterY (n+1))
local notation "Z" => (fun t ω =>
  (path F w x D.delta D.outer D.prefixes t ω,DualInterlacingClock.path F t ω))
local notation "τ" => lifetime F w x D.delta D.outer D.inner D.prefixes
local notation "weak" => {z : (Fin (n+1) → ℝ) × (Fin (n+2) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "live" => interlacingLiveSet weak I I
local notation "r" => greaterYFlowRankEquiv (n+1)
local notation "K" => actualGreaterYFellerBlockKernel F₀ G₀ R hNull hc hk

private theorem greaterY_weak_of_incidence (u : Fin (n+1) → ℝ) (v : Fin (n+2) → ℝ)
    (hl : ∀ i j, (w).lower i = some j → v j ≤ u i)
    (hu : ∀ i j, (w).upper i = some j → u i ≤ v j) : (u,v) ∈ weak :=
  InterlacingWallIndices.greaterY_weak_incidence_iff.mpr ⟨hl,hu⟩

private theorem greaterY_strict_of_incidence (u : Fin (n+1) → ℝ) (v : Fin (n+2) → ℝ)
    (hl : ∀ i j, (w).lower i = some j → v j < u i)
    (hu : ∀ i j, (w).upper i = some j → u i < v j) : StrictMono (Sum.elim u v ∘ r) :=
  strictMono_greaterYFlowRankEquiv u v (fun i => ⟨hl i i.castSucc rfl,hu i i.succ rfl⟩)

include R hc hk in
/-- One full-probability event identifies the opposite unequal clock at
every time with survival of the autonomous lower row before collision. -/
theorem greaterY_lt_lifetime_iff_no_lower_collision_of_both_primalN
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperN a b I c k v = ⊤) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω ↔
      ω ∉ collisionEvent (DualInterlacingClock.path F) t := by
  have hAlive : ∀ᵐ ω ∂P, ∀ i, (F i).lifetime ω = ⊤ := by
    apply ae_all_iff.mpr
    intro i
    have hkD : 0 < 1/(a c*k) := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
    exact (F i).lifetime_eq_top_ae_of_both_fellerSigma_eq_top R.dual hc hkD hv
      ((R.dual_fellerLowerSigma_eq_lowerN hc hk hv).trans hLower)
      ((R.dual_fellerUpperSigma_eq_upperN hc hk hv).trans hUpper)
  filter_upwards [D.lifetime_eq,hAlive,
    DualInterlacingClock.lt_lifetime_iff_no_collision F D.delta D.delta_pos D.delta_limit D.gap]
    with ω hEq hA hC t
  rw [hEq,hC t]
  simp only [hA,WithTop.coe_lt_top,implies_true,and_true]

set_option maxHeartbeats 2000000 in
/-- Earlier-event conditional law for the constructed opposite unequal
reflected system, under the two actual primal nonentrance conditions. -/
theorem greaterY_killedLaw_eq_bind_block_of_both_primalN
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperN a b I c k v = ⊤)
    (hInd : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (h0 : ((fun i => (x i).val),y) ∈ live)
    {s t : ℝ≥0} (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    nnrealKilledCarrierMeasure (P.restrict A) (⟨_,h0⟩ : live) Z τ t =
      (nnrealKilledCarrierMeasure (P.restrict A) (⟨_,h0⟩ : live) Z τ s).bind
        (K (t-s)) := by
  obtain ⟨hτ,hZ,_,hLive,_⟩ := InteriorStageConstruction.rankedKilledObservationFacts
    B hB ℱ hBa hind F w x D R hInd r
    weak greaterY_weak_of_incidence greaterY_strict_of_incidence
  have hX := D.patch.mono fun ω h j u hu i => (h j u hu i).1
  have ht : 0 < t := lt_of_le_of_lt bot_le hst
  have hStrict := ae_strict_sourceRank_before_lifetime F w x D.delta D.outer D.inner D.prefixes
    R D.padded D.y_inside D.delta_pos D.gap hInd ht (hX.mono fun _ h j => h j t) r
    greaterY_strict_of_incidence
  apply nnrealKilledCarrierMeasure_eq_bind_actualGreaterYFellerBlock_of_conditional_mean
    F₀ G₀ R hNull hc hk ⟨_,h0⟩ Z τ hτ hZ hLive hst A hStrict _ hv hLower hUpper
  intro L hK hKI f _ ε hε
  let _ : CompactSpace L := isCompact_iff_compactSpace.mp hK
  let _ : IsFiniteMeasure (rankedCompactTerminalMeasure L) := rankedCompactTerminalMeasure_isFinite hK
  let ranks (i : Fin (n+1)) (j : Fin (n+2)) :=
    flowRankShift (fun u => ((r).symm u).val) (.inl i) (.inr j)
  have hRank : ∀ i j, ranks i j ∈ Icc 0 1 := by
    intro i j
    unfold ranks flowRankShift
    split <;> norm_num
  exact actual_killed_block_setIntegral_increment_zero_of_both_primalN
    F₀ G₀ R hNull hc hk B hB ℱ hBa hind F w x D.delta D.outer D.inner D.prefixes
    D.patch D.delta_pos D.gap D.x_inside D.padded D.y_inside hv hLower hUpper D.delta_limit
    D.clock_mono D.lifetime_eq hcross hjoint (rankedCompactTerminalMeasure L) ranks hRank
    (fun z i => rankedCompactTerminalCoord hKI z ((r).symm (.inl i)))
    (fun z j => rankedCompactTerminalCoord hKI z ((r).symm (.inr j)))
    (fun i => rankedCompactTerminalCoord_continuous hKI ((r).symm (.inl i)))
    (fun j => rankedCompactTerminalCoord_continuous hKI ((r).symm (.inr j)))
    (fun z => f z.val) (f.continuous.comp continuous_subtype_val)
    ((t:ℝ)+ε) s t hst.le (lt_add_of_pos_right _ hε) A hA


/-- The actual fixed-start killed law agrees with the opposite unequal
source kernel at every time. -/
theorem greaterY_killedLaw_eq_block_of_both_primalN
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerN a b I c k v = ⊤)
    (hUpper : scalarFellerUpperN a b I c k v = ⊤)
    (hInd : ∀ i j, IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (h0 : ((fun i => (x i).val),y) ∈ live)
    (t : ℝ≥0) :
    nnrealKilledCarrierMeasure P (⟨_,h0⟩ : live) Z τ t = K t (⟨_,h0⟩ : live) := by
  have hInit : ∀ᵐ ω ∂P, Z 0 ω = ((fun i => (x i).val),y) := by
    apply Eventually.of_forall
    intro ω
    change (path F w x D.delta D.outer D.prefixes 0 ω,DualInterlacingClock.path F 0 ω) = _
    rw [path_initial,DualInterlacingClock.path_initial]
  have hLife : ∀ᵐ ω ∂P, 0 < τ ω :=
    Eventually.of_forall (lifetime_pos_of_interior_start F w x D.delta D.outer D.inner
      D.prefixes (D.delta_pos 0) (D.gap 0) (D.x_inside 0))
  have hz := nnrealKilledCarrierMeasure_zero_eq_dirac P (⟨_,h0⟩ : live) Z τ hInit hLife
  rcases eq_zero_or_pos t with rfl | ht
  · rw [NNReal.coe_zero,hz,actualGreaterYFellerBlockKernel_zero,Kernel.id_apply]
  · have h := greaterY_killedLaw_eq_bind_block_of_both_primalN
      F₀ G₀ R hNull hc hk B hB ℱ hBa hind F x D hv hLower hUpper hInd hcross hjoint
      h0 ht univ MeasurableSet.univ
    rw [Measure.restrict_univ,tsub_zero,NNReal.coe_zero,hz,
      Measure.dirac_bind (Kernel.measurable _)] at h
    exact h

end InterlacingDiffusions.Stochastic.TwoLevelCompactStage
