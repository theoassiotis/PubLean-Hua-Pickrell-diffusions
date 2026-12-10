module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedKilledBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedStrictTimeStage
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedProductInitialTrace
public import InterlacingDiffusions.Kernel.FlowBlockPositivity

/-! Conditional terminal identity for the actual finite mixed equal-size
reflected equations, tested by smooth products with ordered supports. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 2400000

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualFiniteMixedStage
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage.CompactStage
  (stageBrownian stageBrownian_isBrownian stageBrownian_adapted stageBrownian_increment)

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
local notation "mid" => (l+u)/2
local notation "mhat" => scalarScaleDensity a b mid 1
local notation "Q₀" => finiteMixedProductBlockTest X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀


variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {ℱ' : Filtration ℝ≥0 mΩ}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ' (YB i)}
  {hindY : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => YB i t sample-YB i s sample) inferInstance) (ℱ' s) P}
  {XB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ' (XB i)}
  {hindX : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => XB i t sample-XB i s sample) inferInstance) (ℱ' s) P}

variable {c : ℝ} {x y : Fin (n+1) → ℝ}
  (C : EqualFiniteMixedStage.StageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ')
    (hYBa := hYBa) (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    (fun x => Real.sqrt (2*a x)) b A.dualDrift l u c x y)
  (G : StageSequence.LowerPhysicalFamily (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ')
    (hYBa := hYBa) (hindY := hindY) (y := y) (A.swap Dₗ Dᵤ hlu))

variable {c₀ : ℝ} {E : ScalarInteriorExhaustion (Ioo l u) c₀}
  (U : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (V₀ : LifetimeScalarKernelFamily a A.dualDrift E hB ℱ hBa hind)

local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "τ" => C.jointLifetime

include F U V₀ G in
/-- On every earlier event the actual terminal product has its
conditional signed block integral, killed at the physical lower clock. -/
theorem finiteMixed_equal_productBlock_conditional_terminal_eq
    (hNull' : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ' 0] N)
    (hcross : ∀ i j : ι, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω) P)
    (hjoint : ∀ i j : ι, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω,
          (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω)) inferInstance) (ℱ' s) P)
    {r z : ℝ} (hrz : r ≤ z) (hJ : Icc r z ⊆ I)
    (f f' : ι → ℝ → ℝ) (hf : ∀ j, Continuous (f j))
    (hfD : ∀ j w, w ∈ Icc r z → HasDerivAt (f j) (f' j w) w)
    (hfC : ∀ j, Continuous (f' j))
    (lo hi : ι → ℝ) (hBox : ∀ j, Icc (lo j) (hi j) ⊆ Ioo r z)
    (hOrder : ∀ i j : Fin (2*(n+1)), i < j →
      hi (equalFlowRankEquiv (n+1) i) < lo (equalFlowRankEquiv (n+1) j))
    (hSupp : ∀ j z, z ∉ Icc (lo j) (hi j) → f j z = 0 ∧ f' j z = 0)
    (s t : ℝ≥0) (hst : s < t) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ' s] A₀) :
    let rank : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j =>
      flowRankShift equalFlowRank (.inl i) (.inr j)
    let μ := Measure.pi (fun _ : ι => volume.restrict (Icc r z))
    let g (z : ι → ℝ) := ∏ j, f j (z j)
    let Actual (ω : Ω) := if (t : WithTop ℝ≥0) < τ ω then g (C.blockPath t ω) else 0
    let Back (ω : Ω) := if (s : WithTop ℝ≥0) < τ ω then
      Q₀ μ rank g ((t:ℝ)-s) (C.blockPath s ω) else 0
    Integrable Actual P ∧ Integrable Back P ∧
      (∫ ω in A₀, Actual ω ∂P) = ∫ ω in A₀, Back ω ∂P := by
  classical
  let rank : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j =>
    flowRankShift equalFlowRank (.inl i) (.inr j)
  let μ := Measure.pi (fun _ : ι => volume.restrict (Icc r z))
  let g (z : ι → ℝ) := ∏ j, f j (z j)
  let Q := Q₀ μ rank g
  let V (θ : ℝ) (r : ℝ≥0) (ω : Ω) := if (r : WithTop ℝ≥0) < τ ω then
    Q (θ-r) (C.blockPath r ω) else 0
  let Actual (ω : Ω) := if (t : WithTop ℝ≥0) < τ ω then g (C.blockPath t ω) else 0
  let ε (j : ℕ) : ℝ≥0 := 1/((j:ℝ≥0)+1)
  let θ (j : ℕ) : ℝ := (t : ℝ)+ε j
  have hε : ∀ j, 0 < ε j := by intro j; dsimp [ε]; positivity
  have hε₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hεR : Tendsto (fun j => (ε j : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero,Function.comp_def] using NNReal.continuous_coe.continuousAt.tendsto.comp hε₀
  have hθ (j : ℕ) : (t : ℝ) < θ j := lt_add_of_pos_right _ (NNReal.coe_pos.mpr (hε j))
  let Glued := C.glued_of_bcPlus R hlu Dₗ Dᵤ L hb
  have hfL (j : ι) : f j r = 0 := (hSupp j r (fun hs => (lt_irrefl r) (hBox j hs).1)).1
  have hfR (j : ι) : f j z = 0 := (hSupp j z (fun hs => (lt_irrefl z) (hBox j hs).2)).1
  have hμ : μ ≤ volume.restrict (blockTerminalBox (n+1) (n+1) (Icc r z) (Icc r z)) := by
    rw [blockTerminalBox,volume_pi,Measure.restrict_pi_pi]
    apply le_of_eq
    apply congrArg Measure.pi
    funext i
    cases i <;> rfl
  have hg : Continuous g := continuous_finsetProd _ fun j _ => (hf j).comp (continuous_apply j)
  have hDelay (θ : ℝ) (p q : ℝ≥0) (hpq : p ≤ q) (hq : (q:ℝ)<θ)
      (A : Set Ω) (hA : MeasurableSet[ℱ' p] A) :
      Integrable (fun ω => V θ q ω-V θ p ω) P ∧
        (∫ ω in A,V θ q ω-V θ p ω ∂P) = 0 := by
    have h := F.finiteMixed_equal_killed_product_block_setIntegral_increment_zero
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ C G hNull' hcross hjoint
      isCompact_Icc hJ isCompact_Icc hJ μ hμ g hg θ p q hpq hq A hA
    exact h
  have hI (θ : ℝ) (p : ℝ≥0) (hp : (p:ℝ) < θ) : Integrable (V θ p) P := by
    have h₀ (ω : Ω) : V θ 0 ω = Q θ (Sum.elim x y) := by
      simp only [V,NNReal.coe_zero,sub_zero,WithTop.coe_zero,ite_eq_left (C.jointLifetime_pos ω),
        C.blockPath_initial]
    have h := (hDelay θ 0 p bot_le hp univ MeasurableSet.univ).1.add
      (integrable_const (Q θ (Sum.elim x y)))
    exact h.congr (Eventually.of_forall fun ω => by
      change V θ p ω - V θ 0 ω + Q θ (Sum.elim x y) = V θ p ω
      rw [h₀,sub_add_cancel])
  obtain ⟨M,hM,hB⟩ := F.exists_finiteMixedProductBlockTest_uniform_bound
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ hrz hJ rank f f'
    (fun j => (hf j).continuousOn) hfD (fun j => (hfC j).continuousOn) hfL hfR
  have hState : ∀ᵐ ω ∂P, ∀ p : ℝ≥0, (p : WithTop ℝ≥0) < τ ω → ∀ i, C.blockPath p ω i ∈ J := by
    filter_upwards [Glued.block_paths] with ω hP p hp i
    obtain ⟨j,hj⟩ := (C.lt_jointLifetime_iff ω p).mp hp
    have h := (C.capped_state_mem_observationBox p p le_rfl j ω).2 i (mem_univ _)
    have he : min p ((C.stages j).cutoff ω) = p := min_eq_left hj.le
    simpa only [he,hP j p hj.le] using h
  have hBound (p : ℝ≥0) (hp : p ≤ t) (j : ℕ) : ∀ᵐ ω ∂P, ‖V (θ j) p ω‖ ≤ M := by
    filter_upwards [hState] with ω hh
    by_cases ha : (p : WithTop ℝ≥0) < τ ω
    · simp only [V,ite_eq_left ha]
      exact hB _ (sub_pos.mpr ((NNReal.coe_le_coe.mpr hp).trans_lt (hθ j))) _ (hh p ha)
    · simp only [V,ite_eq_right ha,norm_zero]
      exact hM
  have ht₀ : 0 < t := (bot_le : (0:ℝ≥0) ≤ s).trans_lt hst
  have hRight : ∀ᵐ ω ∂P, Tendsto (fun j => V (θ j) t ω) atTop (𝓝 (Actual ω)) := by
    filter_upwards [Glued.fixedTime_blockPath_mem_interior (C := C) R hlu Dₗ Dᵤ RY DY ht₀,
      C.interlaces_before_lifetime Glued.block_paths] with ω hh hr
    by_cases ha : (t : WithTop ℝ≥0) < τ ω
    · let w (i : ι) : I := ⟨C.blockPath t ω i,hh ha i⟩
      have h := F.tendsto_finiteMixedEqualProductBlockTest_initial
        X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ U V₀ hε₀ hε w
        (fun _ => w) (fun _ => tendsto_const_nhds) (monotone_equalFlowRankEquiv (hr t ha))
        hrz hJ f f' hf hfD hfC lo hi hBox hOrder hSupp
      have he (j : ℕ) : θ j - (t:ℝ) = (ε j:ℝ) := by dsimp [θ]; ring
      simpa only [V,ite_eq_left ha,Actual,he,w,g,Q] using h
    · simpa only [V,Actual,ite_eq_right ha] using (tendsto_const_nhds (x := (0:ℝ)))
  have hLeft : ∀ᵐ ω ∂P, Tendsto (fun j => V (θ j) s ω) atTop (𝓝 (V t s ω)) := by
    filter_upwards [hState] with ω hh
    by_cases ha : (s : WithTop ℝ≥0) < τ ω
    · let w := C.blockPath s ω
      have hC := finiteMixedProductBlockTest_continuousOn X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY
        hρ hNoise X₀ isCompact_Icc hJ isCompact_Icc hJ μ hμ rank g hg
      have hpos : 0 < (t:ℝ)-s := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
      have hn : w ∈ univ.pi (fun _ : ι => J) := mem_univ_pi.mpr (hh s ha)
      have hP : ContinuousOn (fun t => Q t w) (Ioi (0:ℝ)) := by
        let ψ (r : ℝ) := (r,w)
        have hψ : Continuous ψ := continuous_id.prodMk continuous_const
        have hMap : MapsTo ψ (Ioi (0:ℝ)) (Ioi (0:ℝ) ×ˢ univ.pi (fun _ : ι => J)) :=
          fun _ hr => ⟨hr,hn⟩
        exact (hC.comp hψ.continuousOn hMap).congr (fun _ _ => rfl)
      have htime : Tendsto (fun j => θ j-(s:ℝ)) atTop (𝓝 ((t:ℝ)-s)) := by
        have hh := (tendsto_const_nhds (x := (t:ℝ))).add hεR
        simpa only [θ,add_zero] using hh.sub_const (s:ℝ)
      simpa only [V,ite_eq_left ha,Q,w,Function.comp_def] using
        ((hP _ hpos).continuousAt (Ioi_mem_nhds hpos)).tendsto.comp htime
    · simpa only [V,ite_eq_right ha] using (tendsto_const_nhds (x := (0:ℝ)))
  change Integrable Actual P ∧ Integrable (V t s) P ∧
    (∫ ω in A₀, Actual ω ∂P) = ∫ ω in A₀, V t s ω ∂P
  exact setIntegral_eq_of_dominated_cutoff_limits A₀ (fun j => V (θ j) t) (fun j => V (θ j) s)
    Actual (V t s) (fun _ => M)
    (fun j => (hI _ _ (hθ j)).aestronglyMeasurable)
    (fun j => (hI _ _ ((NNReal.coe_lt_coe.mpr hst).trans (hθ j))).aestronglyMeasurable)
    (integrable_const _) (fun j => (hBound t le_rfl j).and (hBound s hst.le j)) hRight hLeft
    (fun j => (hDelay _ _ _ hst.le (hθ j) A₀ hA₀).2)


end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
