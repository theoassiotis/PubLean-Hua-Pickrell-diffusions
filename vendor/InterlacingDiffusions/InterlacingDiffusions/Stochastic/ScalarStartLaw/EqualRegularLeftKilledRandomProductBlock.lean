module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftStoppedRandomBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftTestedBoundary
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomStageGluing
public import InterlacingDiffusions.Stochastic.ConditionalCutoffLimit

/-! Remove the compact localization in the positive-delay conditional
product-test identity at the literal random-start absorbing-left lifetime. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B : ℝ≥0 → Ω₀ → ℝ} {hB : IsBrownianReal B P₀} {ℱ : Filtration ℝ≥0 mΩ₀}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P₀}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I true wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)

local notation "Q₀" => absorbingLeftProductBlockTest X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {ℱ' ℱY : Filtration ℝ≥0 mΩ}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ' (YB i)}
  {hindY : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => YB i t sample-YB i s sample) inferInstance) (ℱ' s) P}
  {hYL : ∀ i, StronglyAdapted ℱY (YB i)}
  {hindL : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => YB i t sample-YB i s sample) inferInstance) (ℱY s) P}
  {XB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ' (XB i)}
  {hindX : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => XB i t sample-XB i s sample) inferInstance) (ℱ' s) P}
  {x : Fin (n+1) → ℝ} {y : Ω → Fin (n+1) → ℝ}
  (C : RandomStageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ') (hYBa := hYBa)
    (hindY := hindY) (ℱY := ℱY) (hYL := hYL) (hindL := hindL) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    (fun z => Real.sqrt (2*a z)) b d I wall c x y)


local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "S" => C.stages
local notation "κ" => (fun j => (S j).cutoff)
local notation "τ" => C.jointLifetime

include D hd q₀ huv in
/-- The actual signed block with positive remaining time has zero
conditional increment when killed at the source lower lifetime. -/
theorem absorbingLeft_equal_random_killed_productBlock_setIntegral_increment_zero
    (Glued : RandomStageSequence.Glued C)
    (U : LifetimeScalarKernelFamily a d E hB ℱ hBa hind)
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    (hcross : ∀ i j : ι, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω) P)
    (hjoint : ∀ i j : ι, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω,
          (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω)) inferInstance) (ℱ' s) P)
    {l r : ℝ} (hlr : l ≤ r) (hJ : Icc l r ⊆ I)
    (f f' : ι → ℝ → ℝ) (hf : ∀ j, Continuous (f j))
    (hfD : ∀ j z, z ∈ Icc l r → HasDerivAt (f j) (f' j z) z)
    (hfC : ∀ j, ContinuousOn (f' j) (Icc l r))
    (hl : ∀ j, f j l = 0) (hr : ∀ j, f j r = 0)
    (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (hθ : (t : ℝ) < θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ' s] A₀) :
    let rank : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j =>
      flowRankShift equalFlowRank (.inl i) (.inr j)
    let μ := Measure.pi (fun _ : ι => volume.restrict (Icc l r))
    let Q (u : ℝ≥0) := Q₀ μ rank (fun z => ∏ j, f j (z j)) (θ-u)
    let V (u : ℝ≥0) (ω : Ω) := if (u : WithTop ℝ≥0) < τ ω then Q u (C.blockPath u ω) else 0
    Integrable (fun ω => V t ω - V s ω) P ∧ (∫ ω in A₀, V t ω - V s ω ∂P) = 0 := by
  classical
  let rank : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j =>
    flowRankShift equalFlowRank (.inl i) (.inr j)
  let μ := Measure.pi (fun _ : ι => volume.restrict (Icc l r))
  let f₀ (z : ι → ℝ) := ∏ j, f j (z j)
  let Q (u : ℝ≥0) := Q₀ μ rank f₀ (θ-u)
  let V (u : ℝ≥0) (ω : Ω) := if (u : WithTop ℝ≥0) < τ ω then Q u (C.blockPath u ω) else 0
  let R₀ (u : ℝ≥0) (j : ℕ) (ω : Ω) := min u (κ j ω)
  let cut (u : ℝ≥0) (j : ℕ) (ω : Ω) := Q (R₀ u j ω) ((S j).blockPath (R₀ u j ω) ω)
  have hEnd : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
    scalarFellerUpperN a b I c k q₀.val = ⊤ := Or.inl hSigma
  have hμ : μ ≤ volume.restrict (blockTerminalBox (n+1) (n+1) (Icc l r) (Icc l r)) := by
    rw [blockTerminalBox,volume_pi,Measure.restrict_pi_pi]
    apply le_of_eq
    apply congrArg Measure.pi
    funext i
    cases i <;> rfl
  have hf₀ : Continuous f₀ := continuous_finsetProd _ fun j _ => (hf j).comp (continuous_apply j)
  have hMean (j : ℕ) : Integrable (fun ω => cut t j ω - cut s j ω) P ∧
      (∫ ω in A₀, cut t j ω - cut s j ω ∂P) = 0 := by
    obtain ⟨m,hm⟩ := W.covers (C.charts.inner.cutoff j) (C.charts.inner.cutoff_mem j)
    exact absorbingLeft_equal_randomCompactStage_product_block_setIntegral_increment_zero
      X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd (S j) hcross hjoint
      isCompact_Icc hJ isCompact_Icc hJ μ hμ f₀ hf₀ θ hm.le s t hst hθ A₀ hA₀
  have hState (u : ℝ≥0) (j : ℕ) (ω : Ω) (i : ι) :
      (S j).blockPath (R₀ u j ω) ω i ∈ insert wall I := by
    have h := (S j).trace_mem u ω (R₀ u j ω) le_rfl
    have hI := mem_univ_pi.mp h.2 i
    change ((S j).blockEquation u i).path (R₀ u j ω) ω ∈ Icc wall (C.charts.inner.cutoff j) at hI
    rw [(S j).blockEquation_path] at hI
    exact C.charts.inner.chart_subset_state j hI
  have hTime (u : ℝ≥0) (hu : u ≤ t) (j : ℕ) (ω : Ω) :
      θ - (R₀ u j ω : ℝ) ∈ Icc (θ-(t:ℝ)) (θ.toNNReal : ℝ) := by
    refine ⟨sub_le_sub_left (NNReal.coe_le_coe.mpr ((min_le_left _ _).trans hu)) _,?_⟩
    exact (sub_le_self _ (R₀ u j ω).coe_nonneg).trans (Real.le_coe_toNNReal _)
  have hV (obs : ℝ≥0) (hu : obs ≤ t) : ∀ᵐ ω ∂P,
      Tendsto (fun j => cut obs j ω) atTop (𝓝 (V obs ω)) := by
    filter_upwards [Glued.clock_mono,Glued.block_paths,
      C.capped_cutoff_death_faces R' D' Glued.clock_mono Glued.lifetime_eq obs]
      with ω hm hp hdeath
    by_cases hL : (obs : WithTop ℝ≥0) < τ ω
    · obtain ⟨j,hj⟩ := (C.lt_jointLifetime_iff ω obs).mp hL
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop j] with k hk
      have hk' : obs ≤ κ k ω := hj.le.trans (hm hk)
      simp only [cut,R₀,min_eq_left hk',hp k obs hk',V,ite_eq_left hL]
    · have h := tendsto_absorbingLeftProductBlockTest_zero_of_lower_death
        X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv U hSigma hlr hJ rank f f'
        (fun i => (hf i).continuousOn) hfD hfC hl hr (sub_pos.mpr hθ) θ.toNNReal
        (fun j => θ-(R₀ obs j ω : ℝ)) (fun j => (S j).blockPath (R₀ obs j ω) ω)
        (fun j => hTime obs hu j ω) (fun j i => hState obs j ω i) (hdeath hL)
      simpa only [cut,Q,V,ite_eq_right hL] using h
  obtain ⟨M,_,hM⟩ := exists_absorbingLeftProductBlockTest_uniform_bound
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd hlr hJ rank f f'
    (fun i => (hf i).continuousOn) hfD hfC hl hr
  apply setIntegral_sub_eq_zero_of_dominated_cutoff_increments A₀
    (cut t) (cut s) (V t) (V s) (fun _ => M+M) (fun j => (hMean j).1) (integrable_const _)
    (fun j => Eventually.of_forall fun ω => ?_) (hV t le_rfl) (hV s hst) (fun j => (hMean j).2)
  exact (norm_sub_le _ _).trans (add_le_add
    (hM _ ((sub_pos.mpr hθ).trans_le (hTime t le_rfl j ω).1) _ (hState t j ω))
    (hM _ ((sub_pos.mpr hθ).trans_le (hTime s hst j ω).1) _ (hState s j ω)))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
