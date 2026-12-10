module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftKilledProductBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftProductInitialTrace
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftProductTimeContinuity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftFixedTimeStage

/-! The terminal conditional compact product identity for the source
equal-size absorbing-left SDER. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3000000

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology BigOperators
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
  {n : ℕ} {ℱ' : Filtration ℝ≥0 mΩ}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ' (YB i)}
  {hindY : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => YB i t sample-YB i s sample) inferInstance) (ℱ' s) P}
  {XB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ' (XB i)}
  {hindX : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => XB i t sample-XB i s sample) inferInstance) (ℱ' s) P}
  {x y : Fin (n+1) → ℝ}
  (C : StageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ') (hYBa := hYBa)
    (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    (fun z => Real.sqrt (2*a z)) b d I wall c x y)


local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "S" => C.stages
local notation "κ" => (fun j => (S j).cutoff)
local notation "τ" => C.jointLifetime


include D hd q₀ huv in
/-- Products supported on strictly ordered terminal boxes have the
literal conditional law under the actual source SDER. The surviving
observation at the terminal time has zero remaining heat time. -/
theorem absorbingLeft_equal_productBlock_conditional_terminal_eq
    (Glued : StageSequence.Glued C)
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
    (hfC : ∀ j, Continuous (f' j))
    (lo hi : ι → ℝ) (hBox : ∀ j, Icc (lo j) (hi j) ⊆ Ioo l r)
    (hOrder : ∀ i j : Fin (2*(n+1)), i < j →
      hi (equalFlowRankEquiv (n+1) i) < lo (equalFlowRankEquiv (n+1) j))
    (hSupp : ∀ j z, z ∉ Icc (lo j) (hi j) → f j z = 0 ∧ f' j z = 0)
    (s t : ℝ≥0) (hst : s < t) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ' s] A₀) :
    let rank : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j =>
      flowRankShift equalFlowRank (.inl i) (.inr j)
    let μ := Measure.pi (fun _ : ι => volume.restrict (Icc l r))
    let g (z : ι → ℝ) := ∏ j, f j (z j)
    let Actual (ω : Ω) := if (t : WithTop ℝ≥0) < τ ω then g (C.blockPath t ω) else 0
    let Back (ω : Ω) := if (s : WithTop ℝ≥0) < τ ω then
      Q₀ μ rank g ((t:ℝ)-s) (C.blockPath s ω) else 0
    Integrable Actual P ∧ Integrable Back P ∧
      (∫ ω in A₀, Actual ω ∂P) = ∫ ω in A₀, Back ω ∂P := by
  classical
  let rank : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j =>
    flowRankShift equalFlowRank (.inl i) (.inr j)
  let μ := Measure.pi (fun _ : ι => volume.restrict (Icc l r))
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
  have hEnd : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
    scalarFellerUpperN a b I c k q₀.val = ⊤ := Or.inl hSigma
  have hfL (j : ι) : f j l = 0 := (hSupp j l (fun hs => (lt_irrefl l) (hBox j hs).1)).1
  have hfR (j : ι) : f j r = 0 := (hSupp j r (fun hs => (lt_irrefl r) (hBox j hs).2)).1
  have hDelay (θ : ℝ) (p q : ℝ≥0) (hpq : p ≤ q) (hq : (q:ℝ)<θ)
      (A : Set Ω) (hA : MeasurableSet[ℱ' p] A) :
      Integrable (fun ω => V θ q ω-V θ p ω) P ∧
        (∫ ω in A,V θ q ω-V θ p ω ∂P) = 0 :=
    absorbingLeft_equal_killed_productBlock_setIntegral_increment_zero X Y G R R' D D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv C Glued U hSigma hcross hjoint hlr hJ f f'
      hf hfD (fun j => (hfC j).continuousOn) hfL hfR θ p q hpq hq A hA
  have hI (θ : ℝ) (p : ℝ≥0) (hp : (p:ℝ) < θ) : Integrable (V θ p) P := by
    have h₀ (ω : Ω) : V θ 0 ω = Q θ (Sum.elim x y) := by
      simp only [V,NNReal.coe_zero,sub_zero,WithTop.coe_zero,ite_eq_left (C.jointLifetime_pos ω),
        C.blockPath_initial]
    have h := (hDelay θ 0 p bot_le hp univ MeasurableSet.univ).1.add
      (integrable_const (Q θ (Sum.elim x y)))
    exact h.congr (Eventually.of_forall fun ω => by
      change V θ p ω - V θ 0 ω + Q θ (Sum.elim x y) = V θ p ω
      rw [h₀,sub_add_cancel])
  obtain ⟨M,hM,hB⟩ := exists_absorbingLeftProductBlockTest_uniform_bound
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd hlr hJ rank f f'
    (fun j => (hf j).continuousOn) hfD (fun j => (hfC j).continuousOn) hfL hfR
  have hb (p : ℝ≥0) (hp : p ≤ t) (j : ℕ) : ∀ᵐ ω ∂P, ‖V (θ j) p ω‖ ≤ M := by
    filter_upwards [Glued.state_mem_halfClosed] with ω hh
    by_cases ha : (p : WithTop ℝ≥0) < τ ω
    · simp only [V,ite_eq_left ha]
      exact hB _ (sub_pos.mpr ((NNReal.coe_le_coe.mpr hp).trans_lt (hθ j))) _ (hh p ha).1
    · simp only [V,ite_eq_right ha,norm_zero]
      exact hM
  have ht₀ : 0 < t := (show (0:ℝ≥0) ≤ s from bot_le).trans_lt hst
  have hRight : ∀ᵐ ω ∂P, Tendsto (fun j => V (θ j) t ω) atTop (𝓝 (Actual ω)) := by
    filter_upwards [Glued.fixedTime_blockPath_rank_weak_interior (C := C) R' D' ht₀] with ω hh
    by_cases ha : (t : WithTop ℝ≥0) < τ ω
    · let z (i : ι) : I := ⟨C.blockPath t ω i,(hh ha).2 i⟩
      have h := tendsto_absorbingLeftEqualProductBlockTest_initial
        X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv U hSigma hε₀ hε z
        (fun _ => z) (fun _ => tendsto_const_nhds) (hh ha).1 hlr hJ f f' hf hfD hfC lo hi hBox hOrder hSupp
      have he (j : ℕ) : θ j - (t:ℝ) = (ε j:ℝ) := by dsimp [θ]; ring
      simpa only [V,ite_eq_left ha,Actual,he,z,g,Q] using h
    · simpa only [V,Actual,ite_eq_right ha] using (tendsto_const_nhds (x := (0:ℝ)))
  have hLeft : ∀ᵐ ω ∂P, Tendsto (fun j => V (θ j) s ω) atTop (𝓝 (V t s ω)) := by
    filter_upwards [Glued.state_mem_halfClosed] with ω hh
    by_cases ha : (s : WithTop ℝ≥0) < τ ω
    · have hP := absorbingLeftProductBlockTest_continuousAt_positive
        X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd hJ rank f
        (fun j => (hf j).continuousOn) (C.blockPath s ω) (hh s ha).1
        (sub_pos.mpr (NNReal.coe_lt_coe.mpr hst))
      have htime : Tendsto (fun j => θ j-(s:ℝ)) atTop (𝓝 ((t:ℝ)-s)) := by
        have hh := (tendsto_const_nhds (x := (t:ℝ))).add hεR
        simpa only [θ,add_zero] using hh.sub_const (s:ℝ)
      simpa only [V,ite_eq_left ha,Q,Function.comp_def,g,μ] using hP.tendsto.comp htime
    · simpa only [V,ite_eq_right ha] using (tendsto_const_nhds (x := (0:ℝ)))
  exact setIntegral_eq_of_dominated_cutoff_limits A₀ (fun j => V (θ j) t) (fun j => V (θ j) s)
    Actual (V t s) (fun _ => M)
    (fun j => (hI _ _ (hθ j)).aestronglyMeasurable)
    (fun j => (hI _ _ ((NNReal.coe_lt_coe.mpr hst).trans (hθ j))).aestronglyMeasurable)
    (integrable_const _) (fun j => (hb t le_rfl j).and (hb s hst.le j)) hRight hLeft
    (fun j => (hDelay _ _ _ hst.le (hθ j) A₀ hA₀).2)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
