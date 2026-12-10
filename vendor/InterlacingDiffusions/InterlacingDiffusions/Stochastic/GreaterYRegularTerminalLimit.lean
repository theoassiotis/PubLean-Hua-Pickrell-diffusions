module

public import InterlacingDiffusions.Stochastic.GreaterYRegularCutoffCollapse
public import InterlacingDiffusions.Stochastic.GreaterYRegularLiveContact
public import InterlacingDiffusions.Kernel.OrderedTerminalBoxes

/-! The compact positive-delay identity passes to the prescribed terminal
test on each earlier filtration event. The terminal initial trace is only
used at surviving strict interior states. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.GreaterYRegularCompactStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {l u : ℝ} {y : Fin (n+1) → ℝ}
  {G : PhysicalReflectedLowerRow P n YB hYB ℱ hYBa hindY a d l u y}
  {x : Fin n → ℝ}
  {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (C : StageConstruction (b := b) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G x)

local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "J" => Icc l u
local notation "τ" => G.collisionTime

/-- Surviving observations satisfy the closed physical interlacing
constraints, even at time zero and at wall contacts. -/
theorem live_state_mem_observationSet :
    ∀ᵐ ω ∂P, ∀ v : ℝ≥0, (v : WithTop ℝ≥0) < τ ω →
      (v,state C v ω) ∈ observationSet l u v := by
  filter_upwards [C.eventually_observe_live] with ω hw v hv
  obtain ⟨j,hj,hX,_⟩ := (hw v hv).exists
  have hEq : rawState C j (min v (clock G (C.delta j) (scalarInteriorHorizon j) ω)) ω =
      state C v ω := by
    funext i
    cases i with
    | inl i => exact congrFun hX i
    | inr i => rw [min_eq_left hj.le]; rfl
  have h := capped_state_mem_observationSet C v v le_rfl j ω
  rwa [hEq,min_eq_left hj.le] at h

/-- Strict survival is measured on the original filtration. -/
theorem measurableSet_survives
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N) (v : ℝ≥0) :
    MeasurableSet[ℱ v] {ω | (v : WithTop ℝ≥0) < τ ω} := by
  convert (G.collisionTime_isStoppingTime hNull v).compl using 1
  ext ω
  change (v : WithTop ℝ≥0) < τ ω ↔ ¬ τ ω ≤ (v : WithTop ℝ≥0)
  exact lt_iff_not_ge

/-- The surviving joint observation restricted to an original event. -/
def killedLawOn (A : Set Ω) (v : ℝ≥0) : Measure (Idx → ℝ) :=
  ((P.restrict A).restrict {ω | (v : WithTop ℝ≥0) < τ ω}).map (state C v)

instance killedLawOn_isFinite (A : Set Ω) (v : ℝ≥0) : IsFiniteMeasure (killedLawOn C A v) := by
  unfold killedLawOn
  infer_instance

theorem killedLawOn_apply_univ_le_one (A : Set Ω) (v : ℝ≥0) : killedLawOn C A v univ ≤ 1 := by
  have hMv := ((state_adapted C v).mono (ℱ.le v)).measurable
  rw [killedLawOn,Measure.map_apply hMv MeasurableSet.univ,preimage_univ]
  exact (Measure.restrict_le_self _).trans ((Measure.restrict_le_self _).trans (measure_univ : P univ = 1).le)

theorem killedLawOn_univ_zero :
    killedLawOn C univ 0 = Measure.dirac (Sum.elim x y) := by
  have hz (ω : Ω) : (0 : WithTop ℝ≥0) < τ ω :=
    bot_le.trans_lt (C.clock_strict_before_collision 0 ω)
  have hs : {ω : Ω | ((0 : ℝ≥0) : WithTop ℝ≥0) < τ ω} = univ := by
    apply eq_univ_of_forall
    intro ω
    simpa only [mem_ofPred_eq,WithTop.coe_zero] using hz ω
  have he : state C 0 = fun _ => Sum.elim x y := funext (state_initial C)
  simp only [killedLawOn,hs,Measure.restrict_univ,he,Measure.map_const,measure_univ,one_smul]

theorem integral_killedLawOn
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    (A : Set Ω) (v : ℝ≥0) (f : (Idx → ℝ) → ℝ) (hf : StronglyMeasurable f) :
    (∫ z, f z ∂killedLawOn C A v) = ∫ ω in A, killedTest C (fun _ => f) v ω ∂P := by
  have hm : MeasurableSet {ω | (v : WithTop ℝ≥0) < τ ω} := ℱ.le v _
    (measurableSet_survives (G := G) hNull v)
  have hMv := ((state_adapted C v).mono (ℱ.le v)).measurable
  rw [killedLawOn,integral_map hMv.aemeasurable hf.aestronglyMeasurable,← integral_indicator hm]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by
    by_cases h : (v : WithTop ℝ≥0) < τ ω
    · rw [indicator_of_mem (show ω ∈ {ω | (v : WithTop ℝ≥0) < τ ω} from h)]
      simp only [killedTest,ite_eq_left h]
    · rw [indicator_of_notMem (show ω ∉ {ω | (v : WithTop ℝ≥0) < τ ω} from h)]
      simp only [killedTest,ite_eq_right h]

include C in
theorem initial_mem_Icc : ∀ i, Sum.elim x y i ∈ J := by
  obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
  have h := (capped_state_mem_observationSet C 0 0 le_rfl 0 ω).1.2
  have he : rawState C 0 0 ω = Sum.elim x y := by
    funext i
    cases i with
    | inl i => exact (C.prefixes 0).initial i ω
    | inr i => exact congrFun (G.initial ω) i
  simpa only [zero_min,he,mem_univ_pi] using h

/-- The closed-carrier state is strictly interior at positive surviving
deterministic observations. -/
theorem state_mem_rankedInterior
    {b₀ : ℝ → ℝ} (E : ScalarTwoRegularExtension a b₀ l u) (hlu : l < u)
    (hd : ContinuousOn d J) (hb : ContinuousOn b J)
    (hInd : ∀ i k, IndepFun (fun ω v => XB i v ω) (fun ω v => YB k v ω) P)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω →
      state C t ω ∈ rankedInteriorTerminal (greaterYFlowRankEquiv n) (Ioo l u) :=
  ae_live_rank_mem_strictInterior G E hlu hd hb C hInd ht

theorem killedLawOn_ae_mem_rankedInterior
    {b₀ : ℝ → ℝ} (E : ScalarTwoRegularExtension a b₀ l u) (hlu : l < u)
    (hd : ContinuousOn d J) (hb : ContinuousOn b J)
    (hInd : ∀ i k, IndepFun (fun ω v => XB i v ω) (fun ω v => YB k v ω) P)
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N) (A : Set Ω) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ w ∂killedLawOn C A t, w ∈ rankedInteriorTerminal (greaterYFlowRankEquiv n) (Ioo l u) := by
  let O := rankedInteriorTerminal (greaterYFlowRankEquiv n) (Ioo l u)
  have hO : IsOpen O := isOpen_rankedInteriorTerminal (greaterYFlowRankEquiv n) isOpen_Ioo
  have hObs : Measurable (state C t) := ((state_adapted C t).mono (ℱ.le t)).measurable
  have hAlive : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} :=
    ℱ.le t _ (measurableSet_survives (G := G) hNull t)
  unfold killedLawOn
  apply (ae_map_iff hObs.aemeasurable hO.measurableSet).mpr
  apply (ae_restrict_iff' hAlive).mpr
  exact ae_restrict_of_ae (state_mem_rankedInterior C E hlu hd hb hInd ht)

/-- A uniform bound for a fixed signed product test suffices to remove
the remaining-time offset before positivity of the determinant is known. -/
theorem killedTest_terminal_setIntegral_eq_of_positiveDelay
    (Q : ℝ → (Idx → ℝ) → ℝ) (g : (Idx → ℝ) → ℝ) (good : Set (Idx → ℝ))
    (hQ : ContinuousOn (uncurry Q) (Ioi 0 ×ˢ (univ.pi fun _ : Idx => J)))
    (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ ε > 0, ∀ w : Idx → ℝ, (∀ i, w i ∈ J) → ‖Q ε w‖ ≤ M)
    {δ : ℕ → ℝ≥0} (hδ₀ : Tendsto δ atTop (𝓝 0)) (hδ : ∀ j, 0 < δ j)
    (hInit : ∀ w ∈ good, Tendsto (fun j => Q (δ j) w) atTop (𝓝 (g w)))
    (hDelay : ∀ (θ : ℝ) (s t : ℝ≥0), s ≤ t → (t : ℝ) < θ →
      ∀ A : Set Ω, MeasurableSet[ℱ s] A →
      let V := killedTest C (fun v w => Q (θ-v) w)
      Integrable (fun ω => V t ω-V s ω) P ∧
        (∫ ω in A, V t ω-V s ω ∂P) = 0)
    {s t : ℝ≥0} (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A)
    (hGood : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω → state C t ω ∈ good) :
    let Actual := killedTest C (fun _ => g) t
    let Back := killedTest C (fun _ => Q ((t : ℝ)-s)) s
    Integrable Actual P ∧ Integrable Back P ∧
      (∫ ω in A, Actual ω ∂P) = ∫ ω in A, Back ω ∂P := by
  let ε (j : ℕ) : ℝ := δ j
  let θ (j : ℕ) := (t : ℝ) + ε j
  let V (θ : ℝ) := killedTest C (fun v w => Q (θ-v) w)
  let Actual := killedTest C (fun _ => g) t
  have hε (j : ℕ) : 0 < ε j := NNReal.coe_pos.mpr (hδ j)
  have hεz : Tendsto ε atTop (𝓝 (0 : ℝ)) := by
    simpa only [ε,NNReal.coe_zero,Function.comp_def] using
      NNReal.continuous_coe.continuousAt.tendsto.comp hδ₀
  have hθ (j : ℕ) : (t : ℝ) < θ j := lt_add_of_pos_right _ (hε j)
  have hInt (T : ℝ) (v : ℝ≥0) (hv : (v : ℝ) < T) : Integrable (V T v) P := by
    have h := (hDelay T 0 v zero_le hv univ MeasurableSet.univ).1.add
      (integrable_const (Q T (Sum.elim x y)))
    apply h.congr
    exact Eventually.of_forall fun ω => by
      change V T v ω - V T 0 ω + Q T (Sum.elim x y) = V T v ω
      have hz : V T 0 ω = Q T (Sum.elim x y) := by
        simp only [V,killedTest_zero,NNReal.coe_zero,sub_zero]
      rw [hz,sub_add_cancel]
  have hBound' (v : ℝ≥0) (hv : v ≤ t) (j : ℕ) : ∀ᵐ ω ∂P, ‖V (θ j) v ω‖ ≤ M := by
    filter_upwards [live_state_mem_observationSet C] with ω hw
    by_cases h : (v : WithTop ℝ≥0) < τ ω
    · simp only [V,killedTest,ite_eq_left h]
      exact hBound _ (sub_pos.mpr ((NNReal.coe_le_coe.mpr hv).trans_lt (hθ j))) _
        (mem_univ_pi.mp (hw v h).1.2)
    · simpa only [V,killedTest,ite_eq_right h,norm_zero] using hM
  have hT : ∀ᵐ ω ∂P, Tendsto (fun j => V (θ j) t ω) atTop (𝓝 (Actual ω)) := by
    filter_upwards [hGood] with ω hw
    by_cases h : (t : WithTop ℝ≥0) < τ ω
    · have he (j : ℕ) : θ j - (t : ℝ) = ε j := by dsimp [θ]; ring
      simpa only [V,Actual,killedTest,ite_eq_left h,he,Function.comp_def] using
        hInit _ (hw h)
    · simpa only [V,Actual,killedTest,ite_eq_right h] using
        (tendsto_const_nhds (x := (0 : ℝ)))
  have hS : ∀ᵐ ω ∂P, Tendsto (fun j => V (θ j) s ω) atTop (𝓝 (V t s ω)) := by
    filter_upwards [live_state_mem_observationSet C] with ω hw
    by_cases h : (s : WithTop ℝ≥0) < τ ω
    · let w := state C s ω
      have hpos : 0 < (t : ℝ)-s := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
      have hc : ContinuousOn (fun ε : ℝ => Q ε w) (Ioi 0) := by
        exact hQ.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun ε he => ⟨he,(hw s h).1.2⟩)
      have htime : Tendsto (fun j => θ j-(s : ℝ)) atTop (𝓝 ((t : ℝ)-s)) := by
        simpa only [θ,add_zero] using
          ((tendsto_const_nhds (x := (t : ℝ))).add hεz).sub_const (s : ℝ)
      simpa only [V,killedTest,ite_eq_left h,w,Function.comp_def] using
        ((hc _ hpos).continuousAt (Ioi_mem_nhds hpos)).tendsto.comp htime
    · simpa only [V,killedTest,ite_eq_right h] using (tendsto_const_nhds (x := (0 : ℝ)))
  change Integrable Actual P ∧ Integrable (V t s) P ∧
    (∫ ω in A, Actual ω ∂P) = ∫ ω in A, V t s ω ∂P
  exact setIntegral_eq_of_dominated_cutoff_limits A (fun j => V (θ j) t) (fun j => V (θ j) s)
    Actual (V t s) (fun _ => M)
    (fun j => (hInt _ _ (hθ j)).aestronglyMeasurable)
    (fun j => (hInt _ _ ((NNReal.coe_lt_coe.mpr hst).trans (hθ j))).aestronglyMeasurable)
    (integrable_const _) (fun j => (hBound' t le_rfl j).and (hBound' s hst.le j)) hT hS
    (fun j => (hDelay _ _ _ hst.le (hθ j) A hA).2)

end InterlacingDiffusions.Stochastic.GreaterYRegularCompactStage
