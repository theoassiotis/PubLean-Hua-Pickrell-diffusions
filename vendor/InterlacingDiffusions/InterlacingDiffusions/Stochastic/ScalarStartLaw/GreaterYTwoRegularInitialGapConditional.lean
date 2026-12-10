module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularInitialGapKilledBlockMean
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularConditionalLaw
public import InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapTerminalLimit

/-! The actual conditional determinant law for random starts, on the
selected original Brownian stages with exact physical lower collision. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option Elab.async false
set_option quotPrecheck false

open Set Matrix Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw GreaterYRegularInitialGapStage

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hBa₀ hind₀ E)
  (hlu : l < u) (hNull₀ : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c k : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (H : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB₀ ℱ₀ hBa₀ hind₀)
  (hc : c ∈ Ioo l u) (hk : 0 < k)
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ}
  (B : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {primal dual : ℝ → ℝ} {y : Ω → Fin (n+1) → ℝ}
  (G : EqualFiniteMixedRandomStage.LowerFamily P (fun i => B (.inr i)) (fun i => hB (.inr i))
    ℱ (fun i => hBa (.inr i)) (fun i => hind (.inr i)) a dual l u y)
  (J : EqualRegularLeftStage.RandomStageGaps ℱ y) {ξ : Fin n → Ω → ℝ}
  (C : GreaterYRegularInitialGapStage.StageConstruction (b := primal) (XB := fun i => B (.inl i))
    (hXB := fun i => hB (.inl i)) (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) G J ξ)

local notation "Idx" => Fin n ⊕ Fin (n+1)
local notation "Q₀" => F.reverseAbsorbedProductBlockTest hlu hNull₀ L hb R H hc hk
local notation "I" => Ioo l u
local notation "τ" => reflectedFirstCollisionTime G.path
local notation "sRank" => greaterYRankStep n
local notation "O" => rankedInteriorTerminal (greaterYFlowRankEquiv n) I
local notation "Live" => greaterYTwoRegularLiveState n l u
local notation "K" => F.actualGreaterYTwoRegularAmbientBlockKernel (n := n) hlu hNull₀ L hb R H hc hk
local notation "d" => F.reverseAbsorbedBlockDensity hlu hNull₀ L hb R H hc hk sRank

/-- The actual random-start killed ranked observation on an earlier event. -/
def initialGapKilledLawOn (A : Set Ω) (v : ℝ≥0) : Measure (Idx → ℝ) :=
  ((P.restrict A).restrict {ω | (v : WithTop ℝ≥0) < τ ω}).map (state C v)

variable
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hcross : ∀ i j : (Fin n ⊕ Fin (n+1)), i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
  (hjoint : ∀ i j : (Fin n ⊕ Fin (n+1)), i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω =>
      (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
  (hInd : ∀ i k, IndepFun (fun ω v => B (.inl i) v ω) (fun ω v => B (.inr k) v ω) P)
  (hPrimal : EqOn primal E.dualDrift (Icc l u))
  (hDual : EqOn dual E.drift (Icc l u))

open scoped BigOperators

local notation "boxMeasure" => fun (r z : ℝ) => Measure.pi (fun _ : Idx => volume.restrict (Icc r z))
local notation "prodTest" => fun (f : Idx → ℝ → ℝ) (w : Idx → ℝ) => ∏ j, f j (w j)

include hcross hjoint hInd hPrimal hDual in
private theorem reverseAbsorbed_initialGap_conditional_product_terminal_of_scalar_tests
    (hy : ∀ ω, StrictMono (y ω)) {r z : ℝ} (hJ : Icc r z ⊆ I)
    (f : Idx → ℝ → ℝ) (hf : ∀ j, Continuous (f j))
    (hBound : ∃ M : ℝ, 0 ≤ M ∧
      ∀ ε > 0, ∀ w : Idx → ℝ, (∀ i, w i ∈ Icc l u) → ‖Q₀ (boxMeasure r z) sRank (prodTest f) ε w‖ ≤ M)
    {δ : ℕ → ℝ≥0} (hδ₀ : Tendsto δ atTop (𝓝 0)) (hδ : ∀ j, 0 < δ j)
    (hInit : ∀ w ∈ O,
      Tendsto (fun j => Q₀ (boxMeasure r z) sRank (prodTest f) (δ j) w) atTop (𝓝 (prodTest f w)))
    {s t : ℝ≥0} (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    let Actual := killedTest C (fun _ => prodTest f) t
    let Back := killedTest C (fun _ => Q₀ (boxMeasure r z) sRank (prodTest f) ((t : ℝ)-s)) s
    Integrable Actual P ∧ Integrable Back P ∧
      (∫ ω in A, Actual ω ∂P) = ∫ ω in A, Back ω ∂P := by
  let μ := (boxMeasure r z)
  let g := prodTest f
  let Q := Q₀ μ sRank g
  have hg : Continuous g := continuous_finsetProd _ fun j _ => (hf j).comp (continuous_apply j)
  have hμ : μ ≤ volume.restrict (blockTerminalBox n (n+1) (Icc r z) (Icc r z)) := by
    rw [blockTerminalBox,volume_pi,Measure.restrict_pi_pi]
    apply le_of_eq
    apply congrArg Measure.pi
    funext i
    cases i <;> rfl
  have hQ := F.reverseAbsorbedProductBlockTest_continuousOn hlu hNull₀ L hb R H hc hk
    isCompact_Icc hJ isCompact_Icc hJ μ hμ sRank g hg
  have hInt (θ : ℝ) (v : ℝ≥0) (hv : (v : ℝ) < θ) :
      Integrable (killedTest C (fun r w => Q (θ-r) w) v) P :=
    (F.reverseAbsorbed_initialGapKilledTest_mean hlu hNull₀ L hb R H hc hk
      B hB ℱ hBa hind G J C hcross hjoint hPrimal hDual
      isCompact_Icc hJ isCompact_Icc hJ μ hμ sRank g hg θ v hv).1
  have hDelay (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (htθ : (t : ℝ) < θ)
      (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
      let V := killedTest C (fun v w => Q (θ-v) w)
      (∫ ω in A, V t ω-V s ω ∂P) = 0 :=
    (F.reverseAbsorbed_initialGapKilledTest_setIntegral_increment_zero hlu hNull₀ L hb R H hc hk
      B hB ℱ hBa hind G J C hcross hjoint hPrimal hDual
      isCompact_Icc hJ isCompact_Icc hJ μ hμ sRank g hg θ s t hst htθ A hA).2
  have hd : ContinuousOn dual (Icc l u) :=
    (E.regular.drift.mono (subset_univ _)).congr (fun _ hz => hDual hz)
  have hp : ContinuousOn primal (Icc l u) :=
    (E.regular.dual.drift.mono (subset_univ _)).congr (fun _ hz => hPrimal hz)
  have hGood := C.ae_live_strictRank E hlu hp hd hInd (zero_le.trans_lt hst)
  obtain ⟨M,hM,hB⟩ := hBound
  exact killedTest_terminal_setIntegral_eq_of_positiveDelay C Q g O
    hQ (GreaterYRegularInitialGapStage.live_state_mem_twoRegular C hy) M hM hB hδ₀ hδ hInit hInt hDelay hst A hA hGood

include hcross hjoint hInd hPrimal hDual in
/-- Conditional terminal tests for the literal source determinant.
The smooth product is supported on one separated physical box. -/
theorem reverseAbsorbed_initialGap_conditional_product_terminal
    (hy : ∀ ω, StrictMono (y ω)) {r z : ℝ} (hrz : r ≤ z) (hJ : Icc r z ⊆ I)
    (lo hi : Idx → ℝ) (hBox : ∀ j, Icc (lo j) (hi j) ⊆ Ioo r z)
    (hOrder : ∀ i j : Fin (2*n+1), i < j →
      hi (greaterYFlowRankEquiv n i) < lo (greaterYFlowRankEquiv n j))
    (f : Idx → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (hSupp : ∀ i, tsupport (f i) ⊆ Icc (lo i) (hi i))
    {s t : ℝ≥0} (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    let Actual := killedTest C (fun _ => prodTest f) t
    let Back := killedTest C (fun _ => Q₀ (boxMeasure r z) sRank (prodTest f) ((t : ℝ)-s)) s
    Integrable Actual P ∧ Integrable Back P ∧
      (∫ ω in A, Actual ω ∂P) = ∫ ω in A, Back ω ∂P := by
  let f' (i : Idx) := deriv (f i)
  have hfD (i : Idx) (x : ℝ) (_ : x ∈ Icc r z) : HasDerivAt (f i) (f' i x) x :=
    ((hf i).differentiable (by norm_num) x).hasDerivAt
  have hfC (i : Idx) : Continuous (f' i) := (hf i).continuous_deriv (by norm_num)
  have hS (i : Idx) (x : ℝ) (hx : x ∉ Icc (lo i) (hi i)) : f i x = 0 ∧ f' i x = 0 := by
    refine ⟨notMem_support.mp (fun h => hx (hSupp i (subset_tsupport _ h))),
      notMem_support.mp (fun h => hx (hSupp i (tsupport_deriv_subset (subset_tsupport _ h))))⟩
  have hfL (i : Idx) : f i r = 0 := (hS i r (fun hs => (lt_irrefl r) (hBox i hs).1)).1
  have hfR (i : Idx) : f i z = 0 := (hS i z (fun hs => (lt_irrefl z) (hBox i hs).2)).1
  let δ (j : ℕ) : ℝ≥0 := 1/((j : ℝ≥0)+1)
  have hδ₀ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hBound := F.exists_reverseAbsorbedProductBlockTest_uniform_bound hlu hNull₀ L hb R H hc hk
    hrz hJ sRank f f' (fun i => (hf i).continuous.continuousOn) hfD
    (fun i => (hfC i).continuousOn) hfL hfR
  apply F.reverseAbsorbed_initialGap_conditional_product_terminal_of_scalar_tests hlu hNull₀ L hb R H hc hk
    B hB ℱ hBa hind G J C hcross hjoint hInd hPrimal hDual hy hJ f (fun j => (hf j).continuous)
    hBound hδ₀ hδ _ hst A hA
  intro w hw
  have hwi := rankedInteriorTerminal_mem_coordinates (greaterYFlowRankEquiv n) hw
  let W (i : Idx) : Icc l u := ⟨w i,Ioo_subset_Icc_self (hwi i)⟩
  have hRank : Monotone (fun i : Fin (2*n+1) => (W (greaterYFlowRankEquiv n i)).val) := hw.1.monotone
  exact F.tendsto_reverseAbsorbedGreaterYProductBlockTest_initial hlu hNull₀ L hb R H hc hk hδ₀ hδ
    W (fun _ => W) (fun i => hwi (.inl i)) (fun _ i => hwi (.inl i))
    (fun _ => tendsto_const_nhds) hRank hrz hJ f f' (fun i => (hf i).continuous)
    hfD hfC lo hi hBox hOrder hS

include hNull hcross hjoint hInd hPrimal hDual in
/-- The actual conditional killed SDER transition on the original
filtration. The density and its bounds are the same fixed-start rows
at the elapsed time. -/
theorem reverseAbsorbed_initialGap_killedLawOn_eq_bind
    (hy : ∀ ω, StrictMono (y ω))
    {s t : ℝ≥0} (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A)
    (hRows : ∀ w ∈ Live, (∀ v ∈ O, 0 ≤ d (t-s : ℝ≥0) w v) ∧ K (t-s) w univ ≤ 1) :
    initialGapKilledLawOn B hB ℱ hBa hind G J C A t = (initialGapKilledLawOn B hB ℱ hBa hind G J C A s).bind (K (t-s)) := by
  let Δ := t-s
  have hΔ : 0 < Δ := tsub_pos_of_lt hst
  have hΔ' : (Δ : ℝ) = (t:ℝ)-s := NNReal.coe_sub hst.le
  let Alive (v : ℝ≥0) := {ω : Ω | (v : WithTop ℝ≥0) < τ ω}
  have hτ := reflectedFirstCollisionTime_isStoppingTime G.path G.path_adapted
    (C.lower_regular.mono fun _ h => h.1) hNull
  have hAlive (v : ℝ≥0) : MeasurableSet (Alive v) :=
    ℱ.le v _ (hτ.measurableSet_gt v)
  have hZ (v : ℝ≥0) : Measurable (state C v) := ((state_adapted C v).mono (ℱ.le v)).measurable
  have hO : IsOpen O := isOpen_rankedInteriorTerminal (greaterYFlowRankEquiv n) isOpen_Ioo
  have hMass (w : Idx → ℝ) : K Δ w univ ≤ 1 := by
    by_cases hw : w ∈ Live
    · exact (hRows w hw).2
    · rw [F.actualGreaterYTwoRegularAmbientBlockKernel_apply_of_notMem hlu hNull₀ L hb R H hc hk hΔ hw]
      exact zero_le
  let _ : IsFiniteKernel (K Δ) := ⟨⟨1,ENNReal.one_lt_top,hMass⟩⟩
  have hOutside (w : Idx → ℝ) : K Δ w Oᶜ = 0 :=
    F.actualGreaterYTwoRegularAmbientBlockKernel_apply_terminalCompl hlu hNull₀ L hb R H hc hk hΔ w
  have hObs : ∀ᵐ ω ∂P.restrict (A ∩ Alive t), state C t ω ∈ O := by
    have hMA : MeasurableSet A := ℱ.le s _ hA
    have hd : ContinuousOn dual (Icc l u) :=
      (E.regular.drift.mono (subset_univ (Icc l u))).congr (fun _ hz => hDual hz)
    apply (ae_restrict_iff' (hMA.inter (hAlive t))).mpr
    have hp : ContinuousOn primal (Icc l u) :=
      (E.regular.dual.drift.mono (subset_univ (Icc l u))).congr (fun _ hz => hPrimal hz)
    have he := C.ae_live_strictRank E hlu hp hd hInd (zero_le.trans_lt hst)
    filter_upwards [he] with ω hw hv
    exact hw hv.2
  have hLaw (v : ℝ≥0) : initialGapKilledLawOn B hB ℱ hBa hind G J C A v = (P.restrict (A ∩ Alive v)).map (state C v) := by
    rw [initialGapKilledLawOn,Measure.restrict_restrict (hAlive v),inter_comm]
  rw [hLaw t,hLaw s]
  change _ = (K Δ ∘ₖ Kernel.const Unit ((P.restrict (A ∩ Alive s)).map (state C s))) ()
  apply measure_map_restrict_eq_kernelComp_of_smooth_products P (state C s) (state C t)
    (hZ s) (hZ t) (A ∩ Alive s) (A ∩ Alive t) _ rfl (K Δ) hO hObs hOutside
  intro lo hi hlt hBox f hf hfS
  obtain ⟨hOrd,r,z,hrz,hJ,hBoxes⟩ := rankedInteriorTerminal_box_geometry
    (greaterYFlowRankEquiv n) isOpen_Ioo ordConnected_Ioo (fun i => (hlt i).le) hBox
  let g := prodTest f
  have hzero (v : Idx → ℝ) (hv : v ∉ Icc lo hi) : g v = 0 := by
    obtain ⟨i,hi'⟩ : ∃ i, v i ∉ Icc (lo i) (hi i) := by
      by_contra! h
      exact hv ⟨fun i => (h i).1,fun i => (h i).2⟩
    have h₀ : f i (v i) = 0 := by
      by_contra ht
      exact hi' (hfS i (subset_tsupport _ ht))
    exact Finset.prod_eq_zero (f := fun j => f j (v j)) (Finset.mem_univ i) h₀
  have h := (F.reverseAbsorbed_initialGap_conditional_product_terminal hlu hNull₀ L hb R H hc hk
    B hB ℱ hBa hind G J C hcross hjoint hInd hPrimal hDual hy hrz hJ lo hi hBoxes hOrd f hf hfS hst A hA).2.2
  let gK (w : Idx → ℝ) := ∫ v, g v ∂K Δ w
  have hEq : ∀ᵐ ω ∂P, ω ∈ Alive s →
      gK (state C s ω) = Q₀ (boxMeasure r z) sRank g ((t:ℝ)-s) (state C s ω) := by
    filter_upwards [GreaterYRegularInitialGapStage.live_state_mem_twoRegular C hy] with ω hw hs
    have hl : state C s ω ∈ Live := hw s hs
    rw [← hΔ']
    exact (F.reverseAbsorbed_ambientBlock_integral_box hlu hNull₀ L hb R H hc hk hΔ hl
      (hRows _ hl).1 hBox g hzero).trans
        (F.reverseAbsorbed_productTest_eq_box hlu hNull₀ L hb R H hc hk f lo hi hBoxes hfS Δ _).symm
  have hIndicator (v : ℝ≥0) (f : Ω → ℝ) :
      (∫ ω in A ∩ Alive v, f ω ∂P) =
        ∫ ω in A, (if (v : WithTop ℝ≥0) < τ ω then f ω else 0) ∂P := by
    have he (ω : Ω) : (Alive v).indicator f ω =
        if (v : WithTop ℝ≥0) < τ ω then f ω else 0 := by
      simp only [Set.indicator_apply,Alive,mem_ofPred_eq]
    simp_rw [← he]
    rw [integral_indicator (hAlive v),Measure.restrict_restrict (hAlive v),inter_comm]
  change (∫ ω in A ∩ Alive t, g (state C t ω) ∂P) =
      ∫ ω in A ∩ Alive s, gK (state C s ω) ∂P
  rw [hIndicator t,hIndicator s]
  refine h.trans ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hEq] with ω hω
  by_cases hs : (s : WithTop ℝ≥0) < τ ω
  · simp only [killedTest,ite_eq_left hs]
    exact (hω hs).symm
  · simp only [killedTest,ite_eq_right hs]

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
