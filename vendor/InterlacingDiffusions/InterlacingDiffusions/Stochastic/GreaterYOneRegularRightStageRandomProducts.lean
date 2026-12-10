module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageRandomSource
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageRandomTerminalLimit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightBlockRowsStageRandom
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightProductAction
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightProductInitialTrace

/-! Conditional tests of the genuine right-wall reflected pair, up to
the first autonomous lower collision and on each original earlier event. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily GreaterYOneRegularRightStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall) (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerLowerN a b I c k q₀.val = ⊤)

variable {Ξ : Type*} {mΞ : MeasurableSpace Ξ} {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {n : ℕ} (A : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ξ → ℝ)
  (hA : ∀ i, IsBrownianReal (A i) Q) (ℱA : Filtration ℝ≥0 mΞ)
  (hAa : ∀ i, StronglyAdapted ℱA (A i))
  (hindA : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => A i t ω-A i s ω) inferInstance) (ℱA s) Q)
  {x : Fin n → ℝ} {y : Ξ → Fin (n+1) → ℝ}
  (C : RandomSourceConstruction A hA ℱA hAa hindA a b d I wall x y)
  (hSide : ∀ z ∈ I, z < wall)
  (hCross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => A i t ω-A i s ω) (fun ω => A j t ω-A j s ω) Q)
  (hJoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (A i t ω-A i s ω,A j t ω-A j s ω)) inferInstance) (ℱA s) Q)

local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "Live" => greaterYOneRegularRightLiveState n I wall
local notation "O" => rankedInteriorTerminal (greaterYFlowRankEquiv n) I
local notation "Q₀" => absorbingRightProductBlockTest X Y G R R' D' hNull hc hk L hbd hρ hNoise u v (nx := n) (ny := n+1)
local notation "raw" => absorbingRightBlockDensity X Y G R R' D' hNull hc hk L hbd hρ hNoise u v (greaterYRankStep n)
local notation "boxMeasure" => fun (l r : ℝ) => Measure.pi (fun _ : Idx => volume.restrict (Icc l r))
local notation "prodTest" => fun (f : Idx → ℝ → ℝ) (w : Idx → ℝ) => ∏ i, f i (w i)

private theorem commonBoxMeasure_eq (n : ℕ) (l r : ℝ) :
    (Measure.pi (fun _ : Fin n ⊕ Fin (n+1) => volume.restrict (Icc l r))) =
      volume.restrict (blockTerminalBox n (n+1) (Icc l r) (Icc l r)) := by
  rw [blockTerminalBox,volume_pi,Measure.restrict_pi_pi]
  apply congrArg Measure.pi
  funext i
  cases i <;> rfl

private theorem commonTerminalBox_coordinates {n : ℕ} {l r : ℝ}
    {z : (Fin n ⊕ Fin (n+1)) → ℝ}
    (hz : z ∈ blockTerminalBox n (n+1) (Icc l r) (Icc l r)) (i : Fin n ⊕ Fin (n+1)) :
    z i ∈ Icc l r := by
  have h := mem_univ_pi.mp hz i
  cases i <;> exact h

include D hd q₀ huv hEnd C hSide hCross hJoint in
/-- For any positive remaining time, the actual test is a martingale
through the right-wall construction, with strict killing at first lower collision. -/
theorem absorbingRight_random_killedTest_setIntegral_increment_zero
    {l r : ℝ} (hI : Icc l r ⊆ I)
    (f : (Idx → ℝ) → ℝ) (hf : Continuous f) (M : ℝ)
    (hBound : ∀ ε > (0 : ℝ), ∀ w ∈ Live, ‖Q₀ (boxMeasure l r) (greaterYRankStep n) f ε w‖ ≤ M)
    (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (htθ : (t : ℝ) < θ)
    (S : Set Ξ) (hS : MeasurableSet[ℱA s] S) :
    let V := C.upper.killedTest (fun q w => Q₀ (boxMeasure l r) (greaterYRankStep n) f (θ-q) w)
    Integrable (fun ω => V t ω - V s ω) Q ∧
      (∫ ω in S, V t ω - V s ω ∂Q) = 0 := by
  let H := blockTerminalBox n (n+1) (Icc l r) (Icc l r)
  let μ := boxMeasure l r
  let V (q : ℝ≥0) := Q₀ μ (greaterYRankStep n) f (θ-q)
  have hHC : IsCompact H := isCompact_univ_pi fun i => by cases i <;> exact isCompact_Icc
  have hμ : μ ≤ volume.restrict H := le_of_eq (commonBoxMeasure_eq n l r)
  have hQ := absorbingRightProductBlockTest_continuousOn X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd hHC
    (fun _ hz i => hI (commonTerminalBox_coordinates hz i)) μ hμ (greaterYRankStep n) f hf
  apply C.upper.killedTest_setIntegral_increment_zero hSide V s t hst S (M := M)
  · intro j
    let e (w : ℝ≥0 × (Idx → ℝ)) : ℝ × (Idx → ℝ) := (θ-w.1,w.2)
    have he : Continuous e := (continuous_const.sub (NNReal.continuous_coe.comp continuous_fst)).prodMk continuous_snd
    let S₀ := GreaterYRegularCompactStage.observationSet (n := n) (C.exhaustion.cutoff j) wall t
    have hMaps : MapsTo e S₀ (Ioi (0 : ℝ) ×ˢ univ.pi (fun _ : Idx => insert wall I)) := by
      intro w hw
      exact ⟨sub_pos.mpr ((NNReal.coe_le_coe.mpr hw.1.1.2).trans_lt htθ),
        mem_univ_pi.mpr fun i => C.exhaustion.chart_subset_state j (mem_univ_pi.mp hw.1.2 i)⟩
    have hC := hQ.comp (f := e) he.continuousOn hMaps
    change ContinuousOn (fun w : ℝ≥0 × (Idx → ℝ) => V w.1 w.2) S₀
    simpa only [Function.comp_def,Function.uncurry,e,V] using hC
  · intro q w hw
    exact absorbingRightProductBlockTest_eq_zero_of_lower_collision X Y G R R' D' hNull hc hk
      L hbd hρ hNoise u v μ (greaterYRankStep n) f (θ-q) w hw
  · intro q hq w hPhys hInt hOrd
    exact hBound _ (sub_pos.mpr ((NNReal.coe_le_coe.mpr hq).trans_lt htθ)) _ ⟨hInt,hOrd,hPhys⟩
  · intro j
    exact absorbingRight_randomCompactStage_product_block_setIntegral_increment_zero X Y G R R' D D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd A hA ℱA hAa hindA C.exhaustion
      C.lowerFamily C.lowerRow C.lower_eq C.upper.gaps
      (fun j ω i => ((C.lowerFamily i).initial_mem j ω).1) hSide C.upper.prefixes hCross hJoint
      isCompact_Icc hI isCompact_Icc hI μ hμ (greaterYRankStep n) f hf θ j s t hst htθ S hS

include D hd q₀ huv hEnd C hSide hCross hJoint in
/-- Eventwise smooth-product identification of the original reflected
pair against the literal determinant, with no positive delay left. -/
theorem absorbingRight_random_conditional_product_terminal
    (lo hi : Idx → ℝ) (hLt : ∀ i, lo i < hi i) (hRank : Icc lo hi ⊆ O)
    (f : Idx → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (hSupp : ∀ i, tsupport (f i) ⊆ Icc (lo i) (hi i))
    {s t : ℝ≥0} (hst : s < t) (S : Set Ξ) (hS : MeasurableSet[ℱA s] S) :
    let Actual := C.upper.killedTest (fun _ => prodTest f) t
    let Back := C.upper.killedTest (fun _ w => ∫ z in Icc lo hi, prodTest f z * raw (t-s : ℝ≥0) w z) s
    Integrable Actual Q ∧ Integrable Back Q ∧
      (∫ ω in S, Actual ω ∂Q) = ∫ ω in S, Back ω ∂Q := by
  obtain ⟨hOrder,l,r,hlr,hI,hBox⟩ := rankedInteriorTerminal_box_geometry
    (greaterYFlowRankEquiv n) R.isOpen R.ordConnected (fun i => (hLt i).le) hRank
  let H := blockTerminalBox n (n+1) (Icc l r) (Icc l r)
  let μ := boxMeasure l r
  let g := prodTest f
  let test := Q₀ μ (greaterYRankStep n) g
  have hg : Continuous g := continuous_finsetProd _ fun i _ => (hf i).continuous.comp (continuous_apply i)
  let f' (i : Idx) := deriv (f i)
  have hfD (i : Idx) (z : ℝ) (_ : z ∈ Icc l r) : HasDerivAt (f i) (f' i z) z :=
    ((hf i).differentiable (by norm_num) z).hasDerivAt
  have hfC (i : Idx) : Continuous (f' i) := (hf i).continuous_deriv (by norm_num)
  have hS' (i : Idx) (z : ℝ) (hz : z ∉ Icc (lo i) (hi i)) : f i z = 0 ∧ f' i z = 0 := by
    exact ⟨notMem_support.mp (fun h => hz (hSupp i (subset_tsupport _ h))),
      notMem_support.mp (fun h => hz (hSupp i (tsupport_deriv_subset (subset_tsupport _ h))))⟩
  have hgS (z : Idx → ℝ) (hz : z ∉ Icc lo hi) : g z = 0 := by
    obtain ⟨i,hi'⟩ : ∃ i, z i ∉ Icc (lo i) (hi i) := by
      by_contra! h
      exact hz ⟨fun i => (h i).1,fun i => (h i).2⟩
    exact Finset.prod_eq_zero (f := fun i => f i (z i)) (Finset.mem_univ i) (hS' i (z i) hi').1
  have hBox' (i : Idx) : Icc (lo i) (hi i) ⊆ Icc l r := (hBox i).trans Ioo_subset_Icc_self
  obtain ⟨M,hM,hBound⟩ := exists_absorbingRightProductBlockTest_uniform_bound X Y G R R' D D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd hBox' hRank g hg hgS
  have hHC : IsCompact H := isCompact_univ_pi fun i => by cases i <;> exact isCompact_Icc
  have hμ : μ ≤ volume.restrict H := le_of_eq (commonBoxMeasure_eq n l r)
  have hTest := absorbingRightProductBlockTest_continuousOn X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd hHC
    (fun _ hz i => hI (commonTerminalBox_coordinates hz i)) μ hμ (greaterYRankStep n) g hg
  have hTime (w : Idx → ℝ) (hw : ∀ i, w i ∈ insert wall I) :
      ContinuousOn (fun ε => test ε w) (Ioi (0 : ℝ)) :=
    hTest.comp (f := fun ε : ℝ => (ε,w)) (continuous_id.prodMk continuous_const).continuousOn
      (fun _ h => ⟨h,mem_univ_pi.mpr hw⟩)
  let δ (j : ℕ) : ℝ≥0 := 1 / ((j : ℝ≥0) + 1)
  have hδ₀ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hInit (w : Idx → ℝ) (hw : ∀ i, w i ∈ insert wall I)
      (hInt : greaterYInterlaces (fun i => w (.inl i)) (fun i => w (.inr i))) :
      Tendsto (fun j => test (δ j) w) atTop (𝓝 (g w)) := by
    let w' (i : Idx) : ↑(insert wall I : Set ℝ) := ⟨w i,hw i⟩
    have hw' : Sum.elim (fun i => w (.inl i)) (fun i => w (.inr i)) = w := by
      funext i
      cases i <;> rfl
    have hrank := monotone_greaterYFlowRankEquiv hInt
    rw [hw'] at hrank
    exact tendsto_absorbingRightGreaterYProductBlockTest_initial X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd hδ₀ hδ w' (fun _ => w') (fun _ => tendsto_const_nhds)
      hrank hlr hI f f' (fun i => (hf i).continuous) hfD hfC lo hi hBox hOrder hS'
  have hInitialMeas (T : ℝ) (hT : 0 < T) :
      AEStronglyMeasurable (fun ω => test T (Sum.elim x (y ω))) Q := by
    classical
    let State := univ.pi (fun _ : Idx => insert wall I)
    have hState : MeasurableSet State := MeasurableSet.univ_pi fun _ => R.isOpen.measurableSet.insert wall
    have hcT : ContinuousOn (test T) State :=
      hTest.comp (f := fun w : Idx → ℝ => (T,w)) (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hw => ⟨hT,hw⟩)
    have hm := hcT.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const hState
    have hsm : AEStronglyMeasurable ((State.piecewise (test T) (fun _ => (0 : ℝ))) ∘ C.upper.state 0) Q :=
      (hm.comp ((C.upper.state_adapted 0).mono (ℱA.le 0)).measurable).aestronglyMeasurable
    apply hsm.congr
    filter_upwards [C.upper.state_physical_and_interlaces_before_collision] with ω hw
    have h0 : (0 : WithTop ℝ≥0) < C.lowerRow.collisionTime ω :=
      bot_le.trans_lt (C.upper.clock_strict_before_collision 0 ω)
    have hPhys : C.upper.state 0 ω ∈ State := mem_univ_pi.mpr (hw 0 h0).1
    have hPhys0 : Sum.elim x (y ω) ∈ State := by simpa only [C.upper.state_initial] using hPhys
    simp only [Function.comp_apply,Set.piecewise,C.upper.state_initial,ite_eq_left hPhys0]
  have h := C.upper.killedTest_terminal_setIntegral_eq_of_positiveDelay test g hTime hInitialMeas M hM
    (fun ε hε w hPhys hInt hOrd => hBound ε hε w ⟨hInt,hOrd,hPhys⟩) hδ₀ hδ hInit
    (absorbingRight_random_killedTest_setIntegral_increment_zero X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd A hA ℱA hAa hindA C hSide hCross hJoint hI g hg M hBound)
    hst S hS
  have hBack : (fun _ : ℝ≥0 => test ((t : ℝ) - s)) =
      fun _ w => ∫ z in Icc lo hi, g z * raw (t-s : ℝ≥0) w z := by
    funext q w
    exact (absorbingRightProductBlockTest_eq_box X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
      hBox' g hgS ((t : ℝ) - s) w).trans (by rw [NNReal.coe_sub hst.le])
  simpa only [hBack,g] using h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
