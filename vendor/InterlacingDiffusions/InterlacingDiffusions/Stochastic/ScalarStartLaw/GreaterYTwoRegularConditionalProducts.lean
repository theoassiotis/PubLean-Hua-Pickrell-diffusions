module

public import InterlacingDiffusions.Stochastic.GreaterYRegularLiveContact
public import InterlacingDiffusions.Stochastic.GreaterYRegularTerminalLimit
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularKilledBlockMean
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularProductInitialTrace
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularBorelBlockKernel
public import InterlacingDiffusions.Kernel.SmoothProductBoxIdentification
public import InterlacingDiffusions.Kernel.OrderedTerminalBoxes
public import InterlacingDiffusions.Analysis.GreaterYBlockProjection

/-! Actual conditional terminal product tests and fixed-start
identification for the two-regular absorbing unequal block. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 4
set_option Elab.async false
set_option quotPrecheck false

open Set Matrix Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw GreaterYRegularCompactStage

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
  {primal dual : ℝ → ℝ} {y : Fin (n+1) → ℝ}
  (G : PhysicalReflectedLowerRow P n (fun i => B (.inr i)) (fun i => hB (.inr i))
    ℱ (fun i => hBa (.inr i)) (fun i => hind (.inr i)) a dual l u y)
  {x : Fin n → ℝ}
  (C : StageConstruction (b := primal) (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) G x)

local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "Q₀" => F.reverseAbsorbedProductBlockTest hlu hNull₀ L hb R H hc hk
local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "sRank" => greaterYRankStep n
local notation "O" => rankedInteriorTerminal (greaterYFlowRankEquiv n) I
local notation "d" => F.reverseAbsorbedBlockDensity hlu hNull₀ L hb R H hc hk sRank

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
private theorem reverseAbsorbed_conditional_product_terminal_of_scalar_tests
    {r z : ℝ} (hJ : Icc r z ⊆ I)
    (f : Idx → ℝ → ℝ) (hf : ∀ j, Continuous (f j))
    (hBound : ∃ M : ℝ, 0 ≤ M ∧
      ∀ ε > 0, ∀ w : Idx → ℝ, (∀ i, w i ∈ J) → ‖Q₀ (boxMeasure r z) sRank (prodTest f) ε w‖ ≤ M)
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
  have hDelay (θ : ℝ) (s t : ℝ≥0) (hst : s ≤ t) (htθ : (t : ℝ) < θ)
      (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
      let V := killedTest C (fun v w => Q (θ-v) w)
      Integrable (fun ω => V t ω-V s ω) P ∧
        (∫ ω in A, V t ω-V s ω ∂P) = 0 :=
    F.reverseAbsorbed_killedTest_setIntegral_increment_zero hlu hNull₀ L hb R H hc hk
      B hB ℱ hBa hind G C hcross hjoint hPrimal hDual
      isCompact_Icc hJ isCompact_Icc hJ μ hμ sRank g hg θ s t hst htθ A hA
  have hd : ContinuousOn dual J :=
    (E.regular.drift.mono (subset_univ J)).congr (fun _ hz => hDual hz)
  have hp : ContinuousOn primal J :=
    (E.regular.dual.drift.mono (subset_univ J)).congr (fun _ hz => hPrimal hz)
  have hGood := state_mem_rankedInterior C E hlu hd hp hInd (zero_le.trans_lt hst)
  obtain ⟨M,hM,hB⟩ := hBound
  exact killedTest_terminal_setIntegral_eq_of_positiveDelay C Q g O
    hQ M hM hB hδ₀ hδ hInit hDelay hst A hA hGood

include hcross hjoint hInd hPrimal hDual in
/-- Conditional terminal tests for the literal source determinant.
The smooth product is supported on one separated physical box. -/
theorem reverseAbsorbed_conditional_product_terminal
    {r z : ℝ} (hrz : r ≤ z) (hJ : Icc r z ⊆ I)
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
  apply F.reverseAbsorbed_conditional_product_terminal_of_scalar_tests hlu hNull₀ L hb R H hc hk
    B hB ℱ hBa hind G C hcross hjoint hInd hPrimal hDual hJ f (fun j => (hf j).continuous)
    hBound hδ₀ hδ _ hst A hA
  intro w hw
  have hwi := rankedInteriorTerminal_mem_coordinates (greaterYFlowRankEquiv n) hw
  let W (i : Idx) : J := ⟨w i,Ioo_subset_Icc_self (hwi i)⟩
  have hRank : Monotone (fun i : Fin (2*n+1) => (W (greaterYFlowRankEquiv n i)).val) := hw.1.monotone
  exact F.tendsto_reverseAbsorbedGreaterYProductBlockTest_initial hlu hNull₀ L hb R H hc hk hδ₀ hδ
    W (fun _ => W) (fun i => hwi (.inl i)) (fun _ i => hwi (.inl i))
    (fun _ => tendsto_const_nhds) hRank hrz hJ f f' (fun i => (hf i).continuous)
    hfD hfC lo hi hBox hOrder hS

private theorem productTest_eq_zero_off_box (f : Idx → ℝ → ℝ) (lo hi : Idx → ℝ)
    (hSupp : ∀ j, tsupport (f j) ⊆ Icc (lo j) (hi j)) (z : Idx → ℝ) (hz : z ∉ Icc lo hi) :
    prodTest f z = 0 := by
  obtain ⟨i,hi'⟩ : ∃ i, z i ∉ Icc (lo i) (hi i) := by
    by_contra! h
    exact hz ⟨fun i => (h i).1,fun i => (h i).2⟩
  have h₀ : f i (z i) = 0 := by
    by_contra h
    exact hi' (hSupp i (subset_tsupport _ h))
  exact Finset.prod_eq_zero (f := fun j => f j (z j)) (Finset.mem_univ i) h₀

/-- A smooth product supported on a physical box can use that box as its terminal carrier. -/
theorem reverseAbsorbed_productTest_eq_box (f : Idx → ℝ → ℝ)
    {r z : ℝ} (lo hi : Idx → ℝ) (hBox : ∀ j, Icc (lo j) (hi j) ⊆ Ioo r z)
    (hSupp : ∀ j, tsupport (f j) ⊆ Icc (lo j) (hi j))
    (t : ℝ) (w : Idx → ℝ) :
    Q₀ (boxMeasure r z) sRank (prodTest f) t w =
      ∫ z in Icc lo hi, prodTest f z * d t w z := by
  unfold reverseAbsorbedProductBlockTest
  dsimp only
  rw [← Measure.restrict_pi_pi,← volume_pi]
  have hsmall : Icc lo hi ⊆ univ.pi (fun _ : Idx => Icc r z) := by
    intro z hz
    exact mem_univ_pi.mpr fun i => Ioo_subset_Icc_self (hBox i ⟨hz.1 i,hz.2 i⟩)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc lo hi)
    (fun z hz => mul_eq_zero_of_left (productTest_eq_zero_off_box f lo hi hSupp z hz) _),
    Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr hsmall]

include hNull hInd hPrimal hDual in
private theorem reverseAbsorbed_killedLaw_eq_sourceBlock_of_products
    {t : ℝ≥0} (ht : 0 < t)
    (hTest : ∀ lo hi : Idx → ℝ, (∀ j, lo j < hi j) → Icc lo hi ⊆ O →
      ∀ f : Idx → ℝ → ℝ, (∀ j, ContDiff ℝ 2 (f j)) →
        (∀ j, tsupport (f j) ⊆ Icc (lo j) (hi j)) →
      (∫ z, prodTest f z ∂killedLawOn C univ t) =
        ∫ z in Icc lo hi, prodTest f z * d t (Sum.elim x y) z) :
    (∀ z ∈ O, 0 ≤ d t (Sum.elim x y) z) ∧
      killedLawOn C univ t = (volume.restrict O).withDensity
        (fun z => ENNReal.ofReal (d t (Sum.elim x y) z)) := by
  have hO : IsOpen O := isOpen_rankedInteriorTerminal (greaterYFlowRankEquiv n) isOpen_Ioo
  have hd : ContinuousOn dual J :=
    (E.regular.drift.mono (subset_univ J)).congr (fun _ hz => hDual hz)
  have hp : ContinuousOn primal J :=
    (E.regular.dual.drift.mono (subset_univ J)).congr (fun _ hz => hPrimal hz)
  have hSupport := killedLawOn_ae_mem_rankedInterior C E hlu hd hp hInd hNull univ ht
  have hCont : ContinuousOn (d t (Sum.elim x y)) O :=
    (F.reverseAbsorbedBlockDensity_continuousOn_terminal hlu hNull₀ L hb R H hc hk sRank
      (NNReal.coe_pos.mpr ht) _ (initial_mem_Icc C)).mono
        (fun _ hz => mem_univ_pi.mpr (rankedInteriorTerminal_mem_coordinates (greaterYFlowRankEquiv n) hz))
  apply measure_eq_withDensity_of_smooth_products_inside_open
    (killedLawOn C univ t) volume hO hSupport (d t (Sum.elim x y)) hCont
  intro lo hi hlt hBox f hf hSupp
  simpa only [mul_comm] using hTest lo hi hlt hBox f hf hSupp

include hNull hcross hjoint hInd hPrimal hDual in
/-- At every positive time the actual fixed-start killed SDER has the
literal opposite unequal determinant density. The signed determinant is
nonnegative pointwise on the strict physical terminal chamber. -/
theorem reverseAbsorbed_killedLaw_eq_sourceBlock {t : ℝ≥0} (ht : 0 < t) :
    (∀ z ∈ O, 0 ≤ d t (Sum.elim x y) z) ∧
      killedLawOn C univ t = (volume.restrict O).withDensity
        (fun z => ENNReal.ofReal (d t (Sum.elim x y) z)) := by
  apply F.reverseAbsorbed_killedLaw_eq_sourceBlock_of_products hlu hNull₀ L hb R H hc hk
    B hB ℱ hBa hind G C hNull hInd hPrimal hDual ht
  intro lo hi hlt hBox f hf hSupp
  obtain ⟨hOrd,r,z,hrz,hJ,hBoxes⟩ := rankedInteriorTerminal_box_geometry
    (greaterYFlowRankEquiv n) isOpen_Ioo ordConnected_Ioo (fun i => (hlt i).le) hBox
  have hProd := (F.reverseAbsorbed_conditional_product_terminal hlu hNull₀ L hb R H hc hk
    B hB ℱ hBa hind G C hcross hjoint hInd hPrimal hDual hrz hJ
    lo hi hBoxes hOrd f hf hSupp ht univ MeasurableSet.univ).2.2
  have hg : Continuous (prodTest f) :=
    continuous_finsetProd _ fun j _ => (hf j).continuous.comp (continuous_apply j)
  rw [integral_killedLawOn C hNull univ t _ hg.stronglyMeasurable]
  simp only [killedTest_zero,NNReal.coe_zero,sub_zero,Measure.restrict_univ,
    integral_const,probReal_univ,one_smul] at hProd
  rw [Measure.restrict_univ,hProd]
  exact F.reverseAbsorbed_productTest_eq_box hlu hNull₀ L hb R H hc hk f lo hi hBoxes hSupp t (Sum.elim x y)

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
