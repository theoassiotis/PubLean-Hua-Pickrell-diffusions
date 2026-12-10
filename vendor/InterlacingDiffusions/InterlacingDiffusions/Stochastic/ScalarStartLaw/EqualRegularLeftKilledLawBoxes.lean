module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftConditionalProductBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftStrictTimeStage
public import InterlacingDiffusions.Kernel.SmoothProductBoxIdentification
public import InterlacingDiffusions.Kernel.OrderedTerminalBoxes

/-! Fixed-start actual killed law on ordered terminal boxes. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000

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



local notation "rank" => (fun i j : Fin (n+1) => flowRankShift equalFlowRank (.inl i) (.inr j))
local notation "mhat" => scalarScaleDensity a b c k
local notation "P₀" => (fun t x z : ℝ => actualLifetimeRegularDensity X R hNull hc hk t.toNNReal x z)
local notation "C₀" => absorbingLeftBlockC Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "F₀" => absorbingLeftBlockCDF (wall := wall) X
local notation "D₀" => (fun t x z : ℝ => Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) t.toNNReal u v x z)

/-- The source equal-size determinant with the actual half-closed start
conventions at the primal absorbing and dual reflecting left wall. -/
def absorbingLeftEqualBlockDensity (t : ℝ) (w z : ι → ℝ) : ℝ :=
  (closedProductBlockMatrix rank P₀ F₀ C₀ D₀ mhat t w z).det

local notation "q" => absorbingLeftEqualBlockDensity X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "start" => Sum.elim x y

include hd q₀ huv in
/-- At interior starts the continued determinant is literally the (18)
block determinant evaluated with the actual reflected dual density. -/
theorem absorbingLeftEqualBlockDensity_eq_source_interior
    (hEnd : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
      scalarFellerUpperN a b I c k q₀.val = ⊤)
    (hWall : wall ∉ I) {t : ℝ} (ht : 0 < t) (w z : ι → ℝ)
    (hw : ∀ i, w i ∈ I) (hz : ∀ i, z i ∈ I) :
    q t w z = BlockFormula.equalDensity (P₀ t) (X.absorbedRealCDF t.toNNReal) (D₀ t) mhat
      (fun i => w (.inl i)) (fun i => z (.inl i)) (fun j => w (.inr j)) (fun j => z (.inr j)) := by
  unfold absorbingLeftEqualBlockDensity BlockFormula.equalDensity
  apply congrArg Matrix.det
  funext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => rfl
    | inr j =>
      have h : w (.inl i) ≠ wall := fun he => hWall (he ▸ hw (.inl i))
      simp only [closedProductBlockMatrix,Matrix.of_apply,Matrix.fromBlocks_apply₁₂,
        BlockFormula.BEqual,absorbingLeftBlockCDF,ite_eq_right h,equalFlowRankShift_upperRight]
  | inr i =>
    cases j with
    | inl j =>
      exact absorbingLeftBlockC_eq_primal_derivative X Y G R R' D' hd hNull hc hk L hbd hρ hNoise
        q₀ u v huv hEnd ht (hw (.inr i)) ⟨z (.inl j),hz (.inl j)⟩
    | inr j => rfl

include D hd q₀ huv in
/-- At a legal half-closed start the literal density is continuous on the
whole interior terminal product. -/
theorem absorbingLeftEqualBlockDensity_continuousOn_terminal
    (hEnd : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
      scalarFellerUpperN a b I c k q₀.val = ⊤)
    {t : ℝ} (ht : 0 < t) (w : ι → ℝ) (hw : ∀ i, w i ∈ insert wall I) :
    ContinuousOn (q t w) (univ.pi fun _ : ι => I) := by
  let M (z : ι → ℝ) := closedProductBlockMatrix rank P₀ F₀ C₀ D₀ mhat t w z
  apply continuous_id.matrix_det.comp_continuousOn
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_matrix
  intro i j
  have he (z : ι → ℝ) : M z i j =
      absorbingLeftBlockEntry X Y G R R' D' hNull hc hk L hbd hρ hNoise u v rank i j t (w i) (z j) := by
    cases i <;> cases j <;> rfl
  have hj : MapsTo (fun z : ι → ℝ => z j) (univ.pi fun _ : ι => I) I :=
    fun z hz => mem_univ_pi.mp hz j
  have h := (absorbingLeftBlockEntry_continuousOn_terminal X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd rank i j ht (hw i)).comp (continuous_apply j).continuousOn hj
  have h' := h.congr (fun z _ => he z)
  exact continuousOn_iff_continuous_domRestrict.mp h'

include D hd q₀ huv in
/-- Smooth products on ordered terminal boxes pair the actual killed SDER
law with the literal source determinant. -/
theorem absorbingLeft_equal_killedLaw_integral_smoothProduct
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
    {l r : ℝ} (hlr : l ≤ r) (hJ : Icc l r ⊆ I) (lo hi : ι → ℝ)
    (hBox : ∀ j, Icc (lo j) (hi j) ⊆ Ioo l r)
    (hOrder : ∀ i j : Fin (2*(n+1)), i < j →
      hi (equalFlowRankEquiv (n+1) i) < lo (equalFlowRankEquiv (n+1) j))
    (f : ι → ℝ → ℝ) (hf : ∀ j, ContDiff ℝ 2 (f j))
    (hSupp : ∀ j, tsupport (f j) ⊆ Icc (lo j) (hi j))
    {t : ℝ≥0} (ht : 0 < t) :
    let g (z : ι → ℝ) := ∏ j, f j (z j)
    (∫ z, g z ∂C.killedLaw t) =
      ∫ z in Icc lo hi, g z * q t start z := by
  let g (z : ι → ℝ) := ∏ j, f j (z j)
  have hg : Continuous g := continuous_finsetProd _ fun j _ => (hf j).continuous.comp (continuous_apply j)
  let f' (j : ι) (z : ℝ) := deriv (f j) z
  have hfD (j : ι) (z : ℝ) : HasDerivAt (f j) (f' j z) z :=
    ((hf j).differentiable (by norm_num) z).hasDerivAt
  have hfC (j : ι) : Continuous (f' j) := (hf j).continuous_deriv (by norm_num)
  have hSupp' (j : ι) (z : ℝ) (hz : z ∉ Icc (lo j) (hi j)) : f j z = 0 ∧ f' j z = 0 := by
    constructor
    · by_contra hz'
      exact hz (hSupp j (subset_tsupport _ hz'))
    · by_contra hz'
      exact hz (hSupp j (tsupport_deriv_subset (subset_tsupport _ hz')))
  have h := (absorbingLeft_equal_productBlock_conditional_terminal_eq X Y G R R' D D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv C Glued U hSigma hcross hjoint hlr hJ f f'
    (fun j => (hf j).continuous) (fun j z _ => hfD j z) hfC lo hi hBox hOrder hSupp'
    0 t ht univ MeasurableSet.univ).2.2
  let Alive := {ω : Ω | (t : WithTop ℝ≥0) < τ ω}
  have hAlive : MeasurableSet Alive := by
    rw [show Alive = {ω | τ ω ≤ (t : WithTop ℝ≥0)}ᶜ by ext ω; simp [Alive]]
    exact (ℱ'.le t _ (C.jointLifetime_isStoppingTime t)).compl
  have hObs := ((C.blockPath_adapted t).mono (ℱ'.le t)).measurable
  have hTarget : (∫ z, g z ∂C.killedLaw t) =
      ∫ ω, (if (t : WithTop ℝ≥0) < τ ω then g (C.blockPath t ω) else 0) ∂P := by
    rw [StageSequence.killedLaw,integral_map hObs.aemeasurable hg.aestronglyMeasurable,
      ← integral_indicator hAlive]
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => by simp only [Set.indicator_apply,Alive,mem_setOf_eq]
  have hZero (ω : Ω) : ((0 : ℝ≥0) : WithTop ℝ≥0) < τ ω := by
    simpa only [WithTop.coe_zero] using C.jointLifetime_pos ω
  change (∫ z, g z ∂C.killedLaw t) = ∫ z in Icc lo hi, g z * q t start z
  rw [hTarget]
  simp only [Measure.restrict_univ,NNReal.coe_zero,sub_zero,hZero,ite_true,C.blockPath_initial] at h
  rw [h]
  simp only [integral_const,probReal_univ,one_smul]
  change absorbingLeftProductBlockTest X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
    (Measure.pi (fun _ : ι => volume.restrict (Icc l r))) rank g (t:ℝ) start =
      ∫ z in Icc lo hi, g z * q t start z
  unfold absorbingLeftProductBlockTest closedProductBlockTest
  change (∫ z, g z * q t start z ∂Measure.pi (fun _ : ι => volume.restrict (Icc l r))) = _
  rw [← Measure.restrict_pi_pi,← volume_pi]
  have hsmall : Icc lo hi ⊆ univ.pi (fun _ : ι => Icc l r) := by
    intro z hz
    exact mem_univ_pi.mpr fun i => Ioo_subset_Icc_self (hBox i ⟨hz.1 i,hz.2 i⟩)
  have hg₀ (z : ι → ℝ) (hz : z ∉ Icc lo hi) : g z = 0 := by
    have he : ∃ i, z i ∉ Icc (lo i) (hi i) := by
      by_contra! hn
      exact hz ⟨fun i => (hn i).1,fun i => (hn i).2⟩
    obtain ⟨i,hi⟩ := he
    exact Finset.prod_eq_zero (f := fun j => f j (z j)) (Finset.mem_univ i) (hSupp' i (z i) hi).1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => mul_eq_zero_of_left (hg₀ z hz) _),
    Measure.restrict_restrict (by exact measurableSet_Icc),inter_eq_left.mpr hsmall]


include D hd q₀ huv in
/-- For every positive time the actual killed equal-size SDER has the
literal absorbing-left block density on the source terminal chamber.
The determinant is nonnegative there. -/
theorem absorbingLeft_equal_killedLaw_eq_sourceBlock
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
    (hInd : ∀ i j, IndepFun (fun ω s => XB i s ω) (fun ω s => YB j s ω) P)
    {t : ℝ≥0} (ht : 0 < t) :
    let O := rankedInteriorTerminal (equalFlowRankEquiv (n+1)) I
    (∀ z ∈ O, 0 ≤ q t start z) ∧
      C.killedLaw t = (volume.restrict O).withDensity (fun z => ENNReal.ofReal (q t start z)) := by
  let e := equalFlowRankEquiv (n+1)
  let O := rankedInteriorTerminal e I
  have hO : IsOpen O := isOpen_rankedInteriorTerminal e R.isOpen
  have hStart : ∀ i, start i ∈ insert wall I := by
    obtain ⟨ω,hω⟩ := Glued.state_mem_halfClosed.exists
    have h₀ : ((0:ℝ≥0) : WithTop ℝ≥0) < τ ω := by
      simpa only [WithTop.coe_zero] using C.jointLifetime_pos ω
    simpa only [C.blockPath_initial] using (hω 0 h₀).1
  have hObs := ((C.blockPath_adapted t).mono (ℱ'.le t)).measurable
  have hAlive : MeasurableSet {ω : Ω | (t : WithTop ℝ≥0) < τ ω} := by
    rw [show {ω : Ω | (t : WithTop ℝ≥0) < τ ω} = {ω | τ ω ≤ (t : WithTop ℝ≥0)}ᶜ by ext ω; simp]
    exact (ℱ'.le t _ (C.jointLifetime_isStoppingTime t)).compl
  have hSupport : ∀ᵐ z ∂C.killedLaw t, z ∈ O := by
    unfold StageSequence.killedLaw
    apply (ae_map_iff hObs.aemeasurable hO.measurableSet).mpr
    apply (ae_restrict_iff' hAlive).mpr
    exact Glued.fixedTime_blockPath_rank_interior (C := C) R D R' D' hInd ht
  have hCont : ContinuousOn (q t start) O :=
    (absorbingLeftEqualBlockDensity_continuousOn_terminal X Y G R R' D D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv (Or.inl hSigma) (NNReal.coe_pos.mpr ht) start hStart).mono
      (fun z hz => mem_univ_pi.mpr (rankedInteriorTerminal_mem_coordinates e hz))
  letI : IsFiniteMeasure (C.killedLaw t) := by unfold StageSequence.killedLaw; infer_instance
  apply measure_eq_withDensity_of_smooth_products_inside_open (C.killedLaw t) volume hO hSupport
    (q t start) hCont
  intro lo hi hlt hLU f hf hSupp
  obtain ⟨hOrd,l,r,hlr,hJ,hBox⟩ :=
    rankedInteriorTerminal_box_geometry e R.isOpen R.ordConnected (fun i => (hlt i).le) hLU
  have h := absorbingLeft_equal_killedLaw_integral_smoothProduct X Y G R R' D D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv C Glued U hSigma hcross hjoint hlr hJ lo hi hBox
    hOrd f hf hSupp ht
  simpa only [mul_comm] using h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
