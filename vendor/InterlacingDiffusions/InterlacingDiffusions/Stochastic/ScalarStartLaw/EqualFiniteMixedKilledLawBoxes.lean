module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedConditionalProductBlock
public import InterlacingDiffusions.Kernel.SmoothProductBoxIdentification
public import InterlacingDiffusions.Kernel.OrderedTerminalBoxes

/-! Positive-time fixed-start identification of the actual finite mixed
killed source law with the literal equal-size determinant. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 2400000

open Set Filter Function MeasureTheory ProbabilityTheory Matrix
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

local notation "rank" => (fun i j : Fin (n+1) => flowRankShift equalFlowRank (.inl i) (.inr j))
local notation "m" => scalarScaleDensity a b mid 1
local notation "pX" => X.actualFiniteMixedDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "pY" => Y.actualFiniteMixedDensity Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "M" => finiteMixedBlockMatrix X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "entry" => finiteMixedBlockEntry X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀

/-- The original determinant, continued to the literal closed physical
start chart used by the reflected equations. -/
def finiteMixedEqualBlockDensity (t : ℝ) (w z : ι → ℝ) : ℝ := (M rank t w z).det

local notation "q" => finiteMixedEqualBlockDensity (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "start" => Sum.elim x y

/-- At interior starts the continued determinant agrees with the
printed source determinant (18) using the full absorbed CDF. -/
theorem finiteMixedEqualBlockDensity_eq_source_interior {t : ℝ} (ht : 0 < t) (w z : ι → ℝ)
    (hw : ∀ i, w i ∈ I) (hz : ∀ i, z i ∈ I) :
    q t w z = BlockFormula.equalDensity (pX t.toNNReal) (X.absorbedRealCDF t.toNNReal)
      (pY t.toNNReal) m (fun i => w (.inl i)) (fun i => z (.inl i))
      (fun j => w (.inr j)) (fun j => z (.inr j)) := by
  unfold finiteMixedEqualBlockDensity BlockFormula.equalDensity
  apply congrArg Matrix.det
  rw [finiteMixedBlockMatrix_eq_productBlockMatrix X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY
    L hb LY hbY hρ hNoise X₀ rank ht w z (fun i => hw (.inr i))]
  funext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => rfl
    | inr j =>
      simp only [productBlockMatrix,diffusionBlockRows,Matrix.of_apply,Matrix.fromBlocks_apply₁₂,
        BlockFormula.BEqual,equalFlowRankShift_upperRight]
      rw [finiteMixedBlockCDF_eq_absorbedRealCDF X Dᵤ hNull R L hb hρ hNoise
        (mem_insert_of_mem u (hw (.inl i))) (hz (.inr j)) t]
  | inr i => cases j <;> rfl

/-- For each closed physical start the literal density is terminal
continuous on the whole interior product. -/
theorem finiteMixedEqualBlockDensity_continuousOn_terminal {t : ℝ} (ht : 0 < t) (w : ι → ℝ)
    (hw : ∀ i, w i ∈ J) : ContinuousOn (q t w) (univ.pi fun _ : ι => I) := by
  apply continuous_id.matrix_det.comp_continuousOn
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_matrix
  intro i j
  have he (z : ι → ℝ) : M rank t w z i j = entry rank i j t (w i) (z j) := by
    cases i <;> cases j <;> rfl
  have hj : MapsTo (fun z : ι → ℝ => z j) (univ.pi fun _ : ι => I) I :=
    fun z hz => mem_univ_pi.mp hz j
  have h := (finiteMixedBlockEntry_continuousOn_terminal X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY
    L hb LY hbY hρ hNoise X₀ rank i j ht (hw i)).comp (continuous_apply j).continuousOn hj
  exact continuousOn_iff_continuous_domRestrict.mp (h.congr (fun z _ => he z))

include F U V₀ G in
/-- Smooth products on ordered terminal boxes pair the actual killed SDER
law with the literal source determinant. -/
theorem finiteMixed_equal_killedLaw_integral_smoothProduct
    (hNull' : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ' 0] N)
    (hcross : ∀ i j : ι, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω) P)
    (hjoint : ∀ i j : ι, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω,
          (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω)) inferInstance) (ℱ' s) P)
    {r z : ℝ} (hrz : r ≤ z) (hJ : Icc r z ⊆ I) (lo hi : ι → ℝ)
    (hBox : ∀ j, Icc (lo j) (hi j) ⊆ Ioo r z)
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
    refine ⟨notMem_support.mp (fun hz' => hz (hSupp j (subset_tsupport _ hz'))),
      notMem_support.mp (fun hz' => hz (hSupp j (tsupport_deriv_subset (subset_tsupport _ hz'))))⟩
  have h := (F.finiteMixed_equal_productBlock_conditional_terminal_eq
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ C G U V₀ hNull'
    hcross hjoint hrz hJ f f'
    (fun j => (hf j).continuous) (fun j z _ => hfD j z) hfC lo hi hBox hOrder hSupp'
    0 t ht univ MeasurableSet.univ).2.2
  let Alive := {ω : Ω | (t : WithTop ℝ≥0) < τ ω}
  have hAlive : MeasurableSet Alive := by
    rw [show Alive = {ω | τ ω ≤ (t : WithTop ℝ≥0)}ᶜ by
      ext ω
      change (t : WithTop ℝ≥0) < τ ω ↔ ¬ τ ω ≤ (t : WithTop ℝ≥0)
      exact not_le.symm]
    exact (ℱ'.le t _ (C.jointLifetime_isStoppingTime t)).compl
  have hObs := ((C.blockPath_adapted t).mono (ℱ'.le t)).measurable
  have hTarget : (∫ z, g z ∂C.killedLaw t) =
      ∫ ω, (if (t : WithTop ℝ≥0) < τ ω then g (C.blockPath t ω) else 0) ∂P := by
    rw [StageSequence.killedLaw,integral_map hObs.aemeasurable hg.aestronglyMeasurable,
      ← integral_indicator hAlive]
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => by
      by_cases he : (t : WithTop ℝ≥0) < τ ω
      · simp only [indicator_of_mem (show ω ∈ Alive from he),ite_eq_left he]
      · simp only [indicator_of_notMem (show ω ∉ Alive from he),ite_eq_right he]
  have hZero (ω : Ω) : ((0 : ℝ≥0) : WithTop ℝ≥0) < τ ω := by
    simpa only [WithTop.coe_zero] using C.jointLifetime_pos ω
  change (∫ z, g z ∂C.killedLaw t) = ∫ z in Icc lo hi, g z * q t start z
  rw [hTarget]
  simp only [Measure.restrict_univ,NNReal.coe_zero,sub_zero,hZero,ite_true,C.blockPath_initial,
    integral_const,probReal_univ,one_smul] at h
  rw [h]
  change finiteMixedProductBlockTest X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
    (Measure.pi (fun _ : ι => volume.restrict (Icc r z))) rank g (t:ℝ) start =
      ∫ z in Icc lo hi, g z * q t start z
  unfold finiteMixedProductBlockTest
  change (∫ z, g z * q t start z ∂Measure.pi (fun _ : ι => volume.restrict (Icc r z))) = _
  rw [← Measure.restrict_pi_pi,← volume_pi]
  have hsmall : Icc lo hi ⊆ univ.pi (fun _ : ι => Icc r z) := by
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


include F U V₀ G in
/-- For every positive time the actual killed equal-size SDER has the
literal finite mixed block density on the source terminal chamber.
The determinant is nonnegative there. -/
theorem finiteMixed_equal_killedLaw_eq_sourceBlock
    (hNull' : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ' 0] N)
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
  let Glued := C.glued_of_bcPlus R hlu Dₗ Dᵤ L hb
  have hStart : ∀ i, start i ∈ J := by
    obtain ⟨ω⟩ := (nonempty_of_isProbabilityMeasure P)
    intro i
    have hκ : 0 ≤ (C.stages 0).cutoff ω := bot_le
    have h := (C.capped_state_mem_observationBox 0 0 le_rfl 0 ω).2 i (mem_univ _)
    rw [min_eq_left hκ] at h
    have hp : (C.stages 0).blockPath 0 ω = start := by
      funext j
      cases j with
      | inl j => exact (C.stages 0).upper.initial j ω
      | inr j => exact congrFun ((C.stages 0).lower.raw_initial ω) j
    rwa [hp] at h
  have hObs := ((C.blockPath_adapted t).mono (ℱ'.le t)).measurable
  have hAlive : MeasurableSet {ω : Ω | (t : WithTop ℝ≥0) < τ ω} := by
    rw [show {ω : Ω | (t : WithTop ℝ≥0) < τ ω} = {ω | τ ω ≤ (t : WithTop ℝ≥0)}ᶜ by
      ext ω
      change (t : WithTop ℝ≥0) < τ ω ↔ ¬ τ ω ≤ (t : WithTop ℝ≥0)
      exact not_le.symm]
    exact (ℱ'.le t _ (C.jointLifetime_isStoppingTime t)).compl
  have hSupport : ∀ᵐ z ∂C.killedLaw t, z ∈ O := by
    unfold StageSequence.killedLaw
    apply (ae_map_iff hObs.aemeasurable hO.measurableSet).mpr
    apply (ae_restrict_iff' hAlive).mpr
    exact Glued.fixedTime_blockPath_rank_interior (C := C) R hlu Dₗ Dᵤ RY DY hInd ht
  have hCont : ContinuousOn (q t start) O :=
    (finiteMixedEqualBlockDensity_continuousOn_terminal X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY
      L hb LY hbY hρ hNoise X₀ (NNReal.coe_pos.mpr ht) start hStart).mono
      (fun z hz => mem_univ_pi.mpr (rankedInteriorTerminal_mem_coordinates e hz))
  letI : IsFiniteMeasure (C.killedLaw t) := by unfold StageSequence.killedLaw; infer_instance
  apply measure_eq_withDensity_of_smooth_products_inside_open (C.killedLaw t) volume hO hSupport
    (q t start) hCont
  intro lo hi hlt hLU f hf hSupp
  obtain ⟨hOrd,r,z,hrz,hJ,hBox⟩ :=
    rankedInteriorTerminal_box_geometry e R.isOpen R.ordConnected (fun i => (hlt i).le) hLU
  have h := F.finiteMixed_equal_killedLaw_integral_smoothProduct X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY
    L hb LY hbY hρ hNoise X₀ C G U V₀ hNull' hcross hjoint hrz hJ lo hi hBox
    hOrd f hf hSupp ht
  simpa only [mul_comm] using h


end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
