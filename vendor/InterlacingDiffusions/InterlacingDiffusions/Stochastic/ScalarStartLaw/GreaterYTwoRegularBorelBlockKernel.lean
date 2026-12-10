module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularBlockRows
public import InterlacingDiffusions.Kernel.DensityComposition
public import InterlacingDiffusions.Kernel.RankedLiveCompactMeasureExt
public import InterlacingDiffusions.Geometry
public import InterlacingDiffusions.Analysis.GreaterYBlockProjection

/-! The literal Borel block on the closed physical carrier in the
opposite unequal orientation. The lower row is strictly ordered and
both scalar levels can start at a finite physical endpoint. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option quotPrecheck false
set_option Elab.async false
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology CompactlySupported
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
  (hlu : l < u) (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c k : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u) (hk : 0 < k)

local notation "I" => Ioo l u
local notation "J" => Icc l u
variable {nx ny : ℕ}
local notation "ι" => Fin nx ⊕ Fin ny
local notation "Pair" => (Fin nx → ℝ) × (Fin ny → ℝ)
local notation "M" => F.reverseAbsorbedBlockMatrix hlu hNull L hb R G hc hk
local notation "raw" => F.reverseAbsorbedBlockDensity hlu hNull L hb R G hc hk

/-- Actual row continuity gives joint continuity for every continuous
choice of positive time, closed physical start, and interior terminal. -/
theorem continuous_reverseAbsorbedBlockMatrix_comp
    {X : Type*} [TopologicalSpace X]
    (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (t : X → ℝ) (w : X → ι → ℝ) (z : X → ι → I)
    (ht : Continuous t) (hw : Continuous w) (hz : Continuous z)
    (htpos : ∀ q, 0 < t q) (hwJ : ∀ q i, w q i ∈ J) :
    Continuous (fun q => (M rank (t q) (w q) (z q)).det) := by
  obtain ⟨K,hK,jets,_,_,_⟩ := F.exists_reverseAbsorbedBlock_joint_row_jets hlu hNull L hb R G hc hk rank
  have hJO : J ⊆ Ioo ((4*l-u)/3) ((4*u-l)/3) :=
    fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  let e (q : X) : (ℝ × ℝ) × (ι → I) := ((t q,w q i),z q)
  have he : Continuous e := (ht.prodMk ((continuous_apply i).comp hw)).prodMk hz
  have hc := (jets i j).value.comp_continuous he (fun q =>
    ⟨⟨htpos q,hJO (hwJ q i)⟩,mem_univ _⟩)
  exact hc.congr (fun q => hK (z q) i j (t q) (w q) (htpos q) (hwJ q))

/-- The literal raw determinant is continuous in the ambient terminal
coordinates on their physical interior, for every closed physical start. -/
theorem reverseAbsorbedBlockDensity_continuousOn_terminal
    (rank : Matrix (Fin nx) (Fin ny) ℝ) {t : ℝ} (ht : 0 < t)
    (w : ι → ℝ) (hw : ∀ i, w i ∈ J) :
    ContinuousOn (raw rank t w) (univ.pi (fun _ : ι => I)) := by
  let Z := univ.pi (fun _ : ι => I)
  let z (q : Z) (i : ι) : I := ⟨q.val i,mem_univ_pi.mp q.property i⟩
  have hz : Continuous z := by
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  have hCont := F.continuous_reverseAbsorbedBlockMatrix_comp hlu hNull L hb R G hc hk
    rank (fun _ : Z => t) (fun _ : Z => w) z continuous_const continuous_const hz
    (fun _ => ht) (fun _ => hw)
  apply continuousOn_iff_continuous_domRestrict.mpr
  refine hCont.congr ?_
  intro q
  have hq : ∀ i, q.val i ∈ I := mem_univ_pi.mp q.property
  change (M rank t w (z q)).det = raw rank t w q.val
  rw [reverseAbsorbedBlockDensity,dite_eq_left hq]


variable (weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ)))
local notation "Live" => interlacingLiveSet weak J J
local notation "Terminal" => interlacingLiveSet weak I I
local notation "density" => fun (rank : Matrix (Fin nx) (Fin ny) ℝ)
  (t : ScalarPositiveTime) (x z : Pair) =>
  raw rank (t.val : ℝ) (Sum.elim x.1 x.2) (Sum.elim z.1 z.2)

/-- Both physical levels are closed at the finite walls, while the
lower coordinates retain the actual strict collision-killed carrier. -/
theorem measurableSet_reverseAbsorbedBlockLiveCarrier (hw : IsClosed weak) : MeasurableSet Live :=
  interlacingLiveSet_measurableSet hw isClosed_Icc.isLocallyClosed isClosed_Icc.isLocallyClosed

/-- The actual signed determinant is jointly Borel in positive elapsed
time, the closed physical start, and every ambient terminal point. -/
theorem measurable_reverseAbsorbedBlockDensity_joint
    (rank : Matrix (Fin nx) (Fin ny) ℝ) :
    Measurable (fun q : (ScalarPositiveTime × Live) × Pair => density rank q.1.1 q.1.2.val q.2) := by
  let X := (ScalarPositiveTime × Live) × Pair
  let S : Set X := {q | ∀ i : ι, Sum.elim q.2.1 q.2.2 i ∈ I}
  have hS : MeasurableSet S := by
    unfold S
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    cases i with
    | inl i => exact ((measurable_pi_apply i).comp measurable_snd.fst) measurableSet_Ioo
    | inr i => exact ((measurable_pi_apply i).comp measurable_snd.snd) measurableSet_Ioo
  let t (q : S) : ℝ := q.val.1.1.val
  let w (q : S) : ι → ℝ := Sum.elim q.val.1.2.val.1 q.val.1.2.val.2
  let z (q : S) (i : ι) : I := ⟨Sum.elim q.val.2.1 q.val.2.2 i,q.property i⟩
  have ht : Continuous t := NNReal.continuous_coe.comp
    (continuous_subtype_val.comp (continuous_fst.fst.comp continuous_subtype_val))
  have hw : Continuous w := by
    apply continuous_pi
    intro i
    cases i with
    | inl i =>
      exact (continuous_apply i).comp
        (continuous_fst.comp (continuous_subtype_val.comp (continuous_fst.snd.comp continuous_subtype_val)))
    | inr i =>
      exact (continuous_apply i).comp
        (continuous_snd.comp (continuous_subtype_val.comp (continuous_fst.snd.comp continuous_subtype_val)))
  have hz : Continuous z := by
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    cases i with
    | inl i => exact (continuous_apply i).comp (continuous_snd.fst.comp continuous_subtype_val)
    | inr i => exact (continuous_apply i).comp (continuous_snd.snd.comp continuous_subtype_val)
  have hwJ (q : S) (i : ι) : w q i ∈ J := by
    cases i with
    | inl i => exact q.val.1.2.property.2.2.1 i
    | inr i => exact q.val.1.2.property.2.2.2 i
  have hGood := (F.continuous_reverseAbsorbedBlockMatrix_comp hlu hNull L hb R G hc hk
    rank t w z ht hw hz (fun q => NNReal.coe_pos.mpr q.val.1.1.property) hwJ).measurable
  have hAll : Measurable (fun q : X => if hq : q ∈ S then
      (M rank (t ⟨q,hq⟩) (w ⟨q,hq⟩) (z ⟨q,hq⟩)).det else 0) :=
    hGood.dite (measurable_const : Measurable (fun _ : (Sᶜ : Set X) => (0 : ℝ))) hS
  convert hAll using 1
  funext q
  unfold reverseAbsorbedBlockDensity
  rfl

/-- The literal determinant is set to zero outside the physical
interior terminal interlacing chamber. -/
def actualReverseAbsorbedBlockTerminalDensity
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) (x : Live) (z : Pair) : ℝ≥0∞ :=
  ENNReal.ofReal (Set.indicator Terminal (density rank t x.val) z)

/-- Joint Borel dependence includes elapsed time and both physical wall starts. -/
theorem measurable_actualReverseAbsorbedBlockTerminalDensity_joint (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) :
    Measurable (fun q : (ScalarPositiveTime × Live) × Pair =>
      F.actualReverseAbsorbedBlockTerminalDensity hlu hNull L hb R G hc hk weak rank q.1.1 q.1.2 q.2) := by
  have hTerm : MeasurableSet Terminal :=
    interlacingLiveSet_measurableSet hw isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed
  have hm : Measurable (fun q : (ScalarPositiveTime × Live) × Pair =>
      Set.indicator Terminal (density rank q.1.1 q.1.2.val) q.2) :=
    (F.measurable_reverseAbsorbedBlockDensity_joint hlu hNull L hb R G hc hk weak rank).indicator
      (hTerm.preimage measurable_snd)
  exact hm.ennreal_ofReal

/-- Fixed elapsed time gives the same jointly Borel source/terminal density. -/
theorem measurable_actualReverseAbsorbedBlockTerminalDensity (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) :
    Measurable (uncurry (F.actualReverseAbsorbedBlockTerminalDensity hlu hNull L hb R G hc hk weak rank t)) := by
  let e (q : Live × Pair) : (ScalarPositiveTime × Live) × Pair := ((t,q.1),q.2)
  have he : Measurable e := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hm : Measurable ((fun q : (ScalarPositiveTime × Live) × Pair =>
      F.actualReverseAbsorbedBlockTerminalDensity hlu hNull L hb R G hc hk weak rank q.1.1 q.1.2 q.2) ∘ e) :=
    (F.measurable_actualReverseAbsorbedBlockTerminalDensity_joint hlu hNull L hb R G hc hk weak hw rank).comp he
  exact hm

/-- The actual positive-time determinant kernel against physical
interior terminal volume, retaining the closed start carrier. -/
def actualReverseAbsorbedAmbientBlockKernel (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (t : ScalarPositiveTime) : Kernel Live Pair := by
  let : SigmaFinite (terminalInterlacingVolume weak I) := by
    unfold terminalInterlacingVolume
    infer_instance
  exact densityKernel (terminalInterlacingVolume weak I)
    (F.actualReverseAbsorbedBlockTerminalDensity hlu hNull L hb R G hc hk weak rank t)

/-- The ambient row is literally the source determinant measure. -/
theorem actualReverseAbsorbedAmbientBlockKernel_apply (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) (x : Live) :
    F.actualReverseAbsorbedAmbientBlockKernel hlu hNull L hb R G hc hk weak rank t x =
      (terminalInterlacingVolume weak I).withDensity (fun z => ENNReal.ofReal (density rank t x.val z)) := by
  let : SigmaFinite (terminalInterlacingVolume weak I) := by
    unfold terminalInterlacingVolume
    infer_instance
  unfold actualReverseAbsorbedAmbientBlockKernel
  rw [densityKernel_apply _ (F.measurable_actualReverseAbsorbedBlockTerminalDensity hlu hNull L hb R G hc hk weak hw rank t)]
  apply withDensity_congr_ae
  have hT : MeasurableSet Terminal := interlacingLiveSet_measurableSet hw isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed
  filter_upwards [ae_restrict_mem hT] with z hz
  simp only [actualReverseAbsorbedBlockTerminalDensity,indicator_of_mem hz]

/-- Source and target use the same closed physical live carrier. -/
def actualReverseAbsorbedBlockKernel (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) : Kernel Live Live :=
  (F.actualReverseAbsorbedAmbientBlockKernel hlu hNull L hb R G hc hk weak rank t).comapRight
    (MeasurableEmbedding.subtype_coe (measurableSet_reverseAbsorbedBlockLiveCarrier (l := l) (u := u) weak hw))

/-- Pointwise finite density against sigma-finite terminal volume gives
an unconditional sigma-finite ambient kernel. -/
theorem actualReverseAbsorbedAmbientBlockKernel_isSFinite
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) :
    IsSFiniteKernel (F.actualReverseAbsorbedAmbientBlockKernel hlu hNull L hb R G hc hk weak rank t) := by
  let : SigmaFinite (terminalInterlacingVolume weak I) := by
    unfold terminalInterlacingVolume
    infer_instance
  apply densityKernel_isSFinite
  intro x z
  exact ENNReal.ofReal_ne_top

/-- The closed physical carrier kernel is sigma-finite before a
subprobability mass estimate is supplied. -/
theorem actualReverseAbsorbedBlockKernel_isSFinite (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) :
    IsSFiniteKernel (F.actualReverseAbsorbedBlockKernel hlu hNull L hb R G hc hk weak hw rank t) := by
  let _ := F.actualReverseAbsorbedAmbientBlockKernel_isSFinite hlu hNull L hb R G hc hk weak rank t
  unfold actualReverseAbsorbedBlockKernel
  infer_instance

/-- Embedding the carrier kernel recovers its actual ambient density. -/
theorem map_actualReverseAbsorbedBlockKernel_apply (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) (x : Live) :
    Measure.map (Subtype.val : Live → Pair)
      (F.actualReverseAbsorbedBlockKernel hlu hNull L hb R G hc hk weak hw rank t x) =
      (terminalInterlacingVolume weak I).withDensity (fun z => ENNReal.ofReal (density rank t x.val z)) := by
  let emb : MeasurableEmbedding (Subtype.val : Live → Pair) :=
    MeasurableEmbedding.subtype_coe (measurableSet_reverseAbsorbedBlockLiveCarrier (l := l) (u := u) weak hw)
  rw [actualReverseAbsorbedBlockKernel,Kernel.comapRight_apply,emb.map_comap,Subtype.range_coe,
    F.actualReverseAbsorbedAmbientBlockKernel_apply hlu hNull L hb R G hc hk weak hw rank t x]
  apply Measure.restrict_eq_self_of_ae_mem
  refine Measure.AbsolutelyContinuous.ae_le (withDensity_absolutelyContinuous _ _) ?_
  have hT : MeasurableSet Terminal := interlacingLiveSet_measurableSet hw isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed
  filter_upwards [ae_restrict_mem hT] with z hz
  exact ⟨hz.1,hz.2.1,fun i => Ioo_subset_Icc_self (hz.2.2.1 i),fun j => Ioo_subset_Icc_self (hz.2.2.2 j)⟩

/-- Positive-time observations lie in the original physical interior,
even from starts on either physical reflecting lower wall. -/
theorem actualReverseAbsorbedBlockKernel_ae_terminalInterior (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) (x : Live)
    {m : ℕ} (r : Fin m ≃ Fin nx ⊕ Fin ny) :
    ∀ᵐ z ∂F.actualReverseAbsorbedBlockKernel hlu hNull L hb R G hc hk weak hw rank t x,
      Sum.elim z.val.1 z.val.2 ∘ r ∈ scalarInteriorProduct I m := by
  let emb : MeasurableEmbedding (Subtype.val : Live → Pair) :=
    MeasurableEmbedding.subtype_coe (measurableSet_reverseAbsorbedBlockLiveCarrier (l := l) (u := u) weak hw)
  let μ := F.actualReverseAbsorbedBlockKernel hlu hNull L hb R G hc hk weak hw rank t x
  let good (z : Pair) : Prop := Sum.elim z.1 z.2 ∘ r ∈ scalarInteriorProduct I m
  change ∀ᵐ z ∂μ, good z.val
  have hIff : (∀ᵐ z ∂μ.map (Subtype.val : Live → Pair), good z) ↔ (∀ᵐ z ∂μ, good z.val) := emb.ae_map_iff
  apply hIff.mp
  rw [F.map_actualReverseAbsorbedBlockKernel_apply hlu hNull L hb R G hc hk weak hw rank t x]
  refine Measure.AbsolutelyContinuous.ae_le (withDensity_absolutelyContinuous _ _) ?_
  have hT : MeasurableSet Terminal := interlacingLiveSet_measurableSet hw isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed
  filter_upwards [ae_restrict_mem hT] with z hz j
  rcases hr : r j with i | i
  · simpa only [Function.comp_apply,hr,Sum.elim_inl] using hz.2.2.1 i
  · simpa only [Function.comp_apply,hr,Sum.elim_inr] using hz.2.2.2 i

/-- Every ranked compact test reads the actual signed source determinant
when its nonnegative integrable row is supplied. -/
theorem integral_rankedLiveCompactFunction_actualReverseAbsorbedBlockKernel (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) (x : Live)
    {m : ℕ} (r : Fin m ≃ Fin nx ⊕ Fin ny) (f : C_c((Fin m → ℝ), ℝ))
    (hInt : Integrable (density rank t x.val) (terminalInterlacingVolume weak I))
    (hNonneg : ∀ᵐ z ∂terminalInterlacingVolume weak I, 0 ≤ density rank t x.val z) :
    (∫ z : Live, rankedLiveCompactFunction r f z
      ∂F.actualReverseAbsorbedBlockKernel hlu hNull L hb R G hc hk weak hw rank t x) =
      ∫ z, density rank t x.val z * f ((rankedTerminalPairEquiv r).symm z) ∂terminalInterlacingVolume weak I := by
  let κ := F.actualReverseAbsorbedBlockKernel hlu hNull L hb R G hc hk weak hw rank t
  let e := rankedTerminalPairEquiv r
  let g (z : Pair) := f (e.symm z)
  let emb : MeasurableEmbedding (Subtype.val : Live → Pair) :=
    MeasurableEmbedding.subtype_coe (measurableSet_reverseAbsorbedBlockLiveCarrier (l := l) (u := u) weak hw)
  have he (z : Live) : e.symm z.val = Sum.elim z.val.1 z.val.2 ∘ r := by
    simpa only [e,MeasurableEquiv.apply_symm_apply] using
      (rankedTerminalPairEquiv_regroup r (e.symm z.val)).symm
  calc
    _ = ∫ z : Live, g z.val ∂κ x := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by simp only [g,he,rankedLiveCompactFunction_apply]
    _ = ∫ z, g z ∂(Measure.map (Subtype.val : Live → Pair) (κ x)) := (emb.integral_map g).symm
    _ = ∫ z, g z ∂(terminalInterlacingVolume weak I).withDensity
        (fun z => ENNReal.ofReal (density rank t x.val z)) := by
      rw [F.map_actualReverseAbsorbedBlockKernel_apply hlu hNull L hb R G hc hk weak hw rank t x]
    _ = _ := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hInt.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [hNonneg] with z hz
      simp only [ENNReal.toReal_ofReal hz,smul_eq_mul,g,e]

/-- An actual ambient row mass bound transports unchanged to the
closed carrier realization. -/
theorem actualReverseAbsorbedBlockKernel_apply_univ_le_one_of_mass (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) (x : Live)
    (hMass : ((terminalInterlacingVolume weak I).withDensity
      (fun z => ENNReal.ofReal (density rank t x.val z))) univ ≤ 1) :
    (F.actualReverseAbsorbedBlockKernel hlu hNull L hb R G hc hk weak hw rank t x) univ ≤ 1 := by
  rwa [← F.map_actualReverseAbsorbedBlockKernel_apply hlu hNull L hb R G hc hk weak hw rank t x,
    Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ] at hMass

/-- The resulting live kernel is uniformly finite once the actual
collision-killed ambient row masses have been identified. -/
theorem actualReverseAbsorbedBlockKernel_isFinite_of_mass (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime)
    (hMass : ∀ x : Live, ((terminalInterlacingVolume weak I).withDensity
      (fun z => ENNReal.ofReal (density rank t x.val z))) univ ≤ 1) :
    IsFiniteKernel (F.actualReverseAbsorbedBlockKernel hlu hNull L hb R G hc hk weak hw rank t) :=
  ⟨⟨1,ENNReal.one_lt_top,fun x => F.actualReverseAbsorbedBlockKernel_apply_univ_le_one_of_mass
    hlu hNull L hb R G hc hk weak hw rank t x (hMass x)⟩⟩

/-- The compact-test safety bound depends only on its supremum norm
and an actual subprobability row mass. -/
theorem abs_integral_rankedLiveCompactFunction_actualReverseAbsorbedBlockKernel_le
    (hw : IsClosed weak) (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (t : ScalarPositiveTime) (x : Live) {m : ℕ} (r : Fin m ≃ Fin nx ⊕ Fin ny)
    (f : C_c((Fin m → ℝ), ℝ))
    (hMass : (F.actualReverseAbsorbedBlockKernel hlu hNull L hb R G hc hk weak hw rank t x) univ ≤ 1) :
    |∫ z, rankedLiveCompactFunction r f z
      ∂F.actualReverseAbsorbedBlockKernel hlu hNull L hb R G hc hk weak hw rank t x| ≤ ‖f.toBoundedContinuousFunction‖ := by
  let μ := F.actualReverseAbsorbedBlockKernel hlu hNull L hb R G hc hk weak hw rank t x
  let _ : IsFiniteMeasure μ := ⟨hMass.trans_lt ENNReal.one_lt_top⟩
  have hBound : ∀ᵐ z ∂μ, ‖rankedLiveCompactFunction r f z‖ ≤ ‖f.toBoundedContinuousFunction‖ :=
    ae_of_all _ fun z => f.toBoundedContinuousFunction.norm_coe_le_norm _
  have hμ : μ.real univ ≤ 1 := by
    change (μ univ).toReal ≤ 1
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_mono ENNReal.one_ne_top (show μ univ ≤ 1 from hMass))
  exact (norm_integral_le_of_norm_le_const hBound).trans
    (by simpa only [mul_one,Real.norm_eq_abs] using mul_le_mul_of_nonneg_left hμ (norm_nonneg f.toBoundedContinuousFunction))

/-- A joint positive-time realization makes elapsed-time and starting
state dependence simultaneously measurable on the closed carrier. -/
def actualReverseAbsorbedTimeBlockKernel (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) : Kernel (ScalarPositiveTime × Live) Live := by
  let : SigmaFinite (terminalInterlacingVolume weak I) := by
    unfold terminalInterlacingVolume
    infer_instance
  exact (densityKernel (terminalInterlacingVolume weak I) (fun tx : ScalarPositiveTime × Live =>
    F.actualReverseAbsorbedBlockTerminalDensity hlu hNull L hb R G hc hk weak rank tx.1 tx.2)).comapRight
      (MeasurableEmbedding.subtype_coe (measurableSet_reverseAbsorbedBlockLiveCarrier (l := l) (u := u) weak hw))

/-- Fixing the elapsed time recovers the original carrier-valued kernel. -/
theorem actualReverseAbsorbedTimeBlockKernel_apply (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) (x : Live) :
    F.actualReverseAbsorbedTimeBlockKernel hlu hNull L hb R G hc hk weak hw rank (t,x) =
      F.actualReverseAbsorbedBlockKernel hlu hNull L hb R G hc hk weak hw rank t x := by
  let : SigmaFinite (terminalInterlacingVolume weak I) := by
    unfold terminalInterlacingVolume
    infer_instance
  rw [actualReverseAbsorbedTimeBlockKernel,actualReverseAbsorbedBlockKernel]
  rw [Kernel.comapRight_apply,Kernel.comapRight_apply,actualReverseAbsorbedAmbientBlockKernel]
  rw [densityKernel_apply _ (F.measurable_actualReverseAbsorbedBlockTerminalDensity_joint hlu hNull L hb R G hc hk weak hw rank),
    densityKernel_apply _ (F.measurable_actualReverseAbsorbedBlockTerminalDensity hlu hNull L hb R G hc hk weak hw rank t)]

/-- Both levels use the closed finite physical interval. Strict lower
ordering is the live collision-killed condition. -/
def twoRegularGreaterYBlockLiveSet (l u : ℝ) (n : ℕ) :
    Set ((Fin n → ℝ) × (Fin (n+1) → ℝ)) :=
  interlacingLiveSet {z | greaterYInterlaces z.1 z.2} (Icc l u) (Icc l u)

/-- The literal greater-Y kernel for an absorbing primal and a dual
reflected at both finite physical endpoints. -/
def actualTwoRegularGreaterYBlockKernel {n : ℕ} (t : ScalarPositiveTime) :
    Kernel (twoRegularGreaterYBlockLiveSet l u n) (twoRegularGreaterYBlockLiveSet l u n) :=
  F.actualReverseAbsorbedBlockKernel hlu hNull L hb R G hc hk
    {z | greaterYInterlaces z.1 z.2} (isClosed_greaterYInterlacing n) (greaterYRankStep n) t

/-- The specialized greater-Y kernel has unconditional sigma-finite rows. -/
theorem actualTwoRegularGreaterYBlockKernel_isSFinite {n : ℕ} (t : ScalarPositiveTime) :
    IsSFiniteKernel (F.actualTwoRegularGreaterYBlockKernel (n := n) hlu hNull L hb R G hc hk t) :=
  F.actualReverseAbsorbedBlockKernel_isSFinite hlu hNull L hb R G hc hk _
    (isClosed_greaterYInterlacing n) (greaterYRankStep n) t

/-- The positive-time greater-Y transition is jointly Borel in elapsed
time and the entire closed physical starting configuration. -/
theorem measurable_actualTwoRegularGreaterYBlockKernel {n : ℕ} :
    Measurable (fun tx : ScalarPositiveTime × twoRegularGreaterYBlockLiveSet l u n =>
      F.actualTwoRegularGreaterYBlockKernel hlu hNull L hb R G hc hk tx.1 tx.2) := by
  let relation := {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2}
  let κ := F.actualReverseAbsorbedTimeBlockKernel hlu hNull L hb R G hc hk relation
    (isClosed_greaterYInterlacing n) (greaterYRankStep n)
  have hEq (tx : ScalarPositiveTime × twoRegularGreaterYBlockLiveSet l u n) :
      κ tx = F.actualTwoRegularGreaterYBlockKernel hlu hNull L hb R G hc hk tx.1 tx.2 :=
    F.actualReverseAbsorbedTimeBlockKernel_apply hlu hNull L hb R G hc hk relation
      (isClosed_greaterYInterlacing n) (greaterYRankStep n) tx.1 tx.2
  have hFun : (fun tx : ScalarPositiveTime × twoRegularGreaterYBlockLiveSet l u n =>
      F.actualTwoRegularGreaterYBlockKernel hlu hNull L hb R G hc hk tx.1 tx.2) = ⇑κ :=
    funext (fun tx => (hEq tx).symm)
  rw [hFun]
  exact Kernel.measurable _

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
