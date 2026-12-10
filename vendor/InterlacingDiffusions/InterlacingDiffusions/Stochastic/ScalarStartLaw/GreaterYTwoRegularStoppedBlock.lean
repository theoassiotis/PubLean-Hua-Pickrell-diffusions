module

public import InterlacingDiffusions.Stochastic.C12IntegratedReflectedRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularBlockRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularProductBlock

/-! The compact integrated backward determinant has zero stopped
increment on each earlier filtration event. Both types of reflection
are present on the original probability space. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Matrix Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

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
local notation "O" => Ioo ((4*l-u)/3) ((4*u-l)/3)
local notation "Even" => Ioo (2*l-u) (2*u-l)
local notation "T₀" => Ioi (0 : ℝ)
local notation "mid" => ((l+u)/2)
local notation "m" => scalarSpeedDensity E.diffusion E.drift mid 1

variable {nx ny : ℕ}
local notation "ι" => Fin nx ⊕ Fin ny

local notation "Q₀" => F.reverseAbsorbedProductBlockTest hlu hNull L hb R G hc hk
local notation "M" => F.reverseAbsorbedBlockMatrix hlu hNull L hb R G hc hk

include G hc hk in
private theorem reverseAbsorbedProductBlockTest_eq_compact_integral
    {H : Set (ι → ℝ)} (hH : MeasurableSet H)
    (μ : Measure (ι → ℝ)) (hμH : μ.restrict H = μ)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (f : (ι → ℝ) → ℝ)
    (zI : H → ι → I) (hzI : ∀ z i, (zI z i).val = z.val i)
    (K : (ι → I) → ι → ℝ → ℝ → ι → ℝ)
    (hK : ∀ z i j t w, 0 < t → (∀ r, w r ∈ J) → K z i t (w i) j = M rank t w z i j)
    {t : ℝ} {v : ι → ℝ} (ht : 0 < t) (hv : ∀ i, v i ∈ J) :
    (∫ z : H, f z.val * rowKernelDet (K (zI z)) t v ∂μ.comap Subtype.val) =
      Q₀ μ rank f t v := by
  let g (z : ι → ℝ) := f z * F.reverseAbsorbedBlockDensity hlu hNull L hb R G hc hk rank t v z
  change (∫ z : H, f z.val * _ ∂μ.comap Subtype.val) = ∫ z, g z ∂μ
  trans (∫ z : H, g z.val ∂μ.comap Subtype.val)
  · apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      change f z.val * rowKernelDet (K (zI z)) t v = g z.val
      unfold g
      apply congrArg (f z.val * ·)
      have hzi (i : ι) : z.val i ∈ I := hzI z i ▸ (zI z i).property
      rw [reverseAbsorbedBlockDensity,dite_eq_left hzi]
      have hza : (fun i => (⟨z.val i,hzi i⟩ : I)) = zI z :=
        funext fun i => Subtype.ext (hzI z i).symm
      rw [hza]
      unfold rowKernelDet
      exact congrArg Matrix.det (funext fun i => funext fun j => hK (zI z) i j t v ht hv)
  · rw [integral_subtype_comap hH,hμH]

include G hc hk in
/-- Joint continuity at positive times of the literal compact terminal
test, including when a starting coordinate is at a physical wall. -/
theorem reverseAbsorbedProductBlockTest_continuousOn
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I)
    (μ : Measure (ι → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox nx ny KX KY))
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (f : (ι → ℝ) → ℝ) (hf : Continuous f) :
    ContinuousOn (fun v : ℝ × (ι → ℝ) => Q₀ μ rank f v.1 v.2)
      (T₀ ×ˢ (univ.pi fun _ : ι => J)) := by
  let H := blockTerminalBox nx ny KX KY
  have hH : IsCompact H := isCompact_univ_pi fun i => by cases i <;> assumption
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH
  let _ : IsFiniteMeasure μ := ⟨(hμ univ).trans_lt
    (by simpa only [Measure.restrict_apply_univ] using hH.measure_lt_top (μ := volume))⟩
  let ν : Measure H := μ.comap Subtype.val
  let _ : IsFiniteMeasure ν := isFiniteMeasure_compactSubtype μ hH
  have hμH : μ.restrict H = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_mono hμ (ae_restrict_mem hH.measurableSet))
  let zI (z : H) (i : ι) : I :=
    ⟨z.val i,by
      have hi := mem_univ_pi.mp z.property i
      cases i with
      | inl j => exact hKXI hi
      | inr j => exact hKYI hi⟩
  have hzI : Continuous zI := continuous_pi fun i =>
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  obtain ⟨K,hK,Jets,_,_,_⟩ := F.exists_reverseAbsorbedBlock_joint_row_jets hlu hNull L hb R G hc hk rank
  let D₀ (_ : ι) := T₀ ×ˢ O
  have hD₀ (i : ι) : IsOpen (D₀ i) := isOpen_Ioi.prod isOpen_Ioo
  let K₀ (z : H) := K (zI z)
  let J₀ (i j : ι) := (Jets i j).comp_terminal zI hzI
  let Q := C12JointFamilyOn.rowDeterminant K₀ D₀ hD₀ J₀
  have hfH : Continuous (fun p : (ℝ × (ι → ℝ)) × H => f p.2.val) :=
    hf.comp (continuous_subtype_val.comp continuous_snd)
  let g (v : ℝ × (ι → ℝ)) (z : H) := f z.val * rowKernelDet (K₀ z) v.1 v.2
  have hg : ContinuousOn (Function.uncurry g) (C12RowDeterminant.domain D₀ ×ˢ univ) :=
    hfH.continuousOn.mul Q.value
  have hI := CompactParametricIntegral.continuousOn_integral ν hg
  have hJO : J ⊆ O := fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hS : T₀ ×ˢ (univ.pi fun _ : ι => J) ⊆ C12RowDeterminant.domain D₀ :=
    fun v hv i => ⟨hv.1,hJO (mem_univ_pi.mp hv.2 i)⟩
  refine (hI.mono hS).congr ?_
  intro v hv
  exact (F.reverseAbsorbedProductBlockTest_eq_compact_integral hlu hNull L hb R G hc hk
    hH.measurableSet μ hμH rank f zI (fun _ _ => rfl) K hK hv.1 (mem_univ_pi.mp hv.2)).symm

include G hc hk in
/-- The actual regular block has zero mean increment on a common stopped
prefix. Upper pushes occur at adjacent lower coordinates, and lower
pushes occur at the fixed physical reflectors. -/
theorem reverseAbsorbed_reflectedPrefix_product_block_closed_exit_setIntegral_increment_zero
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (brownian : ι → ℝ≥0 → Ω' → ℝ) (hB' : ∀ i, IsBrownianReal (brownian i) P')
    (ℱ' : Filtration ℝ≥0 mΩ') (hBa' : ∀ i, StronglyAdapted ℱ' (brownian i))
    (hind' : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => brownian i t ω-brownian i s ω) inferInstance) (ℱ' s) P')
    (hcross : ∀ i k, i ≠ k → ∀ s t, s ≤ t →
      IndepFun (fun ω => brownian i t ω-brownian i s ω) (fun ω => brownian k t ω-brownian k s ω) P')
    (hjoint : ∀ i k, i ≠ k → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        (brownian i t ω-brownian i s ω,brownian k t ω-brownian k s ω)) inferInstance) (ℱ' s) P')
    (primal dual : ℝ → ℝ) (hPrimal : EqOn primal E.dualDrift J) (hDual : EqOn dual E.drift J)
    {lower upper : ι → Ω' → C(ℝ≥0, ℝ)} {κ : Ω' → ℝ≥0}
    (S : ∀ i, ReflectedPrefixEquation P' (brownian i) (hB' i) ℱ' (hBa' i) (hind' i)
      (fun x => Real.sqrt (2*a x)) (Sum.elim (fun _ : Fin nx => primal) (fun _ : Fin ny => dual) i)
      (lower i) (upper i) κ)
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I)
    (μ : Measure (ι → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox nx ny KX KY))
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (f : (ι → ℝ) → ℝ) (hf : Continuous f)
    (θ : ℝ) (C : Set (ℝ × (ι → ℝ))) (hC : IsCompact C)
    (hgeom : ∀ z ∈ C, 0 < θ-z.1 ∧ ∀ i, z.2 i ∈ J)
    (htrace : ∀ᵐ ω ∂P', ∀ r ≤ κ ω, ((r : ℝ),fun i => (S i).path r ω) ∈ C)
    (hX : ∀ᵐ ω ∂P', ∀ r ≤ κ ω, ∀ i : Fin nx,
      (S (.inl i)).path r ω = lower (.inl i) ω r ∨ (S (.inl i)).path r ω = upper (.inl i) ω r →
      ∃ j : Fin ny, (S (.inl i)).path r ω = (S (.inr j)).path r ω)
    (hY : ∀ᵐ ω ∂P', ∀ r ≤ κ ω, ∀ j : Fin ny,
      (S (.inr j)).path r ω = lower (.inr j) ω r ∨ (S (.inr j)).path r ω = upper (.inr j) ω r →
      (S (.inr j)).path r ω = l ∨ (S (.inr j)).path r ω = u)
    (q : ℝ≥0 → Ω' → ℝ) (hqa : StronglyAdapted ℱ' q)
    (hqc : ∀ᵐ ω ∂P', Continuous (fun r => q r ω)) (T s t : ℝ≥0) (hst : s ≤ t)
    (hcut : ∀ᵐ ω ∂P', min t (boundedClosedExitTime q T ω) ≤ κ ω)
    (A₀ : Set Ω') (hA₀ : MeasurableSet[ℱ' s] A₀) :
    let Q (r : ℝ) := Q₀ μ rank f (θ-r)
    let ρ (r : ℝ≥0) (ω : Ω') := min r (boundedClosedExitTime q T ω)
    let w (r : ℝ≥0) (ω : Ω') (i : ι) := (S i).path r ω
    let Δ (ω : Ω') := Q (ρ t ω) (w (ρ t ω) ω) - Q (ρ s ω) (w (ρ s ω) ω)
    Integrable Δ P' ∧ (∫ ω in A₀, Δ ω ∂P') = 0 := by
  let H := blockTerminalBox nx ny KX KY
  have hH : IsCompact H := isCompact_univ_pi fun i => by cases i <;> assumption
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH
  let _ : IsFiniteMeasure μ := ⟨(hμ univ).trans_lt
    (by simpa only [Measure.restrict_apply_univ] using hH.measure_lt_top (μ := volume))⟩
  let ν : Measure H := μ.comap Subtype.val
  let _ : IsFiniteMeasure ν := isFiniteMeasure_compactSubtype μ hH
  have hμH : μ.restrict H = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_mono hμ (ae_restrict_mem hH.measurableSet))
  let zI (z : H) (i : ι) : I :=
    ⟨z.val i,by
      have hi := mem_univ_pi.mp z.property i
      cases i with
      | inl j => exact hKXI hi
      | inr j => exact hKYI hi⟩
  have hzI : Continuous zI := continuous_pi fun i =>
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  obtain ⟨K,hK,Jets,hPDE,hmove,hwall⟩ :=
    F.exists_reverseAbsorbedBlock_joint_row_jets hlu hNull L hb R G hc hk rank
  let Dom (_ : ι) := T₀ ×ˢ O
  have hDom (i : ι) : IsOpen (Dom i) := isOpen_Ioi.prod isOpen_Ioo
  let row (z : H) := K (zI z)
  let jets (i j : ι) := (Jets i j).comp_terminal zI hzI
  let w (r : ℝ≥0) (ω : Ω') (i : ι) := (S i).path r ω
  have hJO : J ⊆ O := fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hCU : C ⊆ C12IntegratedRows.domain Dom θ := fun q hq i =>
    ⟨(hgeom q hq).1,hJO ((hgeom q hq).2 i)⟩
  have hP : ∀ᵐ ω ∂P', ∀ r ≤ κ ω, ∀ (z : H) i j,
      ((jets i j).jets z).time (θ-r) (w r ω i) =
        a (w r ω i) * ((jets i j).jets z).hessian (θ-r) (w r ω i) 1 1 +
        (Sum.elim (fun _ : Fin nx => primal) (fun _ : Fin ny => dual) i) (w r ω i) *
          ((jets i j).jets z).space (θ-r) (w r ω i) 1 := by
    filter_upwards [htrace] with ω ht r hr z i j
    obtain ⟨hθ,hw⟩ := hgeom _ (ht r hr)
    have hx := hw i
    rw [← E.diffusion_eq hx]
    cases i with
    | inl i =>
      simp only [Sum.elim_inl]
      rw [show primal (w r ω (.inl i)) = E.dualDrift (w r ω (.inl i)) from hPrimal hx]
      exact hPDE (zI z) (.inl i) j _ _ hθ hx
    | inr i =>
      simp only [Sum.elim_inr]
      rw [show dual (w r ω (.inr i)) = E.drift (w r ω (.inr i)) from hDual hx]
      exact hPDE (zI z) (.inr i) j _ _ hθ hx
  have hcontact : ∀ᵐ ω ∂P', ∀ r ≤ κ ω, ∀ i,
      w r ω i = lower i ω r ∨ w r ω i = upper i ω r →
      ∀ z : H, (∀ j, ((jets i j).jets z).space (θ-r) (w r ω i) 1 = 0) ∨
        ∃ k ≠ i, ∃ c₀ : ℝ, ∀ j, ((jets i j).jets z).space (θ-r) (w r ω i) 1 =
          c₀ * row z k (θ-r) (w r ω k) j := by
    filter_upwards [htrace,hX,hY] with ω ht hx hy r hr i hi z
    obtain ⟨hθ,hw⟩ := hgeom _ (ht r hr)
    cases i with
    | inl i =>
      obtain ⟨j,hj⟩ := hx r hr i hi
      refine Or.inr ⟨.inr j,Sum.inr_ne_inl,-m (w r ω (.inl i)),fun k => ?_⟩
      change ((Jets (.inl i) k).jets (zI z)).space (θ-r) (w r ω (.inl i)) 1 =
        -m (w r ω (.inl i)) * K (zI z) (.inr j) (θ-r) (w r ω (.inr j)) k
      rw [← show w r ω (.inl i) = w r ω (.inr j) from hj]
      exact hmove (zI z) i j k _ _ hθ (hw (.inl i))
    | inr i =>
      left
      intro j
      change ((Jets (.inr i) j).jets (zI z)).space (θ-r) (w r ω (.inr i)) 1 = 0
      rcases hy r hr i hi with hl | hu
      · rw [show w r ω (.inr i) = l from hl]
        exact (hwall (zI z) i j _ hθ).1
      · rw [show w r ω (.inr i) = u from hu]
        exact (hwall (zI z) i j _ hθ).2
  have ha : ∀ᵐ ω ∂P', ∀ r ≤ κ ω, ∀ i, 0 ≤ a (w r ω i) := by
    filter_upwards [htrace] with ω ht r hr i
    rw [← E.diffusion_eq ((hgeom _ (ht r hr)).2 i)]
    exact (E.regular.positive _ (mem_univ _)).le
  have hσ : ContinuousOn (fun x : ℝ => Real.sqrt (2*a x)) J := by
    have hc₀ : ContinuousOn a J :=
      (E.regular.diffusion.continuousOn.mono (subset_univ J)).congr (fun _ hx => (E.diffusion_eq hx).symm)
    exact (continuousOn_const.mul hc₀).sqrt
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ
  have hnoise (i : ι) : ∀ᵐ ω ∂P', ∀ r ≤ κ ω,
      ‖Real.sqrt (2*a (w r ω i))‖ ≤ (N.toNNReal : ℝ) := by
    filter_upwards [htrace] with ω ht r hr
    exact (hN _ ((hgeom _ (ht r hr)).2 i)).trans (Real.le_coe_toNNReal N)
  have hmean := reflectedPrefix_integrated_rows_closed_exit_setIntegral_increment_zero
    brownian hB' ℱ' hBa' hind' hcross hjoint (fun _ => a)
    (Sum.elim (fun _ : Fin nx => primal) (fun _ : Fin ny => dual)) S
    ν (fun z : H => f z.val) (hf.comp continuous_subtype_val) row Dom hDom jets θ C hC hCU
    htrace ha hP hcontact q hqa hqc T s t hst hcut (fun _ => N.toNNReal) hnoise A₀ hA₀
  let Q (r : ℝ) := Q₀ μ rank f (θ-r)
  let Qe (r : ℝ) (v : ι → ℝ) := ∫ z : H, f z.val * rowKernelDet (row z) (θ-r) v ∂ν
  have hTest (r : ℝ) (v : ι → ℝ) (hv : (r,v) ∈ C) : Qe r v = Q r v := by
    obtain ⟨ht,hvJ⟩ := hgeom _ hv
    exact F.reverseAbsorbedProductBlockTest_eq_compact_integral hlu hNull L hb R G hc hk
      hH.measurableSet μ hμH rank f zI (fun _ _ => rfl) K hK ht hvJ
  let ρ (r : ℝ≥0) (ω : Ω') := min r (boundedClosedExitTime q T ω)
  have heq : (fun ω => Qe (ρ t ω) (w (ρ t ω) ω)-Qe (ρ s ω) (w (ρ s ω) ω)) =ᵐ[P']
      (fun ω => Q (ρ t ω) (w (ρ t ω) ω)-Q (ρ s ω) (w (ρ s ω) ω)) := by
    filter_upwards [htrace,hcut] with ω ht hct
    rw [hTest _ _ (ht (ρ t ω) hct),hTest _ _ (ht (ρ s ω) ((min_le_min hst le_rfl).trans hct))]
  exact ⟨hmean.1.congr heq,(integral_congr_ae (ae_restrict_of_ae heq)).symm.trans hmean.2⟩

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
