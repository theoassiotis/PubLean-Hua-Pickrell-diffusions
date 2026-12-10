module

public import InterlacingDiffusions.Stochastic.C12IntegratedReflectedRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftBlockRows

/-! The stopped signed kernel identity with the actual absorbing-left
primal rows and reflecting-left dual rows. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology
open InterlacingDiffusions.Analysis
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

section Entries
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
  (hEnd : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
    scalarFellerUpperN a b I c k q₀.val = ⊤)

local notation "Q₀" => absorbingLeftProductBlockTest X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

include D hd q₀ huv hEnd in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2100000 in
/-- The actual signed absorbing-left determinant has zero stopped
increment on each past event. Upper reflection occurs at moving lower
coordinates and lower reflection occurs at the physical wall. -/
theorem absorbingLeft_reflectedPrefix_product_block_closed_exit_setIntegral_increment_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {nx ny : ℕ}
    (brownian : (Fin nx ⊕ Fin ny) → ℝ≥0 → Ω → ℝ) (hB' : ∀ i, IsBrownianReal (brownian i) P)
    (ℱ' : Filtration ℝ≥0 mΩ) (hBa' : ∀ i, StronglyAdapted ℱ' (brownian i))
    (hind' : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => brownian i t ω-brownian i s ω) inferInstance) (ℱ' s) P)
    (hcross : ∀ i k, i ≠ k → ∀ s t, s ≤ t →
      IndepFun (fun ω => brownian i t ω-brownian i s ω) (fun ω => brownian k t ω-brownian k s ω) P)
    (hjoint : ∀ i k, i ≠ k → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        (brownian i t ω-brownian i s ω,brownian k t ω-brownian k s ω)) inferInstance) (ℱ' s) P)
    {lower upper : (Fin nx ⊕ Fin ny) → Ω → C(ℝ≥0, ℝ)} {κ : Ω → ℝ≥0}
    (S : ∀ i, ReflectedPrefixEquation P (brownian i) (hB' i) ℱ' (hBa' i) (hind' i)
      (fun x => Real.sqrt (2*a x)) (Sum.elim (fun _ : Fin nx => b) (fun _ : Fin ny => d) i)
      (lower i) (upper i) κ)
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I)
    (μ : Measure ((Fin nx ⊕ Fin ny) → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox nx ny KX KY))
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (f : ((Fin nx ⊕ Fin ny) → ℝ) → ℝ) (hf : Continuous f)
    (θ : ℝ) (n : ℕ) (C : Set (ℝ × ((Fin nx ⊕ Fin ny) → ℝ))) (hC : IsCompact C)
    (hgeom : ∀ z ∈ C, 0 < θ-z.1 ∧ ∀ i, z.2 i ∈ Icc wall (W.cutoff n))
    (htrace : ∀ᵐ ω ∂P, ∀ r ≤ κ ω, ((r : ℝ),fun i => (S i).path r ω) ∈ C)
    (hX : ∀ᵐ ω ∂P, ∀ r ≤ κ ω, ∀ i : Fin nx,
      (S (.inl i)).path r ω = lower (.inl i) ω r ∨ (S (.inl i)).path r ω = upper (.inl i) ω r →
      ∃ j : Fin ny, (S (.inl i)).path r ω = (S (.inr j)).path r ω)
    (hY : ∀ᵐ ω ∂P, ∀ r ≤ κ ω, ∀ j : Fin ny,
      (S (.inr j)).path r ω = lower (.inr j) ω r ∨ (S (.inr j)).path r ω = upper (.inr j) ω r →
      (S (.inr j)).path r ω = wall)
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ' q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun r => q r ω)) (T s t : ℝ≥0) (hst : s ≤ t)
    (hcut : ∀ᵐ ω ∂P, min t (boundedClosedExitTime q T ω) ≤ κ ω)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ' s] A₀) :
    let Q (r : ℝ) := Q₀ μ rank f (θ-r)
    let ρ (r : ℝ≥0) (ω : Ω) := min r (boundedClosedExitTime q T ω)
    let w (r : ℝ≥0) (ω : Ω) (i : Fin nx ⊕ Fin ny) := (S i).path r ω
    let Δ (ω : Ω) := Q (ρ t ω) (w (ρ t ω) ω) - Q (ρ s ω) (w (ρ s ω) ω)
    Integrable Δ P ∧ (∫ ω in A₀, Δ ω ∂P) = 0 := by
  let ι := Fin nx ⊕ Fin ny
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
  obtain ⟨O,hO,hchart,K,hK,J,hPDE,hmove,hwall⟩ :=
    exists_absorbingLeftBlock_joint_row_jets X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v
      huv hEnd rank n
  let Dom (_ : ι) := Ioi (0 : ℝ) ×ˢ O
  have hDom (i : ι) : IsOpen (Dom i) := isOpen_Ioi.prod hO
  let row (z : H) := K (zI z)
  let jets (i j : ι) := (J i j).comp_terminal zI hzI
  let w (r : ℝ≥0) (ω : Ω) (i : ι) := (S i).path r ω
  have hCU : C ⊆ C12IntegratedRows.domain Dom θ := fun q hq i =>
    ⟨(hgeom q hq).1,hchart ((hgeom q hq).2 i)⟩
  have hP : ∀ᵐ ω ∂P, ∀ r ≤ κ ω, ∀ (z : H) i j,
      ((jets i j).jets z).time (θ-r) (w r ω i) =
        a (w r ω i) * ((jets i j).jets z).hessian (θ-r) (w r ω i) 1 1 +
        (Sum.elim (fun _ : Fin nx => b) (fun _ : Fin ny => d) i) (w r ω i) *
          ((jets i j).jets z).space (θ-r) (w r ω i) 1 := by
    filter_upwards [htrace] with ω ht r hr z i j
    obtain ⟨hθ,hw⟩ := hgeom _ (ht r hr)
    exact hPDE (zI z) i j _ _ hθ (hw i)
  have hcontact : ∀ᵐ ω ∂P, ∀ r ≤ κ ω, ∀ i,
      w r ω i = lower i ω r ∨ w r ω i = upper i ω r →
      ∀ z : H, (∀ j, ((jets i j).jets z).space (θ-r) (w r ω i) 1 = 0) ∨
        ∃ k ≠ i, ∃ m : ℝ, ∀ j, ((jets i j).jets z).space (θ-r) (w r ω i) 1 =
          m * row z k (θ-r) (w r ω k) j := by
    filter_upwards [htrace,hX,hY] with ω ht hx hy r hr i hi z
    obtain ⟨hθ,hw⟩ := hgeom _ (ht r hr)
    cases i with
    | inl i =>
      obtain ⟨j,hj⟩ := hx r hr i hi
      refine Or.inr ⟨.inr j,Sum.inr_ne_inl,-scalarScaleDensity a b c k (w r ω (.inl i)),?_⟩
      intro c'
      change ((J (.inl i) c').jets (zI z)).space (θ-r) (w r ω (.inl i)) 1 =
        -scalarScaleDensity a b c k (w r ω (.inl i)) * K (zI z) (.inr j) (θ-r) (w r ω (.inr j)) c'
      have hj' : w r ω (.inr j) = w r ω (.inl i) := hj.symm
      rw [hj']
      exact hmove (zI z) i j c' _ _ hθ (hw (.inl i))
    | inr j =>
      left
      intro c'
      change ((J (.inr j) c').jets (zI z)).space (θ-r) (w r ω (.inr j)) 1 = 0
      have hj' : w r ω (.inr j) = wall := hy r hr j hi
      rw [hj']
      exact hwall (zI z) j c' _ hθ
  have ha : ∀ᵐ ω ∂P, ∀ r ≤ κ ω, ∀ i, 0 ≤ a (w r ω i) := by
    filter_upwards [htrace] with ω ht r hr i
    exact (D.positive_on_compact R (W.chart_subset n) _ ((hgeom _ (ht r hr)).2 i)).le
  have hσ : ContinuousOn (fun x : ℝ => Real.sqrt (2*a x)) (Icc wall (W.cutoff n)) :=
    (continuousOn_const.mul (D.continuousOn_compact R (W.chart_subset n)).1).sqrt
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ
  have hnoise (i : ι) : ∀ᵐ ω ∂P, ∀ r ≤ κ ω,
      ‖Real.sqrt (2*a (w r ω i))‖ ≤ (N.toNNReal : ℝ) := by
    filter_upwards [htrace] with ω ht r hr
    exact (hN _ ((hgeom _ (ht r hr)).2 i)).trans (Real.le_coe_toNNReal N)
  have hmean := reflectedPrefix_integrated_rows_closed_exit_setIntegral_increment_zero
    brownian hB' ℱ' hBa' hind' hcross hjoint (fun _ => a)
    (Sum.elim (fun _ : Fin nx => b) (fun _ : Fin ny => d)) S
    ν (fun z : H => f z.val) (hf.comp continuous_subtype_val) row Dom hDom jets θ C hC hCU
    htrace ha hP hcontact q hqa hqc T s t hst hcut (fun _ => N.toNNReal) hnoise A₀ hA₀
  let Q (r : ℝ) := Q₀ μ rank f (θ-r)
  let Qe (r : ℝ) (v : ι → ℝ) := ∫ z : H, f z.val * rowKernelDet (row z) (θ-r) v ∂ν
  have hTest (r : ℝ) (v' : ι → ℝ) (hv : (r,v') ∈ C) : Qe r v' = Q r v' := by
    obtain ⟨ht,hv'⟩ := hgeom _ hv
    let g (z : ι → ℝ) := f z * (closedProductBlockMatrix rank
      (fun t x y => actualLifetimeRegularDensity X R hNull hc hk t.toNNReal x y)
      (absorbingLeftBlockCDF (wall := wall) X)
      (absorbingLeftBlockC Y G R R' D' hNull hc hk L hbd hρ hNoise u v)
      (fun t x y => Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc
        (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) t.toNNReal u v x y)
      (scalarScaleDensity a b c k) (θ-r) v' z).det
    change (∫ z : H, f z.val * _ ∂ν) = ∫ z, g z ∂μ
    trans (∫ z : H, g z.val ∂ν)
    · apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        change f z.val * rowKernelDet (row z) (θ-r) v' = g z.val
        unfold g
        apply congrArg (f z.val * ·)
        unfold rowKernelDet
        apply congrArg Matrix.det
        funext i j
        exact hK (zI z) i j _ _ ht (hv' i)
    · rw [integral_subtype_comap hH.measurableSet,hμH]
  let ρ (r : ℝ≥0) (ω : Ω) := min r (boundedClosedExitTime q T ω)
  have heq : (fun ω => Qe (ρ t ω) (w (ρ t ω) ω)-Qe (ρ s ω) (w (ρ s ω) ω)) =ᵐ[P]
      (fun ω => Q (ρ t ω) (w (ρ t ω) ω)-Q (ρ s ω) (w (ρ s ω) ω)) := by
    filter_upwards [htrace,hcut] with ω ht hct
    rw [hTest _ _ (ht (ρ t ω) hct),hTest _ _ (ht (ρ s ω) ((min_le_min hst le_rfl).trans hct))]
  exact ⟨hmean.1.congr heq,(integral_congr_ae (ae_restrict_of_ae heq)).symm.trans hmean.2⟩

end Entries
end InterlacingDiffusions.Stochastic.ScalarStartLaw
