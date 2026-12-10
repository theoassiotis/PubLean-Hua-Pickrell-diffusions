module

public import InterlacingDiffusions.Stochastic.C12IntegratedReflectedRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedBlockRows

/-! The signed compact stopped determinant for the actual finite mixed
block, with a moving upper contact or a physical reflecting right
contact, and a reflecting left contact for the lower coordinates. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis
open LaguerreGeneral.Internal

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
local notation "M₀" => finiteMixedBlockMatrix X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀

include F in
/-- The actual signed mixed block has zero stopped increment on every
past event on a compact prefix. The upper contact is moving or at the
reflecting right wall; a lower contact is at its reflecting left wall. -/
theorem finiteMixed_reflectedPrefix_product_block_closed_exit_setIntegral_increment_zero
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
      (fun x => Real.sqrt (2*a x)) (Sum.elim (fun _ : Fin nx => b) (fun _ : Fin ny => A.dualDrift) i)
      (lower i) (upper i) κ)
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I)
    (μ : Measure ((Fin nx ⊕ Fin ny) → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox nx ny KX KY))
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (f : ((Fin nx ⊕ Fin ny) → ℝ) → ℝ) (hf : Continuous f)
    (θ : ℝ) (C : Set (ℝ × ((Fin nx ⊕ Fin ny) → ℝ))) (hC : IsCompact C)
    (hgeom : ∀ z ∈ C, 0 < θ-z.1 ∧
      ∀ i, z.2 i ∈ Sum.elim (fun _ : Fin nx => J) (fun _ : Fin ny => Ico l u) i)
    (htrace : ∀ᵐ ω ∂P, ∀ r ≤ κ ω, ((r : ℝ),fun i => (S i).path r ω) ∈ C)
    (hX : ∀ᵐ ω ∂P, ∀ r ≤ κ ω, ∀ i : Fin nx,
      (S (.inl i)).path r ω = lower (.inl i) ω r ∨ (S (.inl i)).path r ω = upper (.inl i) ω r →
      (S (.inl i)).path r ω = u ∨
        ∃ j : Fin ny, (S (.inl i)).path r ω = (S (.inr j)).path r ω)
    (hY : ∀ᵐ ω ∂P, ∀ r ≤ κ ω, ∀ j : Fin ny,
      (S (.inr j)).path r ω = lower (.inr j) ω r ∨ (S (.inr j)).path r ω = upper (.inr j) ω r →
      (S (.inr j)).path r ω = l)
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
  obtain ⟨O,hO,hchart,K,hK,Jets,hPDE,hmove,hRight,hLeft⟩ :=
    F.exists_finiteMixedBlock_joint_row_jets X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ rank
  let Dom (i : ι) := Ioi (0 : ℝ) ×ˢ O i
  have hDom (i : ι) : IsOpen (Dom i) := isOpen_Ioi.prod (hO i)
  let row (z : H) := K (zI z)
  let jets (i j : ι) := (Jets i j).comp_terminal zI hzI
  let w (r : ℝ≥0) (ω : Ω) (i : ι) := (S i).path r ω
  have hCU : C ⊆ C12IntegratedRows.domain Dom θ := fun q hq i =>
    ⟨(hgeom q hq).1,hchart i ((hgeom q hq).2 i)⟩
  have hP : ∀ᵐ ω ∂P, ∀ r ≤ κ ω, ∀ (z : H) i j,
      ((jets i j).jets z).time (θ-r) (w r ω i) =
        a (w r ω i) * ((jets i j).jets z).hessian (θ-r) (w r ω i) 1 1 +
        (Sum.elim (fun _ : Fin nx => b) (fun _ : Fin ny => A.dualDrift) i) (w r ω i) *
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
      rcases hx r hr i hi with he | ⟨j,hj⟩
      · left
        intro k
        change ((Jets (.inl i) k).jets (zI z)).space (θ-r) (w r ω (.inl i)) 1 = 0
        rw [show w r ω (.inl i) = u from he]
        exact hRight (zI z) i k _ hθ
      · refine Or.inr ⟨.inr j,Sum.inr_ne_inl,-mhat (w r ω (.inl i)),?_⟩
        intro k
        change ((Jets (.inl i) k).jets (zI z)).space (θ-r) (w r ω (.inl i)) 1 =
          -mhat (w r ω (.inl i)) * K (zI z) (.inr j) (θ-r) (w r ω (.inr j)) k
        have hj' : w r ω (.inr j) = w r ω (.inl i) := hj.symm
        have hJ : w r ω (.inl i) ∈ Ico l u := hj' ▸ hw (.inr j)
        rw [hj']
        exact hmove (zI z) i j k _ _ hθ hJ
    | inr j =>
      left
      intro k
      change ((Jets (.inr j) k).jets (zI z)).space (θ-r) (w r ω (.inr j)) 1 = 0
      rw [show w r ω (.inr j) = l from hy r hr j hi]
      exact hLeft (zI z) j k _ hθ
  have hAll (v : ι → ℝ)
      (hv : ∀ i, v i ∈ Sum.elim (fun _ : Fin nx => J) (fun _ : Fin ny => Ico l u) i) :
      ∀ i, v i ∈ J := by
    intro i
    cases i with
    | inl i => exact hv (.inl i)
    | inr i =>
      have hi : v (.inr i) ∈ Ico l u := hv (.inr i)
      exact ⟨hi.1,hi.2.le⟩
  have ha : ∀ᵐ ω ∂P, ∀ r ≤ κ ω, ∀ i, 0 ≤ a (w r ω i) := by
    filter_upwards [htrace] with ω ht r hr i
    have hi := hAll _ ((hgeom _ (ht r hr)).2) i
    rw [← A.diffusion_eq hi]
    exact (A.regular.positive _ (mem_univ _)).le
  have hσ : ContinuousOn (fun x : ℝ => Real.sqrt (2*a x)) J := by
    have hc : ContinuousOn a J :=
      (A.regular.diffusion.continuousOn.mono (subset_univ J)).congr (fun _ hx => (A.diffusion_eq hx).symm)
    exact (continuousOn_const.mul hc).sqrt
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ
  have hnoise (i : ι) : ∀ᵐ ω ∂P, ∀ r ≤ κ ω,
      ‖Real.sqrt (2*a (w r ω i))‖ ≤ (N.toNNReal : ℝ) := by
    filter_upwards [htrace] with ω ht r hr
    exact (hN _ (hAll _ ((hgeom _ (ht r hr)).2) i)).trans (Real.le_coe_toNNReal N)
  have hmean := reflectedPrefix_integrated_rows_closed_exit_setIntegral_increment_zero
    brownian hB' ℱ' hBa' hind' hcross hjoint (fun _ => a)
    (Sum.elim (fun _ : Fin nx => b) (fun _ : Fin ny => A.dualDrift)) S
    ν (fun z : H => f z.val) (hf.comp continuous_subtype_val) row Dom hDom jets θ C hC hCU
    htrace ha hP hcontact q hqa hqc T s t hst hcut (fun _ => N.toNNReal) hnoise A₀ hA₀
  let Q (r : ℝ) := Q₀ μ rank f (θ-r)
  let Qe (r : ℝ) (v : ι → ℝ) := ∫ z : H, f z.val * rowKernelDet (row z) (θ-r) v ∂ν
  have hTest (r : ℝ) (v' : ι → ℝ) (hv : (r,v') ∈ C) : Qe r v' = Q r v' := by
    obtain ⟨ht,hv'⟩ := hgeom _ hv
    let g (z : ι → ℝ) := f z * (M₀ rank (θ-r) v' z).det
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

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
