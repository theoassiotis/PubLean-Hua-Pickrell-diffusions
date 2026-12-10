module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedBlockRows
public import Mathlib.Topology.Algebra.Group.Matrix

/-! Positive-time continuity and lower death faces of the actual
finite mixed determinant on its physical closed chart. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion (Ioo l u) isLower wall}
  {A : ScalarTwoRegularExtension a b l u}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  (hWall : wall = if isLower then l else u) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (D : ScalarRegularEndpointLimits a b (Ioo l u) wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u)) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "κ" => F.realTimeKernel hNull R D L hb hρ hNoise
local notation "mid" => (l+u)/2
local notation "J" => Icc l u
local notation "d" => F.actualFiniteMixedRelativeDensity G hWall hlu hNull R D L hb hρ hNoise
local notation "p" => F.actualFiniteMixedDensity G hWall hlu hNull R D L hb hρ hNoise

include G hWall hlu in
/-- The actual Lebesgue density is jointly continuous through the
closed start and terminal coordinates at every positive time. -/
theorem actualFiniteMixedDensity_continuousOn_time_start_terminal :
    ContinuousOn (fun q : ℝ × ℝ × ℝ => p q.1.toNNReal q.2.1 q.2.2)
      (Ioi (0 : ℝ) ×ˢ (J ×ˢ J)) := by
  let S := Ioi (0 : ℝ) ×ˢ (J ×ˢ J)
  have hc : mid ∈ J := ⟨by linarith,by linarith⟩
  have hm : ContinuousOn (scalarSpeedDensity a b mid 1) J :=
    ((A.regular.speedDensity_continuousOn (mem_univ mid) one_pos).mono (subset_univ J)).congr
      (fun z hz => by simp only [scalarSpeedDensity,A.diffusion_eq hz,A.scaleDensity_eq hc hz])
  have hM : ContinuousOn (fun q : ℝ × ℝ × ℝ => scalarSpeedDensity a b mid 1 q.2.2) S :=
    hm.comp continuous_snd.snd.continuousOn (fun _ hq => hq.2.2)
  have hd := (F.actualFiniteMixedRelativeDensity_value_timeJets_continuousOn
    G hWall hlu hNull R D L hb hρ hNoise).1
  exact (hM.mul hd).congr (fun _ _ => rfl)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {A : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P) (hB := hB) (ℱ := ℱ) (hBa := hBa)
    (hind := hind) A)
  {E₁ : ScalarOneWallExhaustion (Ioo l u) false u} {E₂ : ScalarOneWallExhaustion (Ioo l u) true l}
  (X : OneWallLifetimeKernelFamily a b E₁ hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a A.dualDrift E₂ hB ℱ hBa hind)
  (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (Y₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind (A.swap Dₗ Dᵤ hlu))
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (RY : ScalarDiffusionRegularOn a A.dualDrift (Ioo l u))
  (DY : ScalarRegularEndpointLimits a A.dualDrift (Ioo l u) l)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (LY : ℝ≥0) (hbY : LipschitzOnWith LY A.dualDrift (Ioo l u))
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

variable (X₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)

local notation "mid" => (l+u)/2
local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "Pdual" => Ico l u
local notation "Pos" => Ioi (0 : ℝ)
local notation "s'" => scalarScaleDensity a b mid 1
local notation "pX" => X.actualFiniteMixedDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "pY" => Y.actualFiniteMixedDensity Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "dY" => Y.actualFiniteMixedRelativeDensity Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "Q" => X.actualFiniteMixedFullCDF hNull R Dᵤ L hb hρ hNoise
local notation "C" => X.actualFiniteMixedCEntry X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "mY" => scalarSpeedDensity a A.dualDrift mid 1

variable {nx ny : ℕ}
local notation "ι" => Fin nx ⊕ Fin ny
local notation "M₀" => finiteMixedBlockMatrix X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "Q₀" => finiteMixedProductBlockTest X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "B₀" => finiteMixedBlockCDF X Dᵤ hNull R L hb hρ hNoise

/-- On interior lower starts the continued matrix is exactly the
source matrix with its divided primal derivative. -/
theorem finiteMixedBlockMatrix_eq_productBlockMatrix
    (rank : Matrix (Fin nx) (Fin ny) ℝ) {t : ℝ} (ht : 0 < t) (w z : ι → ℝ)
    (hw : ∀ i : Fin ny, w (.inr i) ∈ I) :
    M₀ rank t w z = productBlockMatrix rank
      (fun t x y => pX t.toNNReal x y) B₀ (fun t x y => pY t.toNNReal x y) s' t w z := by
  funext i j
  cases i <;> cases j
  · rfl
  · rfl
  · exact X.actualFiniteMixedCEntry_eq_scalarBlockCEntry X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
      ht (hw _) _
  · rfl

/-- At live starts and interior thresholds the B cumulative is the
actual stopped primal law. -/
theorem finiteMixedBlockCDF_eq_absorbedRealCDF {x y : ℝ}
    (hx : x ∈ insert u I) (hy : y ∈ I) (t : ℝ) :
    B₀ t x y = X.absorbedRealCDF t.toNNReal x y := by
  rw [finiteMixedBlockCDF,dite_eq_left hy]
  exact X.actualFiniteMixedFullCDF_eq_absorbedRealCDF hNull R Dᵤ L hb hρ hNoise hx t.toNNReal ⟨y,hy⟩

/-- When two lower coordinates collide, or one reaches the right
absorbing wall, the actual signed mixed block integral vanishes. -/
theorem finiteMixedProductBlockTest_eq_zero_of_lower_death
    (μ : Measure (ι → ℝ)) (rank : Matrix (Fin nx) (Fin ny) ℝ) (f : (ι → ℝ) → ℝ)
    {t : ℝ} (ht : 0 < t) (w : ι → ℝ)
    (hDead : (¬ Injective (fun k : Fin ny => w (.inr k))) ∨
      ∃ k : Fin ny, w (.inr k) = u) :
    Q₀ μ rank f t w = 0 := by
  have hc (z : ℝ) : C t u z = 0 := X.actualFiniteMixedCEntry_eq_zero_at_primal_reflecting
    X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise t z
  have hd (z : ℝ) : pY t.toNNReal u z = 0 := by
    obtain ⟨v,_,hV,_,hAbs,_⟩ := Y.actualFiniteMixedRelativeDensity_exists_neumann
      Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise ht z
    have h0 := (hV (show u ∈ J from ⟨hlu.le,le_rfl⟩)).trans hAbs
    change dY t.toNNReal u z = 0 at h0
    rw [OneWallLifetimeKernelFamily.actualFiniteMixedDensity,h0,mul_zero]
  exact closedProductBlockTest_eq_zero_of_lower_death μ rank
    (fun t x z => pX t.toNNReal x z) B₀ C (fun t x z => pY t.toNNReal x z) s' f t u u w
    (fun e he z => (he.elim id id) ▸ hc z)
    (fun e he z => (he.elim id id) ▸ hd z)
    (hDead.imp id (fun ⟨k,hk⟩ => ⟨k,Or.inr hk⟩))

/-- The full literal mixed product test is continuous at positive
time, including at the two physical start walls in either level. -/
theorem finiteMixedProductBlockTest_continuousOn
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I)
    (μ : Measure (ι → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox nx ny KX KY))
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (f : (ι → ℝ) → ℝ) (hf : Continuous f) :
    ContinuousOn (fun z : ℝ × (ι → ℝ) => Q₀ μ rank f z.1 z.2)
      (Pos ×ˢ (univ.pi fun _ : ι => J)) := by
  let S := Pos ×ˢ (univ.pi fun _ : ι => J)
  let H := blockTerminalBox nx ny KX KY
  have hH : IsCompact H := isCompact_univ_pi fun i => by cases i <;> assumption
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH
  let _ : IsFiniteMeasure μ := ⟨(hμ univ).trans_lt
    (by simpa only [Measure.restrict_apply_univ] using hH.measure_lt_top (μ := volume))⟩
  let ν : Measure H := μ.comap Subtype.val
  let _ : IsFiniteMeasure ν := isFiniteMeasure_compactSubtype μ hH
  have hμH : μ.restrict H = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_mono hμ (ae_restrict_mem hH.measurableSet))
  let zz (z : H) (i : ι) : I :=
    ⟨z.val i,by
      have hi := mem_univ_pi.mp z.property i
      cases i with
      | inl j => exact hKXI hi
      | inr j => exact hKYI hi⟩
  have hz (j : ι) : Continuous (fun z : H => z.val j) :=
    (continuous_apply j).comp continuous_subtype_val
  have hzI (j : ι) : Continuous (fun z : H => zz z j) := (hz j).subtype_mk _
  let U := Pos ×ˢ (J ×ˢ J)
  have hA := X.actualFiniteMixedDensity_continuousOn_time_start_terminal X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
  have hD := Y.actualFiniteMixedDensity_continuousOn_time_start_terminal Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
  have hC := (X.actualFiniteMixedCEntry_value_space_continuousOn X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise).1
  have hB := (X.actualFiniteMixedFullCDF_value_time_continuousOn X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise).1
  let e (i j : ι) (z : (ℝ × (ι → ℝ)) × H) : ℝ × ℝ × ℝ := (z.1.1,z.1.2 i,z.2.val j)
  have he (i j : ι) : Continuous (e i j) := continuous_fst.fst.prodMk
    (((continuous_apply i).comp continuous_fst.snd).prodMk ((hz j).comp continuous_snd))
  have heM (i j : ι) : MapsTo (e i j) (S ×ˢ univ) U :=
    fun z h => ⟨h.1.1,mem_univ_pi.mp h.1.2 i,Ioo_subset_Icc_self (zz z.2 j).property⟩
  let e' (i j : ι) (z : (ℝ × (ι → ℝ)) × H) : (ℝ × ℝ) × I := ((z.1.1,z.1.2 i),zz z.2 j)
  have he' (i j : ι) : Continuous (e' i j) :=
    (continuous_fst.fst.prodMk ((continuous_apply i).comp continuous_fst.snd)).prodMk
      ((hzI j).comp continuous_snd)
  have heM' (i j : ι) :
    MapsTo (e' i j) (S ×ˢ univ) ((Pos ×ˢ J) ×ˢ (univ : Set I)) :=
    fun z h => ⟨⟨h.1.1,mem_univ_pi.mp h.1.2 i⟩,mem_univ _⟩
  have hcI : mid ∈ I := ⟨by linarith,by linarith⟩
  have hScale (j : ι) : Continuous (fun z : (ℝ × (ι → ℝ)) × H => s' (z.2.val j)) :=
    ((R.scaleDensity_continuousOn hcI 1).comp_continuous (hz j) (fun z => (zz z j).property)).comp continuous_snd
  have hMat : ContinuousOn (fun z : (ℝ × (ι → ℝ)) × H => M₀ rank z.1.1 z.1.2 z.2.val)
      (S ×ˢ univ) := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    cases i with
    | inl i =>
      cases j with
      | inl j => exact (hA.comp (he (.inl i) (.inl j)).continuousOn (heM _ _)).congr (fun _ _ => rfl)
      | inr j =>
        refine ((hScale (.inr j)).continuousOn.mul
          ((hB.comp (he' (.inl i) (.inr j)).continuousOn (heM' _ _)).sub (continuousOn_const (c := rank i j)))).congr ?_
        intro z _
        change s' (z.2.val (.inr j)) * (B₀ z.1.1 (z.1.2 (.inl i)) (z.2.val (.inr j))-rank i j) =
          s' (z.2.val (.inr j)) * (Q z.1.1.toNNReal (z.1.2 (.inl i)) (zz z.2 (.inr j))-rank i j)
        rw [finiteMixedBlockCDF,dite_eq_left (zz z.2 (.inr j)).property]
    | inr i =>
      cases j with
      | inl j => exact (hC.comp (he (.inr i) (.inl j)).continuousOn (heM _ _)).congr (fun _ _ => rfl)
      | inr j => exact (hD.comp (he (.inr i) (.inr j)).continuousOn (heM _ _)).congr (fun _ _ => rfl)
  have hdet : ContinuousOn (fun z : (ℝ × (ι → ℝ)) × H => (M₀ rank z.1.1 z.1.2 z.2.val).det)
      (S ×ˢ univ) := continuous_id.matrix_det.comp_continuousOn hMat
  have hf₀ : Continuous (fun z : (ℝ × (ι → ℝ)) × H => f z.2.val) :=
    hf.comp (continuous_subtype_val.comp continuous_snd)
  have hI : ContinuousOn (fun p : ℝ × (ι → ℝ) => ∫ z : H,
      f z.val * (M₀ rank p.1 p.2 z.val).det ∂ν) S :=
    CompactParametricIntegral.continuousOn_integral ν (hf₀.continuousOn.mul hdet)
  apply hI.congr
  intro z _
  change (∫ y, f y * (M₀ rank z.1 z.2 y).det ∂μ) =
    ∫ y : H, f y.val * (M₀ rank z.1 z.2 y.val).det ∂μ.comap Subtype.val
  have hInt := integral_subtype_comap (μ := μ) hH.measurableSet
    (fun y : ι → ℝ => f y * (M₀ rank z.1 z.2 y).det)
  rw [hμH] at hInt
  exact hInt.symm

/-- A compact positive-time slab gives a uniform bound on the whole
physical closed start carrier, including the lower death faces. -/
theorem finiteMixedProductBlockTest_uniform_bound_on_timeSlab
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I)
    (μ : Measure (ι → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox nx ny KX KY))
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (f : (ι → ℝ) → ℝ) (hf : Continuous f)
    {ε T : ℝ} (hε : 0 < ε) :
    ∃ N ≥ 0, ∀ t ∈ Icc ε T, ∀ w : ι → ℝ, (∀ i, w i ∈ J) → ‖Q₀ μ rank f t w‖ ≤ N := by
  let S := Icc ε T ×ˢ (univ.pi fun _ : ι => J)
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hSub : S ⊆ Pos ×ˢ (univ.pi fun _ : ι => J) :=
    prod_mono (fun _ hx => hε.trans_le hx.1) Subset.rfl
  have h := (finiteMixedProductBlockTest_continuousOn
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
    hKX hKXI hKY hKYI μ hμ rank f hf).mono hSub
  obtain ⟨N,hN⟩ := hS.exists_bound_of_continuousOn h
  refine ⟨max N 0,le_max_right _ _,fun t ht w hw => ?_⟩
  exact (hN (t,w) ⟨ht,mem_univ_pi.mpr hw⟩).trans (le_max_left _ _)

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
