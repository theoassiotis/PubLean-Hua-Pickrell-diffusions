module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedBlockBoundary
public import InterlacingDiffusions.Kernel.DensityComposition
public import InterlacingDiffusions.Kernel.PhysicalKilledKarlinMcGregorLaw

/-! The actual finite mixed interior Karlin–McGregor kernel, for either scalar orientation. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 2100000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory Interval
open InterlacingDiffusions.Analysis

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
local notation "p" => F.actualFiniteMixedDensity G hWall hlu hNull R D L hb hρ hNoise

local notation "I" => Ioo l u

variable {m : ℕ}
local notation "V" => Fin m → ℝ
local notation "D₀" => (univ.pi (fun _ : Fin m => I))
local notation "S" => interiorStrictChamber I m
local notation "ν" => interiorChamberReferenceMeasure (n := m) volume I

theorem finiteMixedInteriorChamberReference_isFinite : IsFiniteMeasure ν := by
  let _ : IsFiniteMeasure ((volume : Measure ℝ).restrict I) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Ioo_subset_Icc_self).trans_lt
      (isCompact_Icc.measure_lt_top (μ := (volume : Measure ℝ)))⟩
  unfold interiorChamberReferenceMeasure
  infer_instance

include G hWall hlu in
theorem finiteMixedKMDensity_continuousOn {t : ℝ≥0} (ht : 0 < t) :
    ContinuousOn (fun w : V × V => determinantKernel (p t) w.1 w.2) (D₀ ×ˢ D₀) := by
  let U := D₀ ×ˢ D₀
  let M (w : V × V) := Matrix.of fun i j => p t (w.1 i) (w.2 j)
  have hX := F.actualFiniteMixedDensity_continuousOn_time_start_terminal G hWall hlu hNull R D L hb hρ hNoise
  have hM : ContinuousOn M U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply continuous_matrix
    intro i j
    let e (w : U) : ℝ × ℝ × ℝ := (t,w.val.1 i,w.val.2 j)
    have he : Continuous e := continuous_const.prodMk
      (((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)).prodMk
        ((continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)))
    have heM : MapsTo e univ (Ioi (0:ℝ) ×ˢ (J ×ˢ J)) := fun w _ =>
      ⟨NNReal.coe_pos.mpr ht,Ioo_subset_Icc_self ((mem_univ_pi.mp w.property.1) i),
        Ioo_subset_Icc_self ((mem_univ_pi.mp w.property.2) j)⟩
    apply continuousOn_univ.mp
    refine (hX.comp he.continuousOn heM).congr ?_
    intro w _
    change p t (w.val.1 i) (w.val.2 j) = p (t:ℝ).toNNReal (w.val.1 i) (w.val.2 j)
    rw [Real.toNNReal_coe]
  exact continuous_id.matrix_det.comp_continuousOn hM

/-- The zero extension of the actual Karlin–McGregor determinant on interior terminal points. -/
def finiteMixedUpperDensity (t : ℝ≥0) (x y : V) : ℝ :=
  (univ.pi (fun _ : Fin m => I)).indicator (determinantKernel (p t) x) y

/-- The actual finite mixed independent killed determinant kernel. -/
def actualFiniteMixedUpperInteriorKernel (t : ℝ≥0) : Kernel S S :=
  let _ : IsFiniteMeasure ν := finiteMixedInteriorChamberReference_isFinite
  if 0 < t then densityKernel ν (fun x y => ENNReal.ofReal (determinantKernel (p t) x.val y.val))
  else Kernel.id

local notation "K" => actualFiniteMixedUpperInteriorKernel (m := m) F G hWall hlu hNull R D L hb hρ hNoise

@[simp] theorem actualFiniteMixedUpperInteriorKernel_zero : K 0 = Kernel.id := by
  simp only [actualFiniteMixedUpperInteriorKernel,lt_irrefl,ite_false]

theorem actualFiniteMixedUpperInteriorKernel_isSFinite (t : ℝ≥0) :
    IsSFiniteKernel (K t) := by
  let _ : IsFiniteMeasure ν := finiteMixedInteriorChamberReference_isFinite
  by_cases ht : 0 < t
  · rw [actualFiniteMixedUpperInteriorKernel,ite_eq_left ht]
    apply densityKernel_isSFinite
    exact fun _ _ => ENNReal.ofReal_ne_top
  · rw [actualFiniteMixedUpperInteriorKernel,ite_eq_right ht]
    infer_instance

include G hWall hlu in
theorem map_actualFiniteMixedUpperInteriorKernel_pos {t : ℝ≥0} (ht : 0 < t) (x : S) :
    let d := fun y => ENNReal.ofReal (finiteMixedUpperDensity F G hWall hlu hNull R D L hb hρ hNoise t x.val y)
    Measurable d ∧ Measure.map Subtype.val (K t x) = (volume.restrict S).withDensity d := by
  intro d
  classical
  let _ : IsFiniteMeasure ν := finiteMixedInteriorChamberReference_isFinite
  have h0 := finiteMixedKMDensity_continuousOn (m := m) F G hWall hlu hNull R D L hb hρ hNoise ht
  have hD : ContinuousOn (determinantKernel (p t) x.val) D₀ := by
    exact (h0.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => ⟨mem_univ_pi.mpr x.property.2,hy⟩)).congr (fun _ _ => rfl)
  have hd : Measurable d := by
    apply ENNReal.measurable_ofReal.comp
    unfold finiteMixedUpperDensity
    rw [← Set.piecewise_eq_indicator]
    exact hD.measurable_piecewise continuousOn_const (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo))
  refine ⟨hd,?_⟩
  have hM : Measurable (Function.uncurry
      (fun x y : S => ENNReal.ofReal (determinantKernel (p t) x.val y.val))) := by
    apply ENNReal.measurable_ofReal.comp
    apply Continuous.measurable
    apply continuousOn_univ.mp
    exact (h0.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).continuousOn (fun xy _ =>
        ⟨mem_univ_pi.mpr xy.1.property.2, mem_univ_pi.mpr xy.2.property.2⟩)).congr (fun _ _ => rfl)
  rw [actualFiniteMixedUpperInteriorKernel,ite_eq_left ht,densityKernel_apply _ hM,
    map_interiorChamberReference_withDensity volume I isOpen_Ioo]
  have hVol : (Measure.pi (fun _ : Fin m => volume.restrict I)).restrict S =
      (volume : Measure V).restrict S := by
    rw [← Measure.restrict_pi_pi,← volume_pi,Measure.restrict_restrict
      (isOpen_interiorStrictChamber isOpen_Ioo m).measurableSet]
    exact congrArg (volume.restrict)
      (inter_eq_left.mpr (fun y hy => mem_univ_pi.mpr hy.2))
  rw [hVol]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (isOpen_interiorStrictChamber isOpen_Ioo m).measurableSet] with y hy
  simp only [d,finiteMixedUpperDensity,indicator_of_mem (mem_univ_pi.mpr hy.2)]

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
