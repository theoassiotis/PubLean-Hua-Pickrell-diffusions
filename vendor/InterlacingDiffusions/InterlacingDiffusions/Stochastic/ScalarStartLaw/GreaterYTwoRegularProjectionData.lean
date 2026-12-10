module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularCDRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointClosedCD
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYWeightedProjection

/-! Actual finite-interval primitive data for the greater-Y block with
an absorbed primal and two reflecting physical lower endpoints. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1600000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u) {k : ℝ} (hk : 0 < k)

local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "mid" => ((l+u)/2)
local notation "m" => scalarSpeedDensity E.diffusion E.drift mid 1
local notation "mr" => scalarSpeedDensity a b mid 1
local notation "p" => closedActualDualDensity G hNull hc hk
local notation "phat" => F.reflectedLebesgueDensity hlu hNull Lb hb R
local notation "C" => F.reverseAbsorbedCEntry hlu hNull Lb hb R

/-- The full absorbed cumulative, with the actual physical start and
interior threshold, viewed as a scalar block entry. -/
def reverseAbsorbedProjectionCDF (t x z : ℝ) : ℝ :=
  if hz : z ∈ I then F.reverseAbsorbedRealCDF t.toNNReal (projIcc l u hlu.le x) ⟨z,hz⟩ else 0

theorem reverseAbsorbedProjectionCDF_eq {z : ℝ} (hz : z ∈ I) (t x : ℝ) :
    F.reverseAbsorbedProjectionCDF hlu t x z =
      F.reverseAbsorbedRealCDF t.toNNReal (projIcc l u hlu.le x) ⟨z,hz⟩ := dite_eq_left hz

include hlu in
/-- The global chart's speed equals the original reflected scalar speed
at every physical point, including both endpoints. -/
theorem reverseAbsorbedProjection_speed_eq {x : ℝ} (hx : x ∈ J) : m x = mr x := by
  have hm : mid ∈ J := ⟨by linarith,by linarith⟩
  simp only [scalarSpeedDensity,E.diffusion_eq hx,E.scaleDensity_eq hm hx]

/-- Genuine derivative of the closed absorbing density at an interior
start, with the actual physical C row and dual-speed weight. -/
theorem reverseAbsorbedProjection_density_hasDerivAt
    {t : ℝ} (ht : 0 < t) (x z : I) :
    HasDerivAt (fun r => p t r z.val) (-(m x.val * C t x.val z.val)) x.val := by
  have hd := (actualLifetimeRegularDensity_differentiableAt_start G
    (dualInteriorRegular (E := E)) hNull hc hk (Real.toNNReal_pos.mpr ht) x.property z).hasDerivAt
  have he : HasDerivAt (fun r => p t r z.val)
      (deriv (fun r => actualLifetimeRegularDensity G (dualInteriorRegular (E := E))
        hNull hc hk t.toNNReal r z.val) x.val) x.val := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds x.property] with r hr
    exact closedActualDualDensity_eq_of_start_mem G hNull hc hk hr t z.val
  apply he.congr_deriv
  have hC := F.reverseAbsorbedCEntry_eq_diffusionTerminalC hlu hNull Lb hb R G hc hk ht x z
  rw [diffusionTerminalC,← reverseAbsorbedProjection_speed_eq (E := E) hlu (Ioo_subset_Icc_self x.property)] at hC
  rw [hC]
  have hm : m x.val ≠ 0 := (E.regular.speedDensity_pos (c := mid) one_pos (mem_univ _)).ne'
  field_simp [hm]

include F hlu Lb hb R in
/-- The derivative entering the literal determinant is integrable on
every closed source interval, even one ending at either physical wall. -/
theorem reverseAbsorbedProjection_density_deriv_integrable
    {t : ℝ} (ht : 0 < t) (z : I) {v w : ℝ}
    (hClosed : Icc v w ⊆ J) (hOpen : Ioo v w ⊆ I) :
    IntegrableOn (deriv (fun r => p t r z.val)) (Icc v w) := by
  have hm0 : ContinuousOn m univ := E.regular.speedDensity_continuousOn (mem_univ mid) one_pos
  have hm : ContinuousOn m (Icc v w) := hm0.mono (subset_univ _)
  have hC : ContinuousOn (fun r => C t r z.val) (Icc v w) :=
    (F.reverseAbsorbedCEntry_continuousOn hlu hNull Lb hb R).comp
      (f := fun r : ℝ => (t,r,z.val)) (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
      (fun r hr => ⟨ht,hClosed hr,z.property⟩)
  have hae : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Icc v w), r ∈ Ioo v w := by
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := v) (b := w))]
    exact ae_restrict_mem measurableSet_Ioo
  have hInt : Integrable (fun r => -(m r*C t r z.val)) (volume.restrict (Icc v w)) :=
    (hm.mul hC).neg.integrableOn_compact isCompact_Icc
  have heq : (fun r => -(m r*C t r z.val)) =ᵐ[volume.restrict (Icc v w)]
      deriv (fun r => p t r z.val) := by
    filter_upwards [hae] with r hr
    exact (F.reverseAbsorbedProjection_density_hasDerivAt hlu hNull Lb hb R G hc hk ht ⟨r,hOpen hr⟩ z).deriv.symm
  exact hInt.congr heq

/-- The actual reflected row is continuous also in its closed terminal
coordinate; its speed is the literal physical dual speed. -/
theorem reverseAbsorbedProjection_reflected_continuousOn_closed
    {t : ℝ} (ht : 0 < t) (x : ℝ) : ContinuousOn (phat t.toNNReal x) J := by
  have hm0 : ContinuousOn m univ := E.regular.speedDensity_continuousOn (mem_univ mid) one_pos
  have hmE : ContinuousOn m J := hm0.mono (subset_univ _)
  have hm : ContinuousOn mr J := hmE.congr (fun y hy =>
    (reverseAbsorbedProjection_speed_eq (E := E) hlu hy).symm)
  have hd : ContinuousOn (fun y => F.reflectedRelativeDensity hlu hNull Lb hb R t.toNNReal x y) J :=
    (F.reflectedRelativeDensity_continuousOn_positive hlu hNull Lb hb R).comp
    (f := fun y : ℝ => (t,x,y)) (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
    (s := J) (fun _ _ => ⟨ht,mem_univ _⟩)
  change ContinuousOn (fun y => mr y * F.reflectedRelativeDensity hlu hNull Lb hb R t.toNNReal x y) J
  exact hm.mul hd

/-- Source speed symmetry holds at both physical reflecting endpoints. -/
theorem reverseAbsorbedProjection_speed_symm (t : ℝ≥0)
    {x z : ℝ} (hx : x ∈ J) (hz : z ∈ J) :
    m x * phat t x z = m z * phat t z x := by
  rw [reverseAbsorbedProjection_speed_eq (E := E) hlu hx,reverseAbsorbedProjection_speed_eq (E := E) hlu hz]
  unfold reflectedLebesgueDensity
  rw [F.reflectedRelativeDensity_symm hlu hNull Lb hb R t x z]
  ring

/-- All finite-interval FTC data for the actual reverse absorbing block.
The intervals may include both physical lower reflecting endpoints. -/
theorem reverseAbsorbedProjectionLocalData {nx ny : ℕ}
    {t : ℝ} (ht : 0 < t) (xp : Fin nx → ℝ) (yp L U : Fin ny → ℝ)
    (hxp : ∀ j, xp j ∈ I) (hyp : ∀ j, yp j ∈ I)
    (horder : ∀ i, L i ≤ U i)
    (hClosed : ∀ i, Icc (L i) (U i) ⊆ J) (hOpen : ∀ i, Ioo (L i) (U i) ⊆ I) :
    DiffusionProjectionLocalData (p t) (F.reverseAbsorbedProjectionCDF hlu t)
      (phat t.toNNReal) m xp yp L U where
  ordered := horder
  speed_ne_zero _ x _ := (E.regular.speedDensity_pos (c := mid) one_pos (mem_univ x)).ne'
  p_cont i j := (closedActualDualDensity_continuousOn G hNull hc hk hlu).comp
    (f := fun x : ℝ => (t,x,xp j)) (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
    (fun x hx => ⟨ht,hClosed i hx,hxp j⟩)
  p_diff i j x hx := (F.reverseAbsorbedProjection_density_hasDerivAt hlu hNull Lb hb R G hc hk
    ht ⟨x,hOpen i hx⟩ ⟨xp j,hxp j⟩).differentiableAt
  p_deriv_integrable i j := F.reverseAbsorbedProjection_density_deriv_integrable hlu hNull Lb hb R G hc hk
    ht ⟨xp j,hxp j⟩ (hClosed i) (hOpen i)
  F_cont i j := by
    have hh := (F.continuous_reverseAbsorbedRealCDF_joint hlu hNull Lb hb).comp
      (continuous_const.prodMk (continuous_projIcc.prodMk continuous_const) :
        Continuous (fun x : ℝ => ((⟨t.toNNReal,Real.toNNReal_pos.mpr ht⟩ : Ioi (0 : ℝ≥0)),
          projIcc l u hlu.le x,(⟨yp j,hyp j⟩ : I))))
    exact hh.continuousOn.congr (fun x _ => F.reverseAbsorbedProjectionCDF_eq hlu (hyp j) t x)
  F_deriv i j x hx := by
    apply (F.reverseAbsorbedRealCDF_start_hasDerivAt hlu hNull Lb hb R (Real.toNNReal_pos.mpr ht)
      ⟨x,hOpen i hx⟩ ⟨yp j,hyp j⟩).congr_of_eventuallyEq
    exact Eventually.of_forall (fun r => F.reverseAbsorbedProjectionCDF_eq hlu (hyp j) t r)
  reverse_integrable i j :=
    (((F.reverseAbsorbedProjection_reflected_continuousOn_closed hlu hNull Lb hb R ht (yp j)).mono
      (hClosed i)).integrableOn_compact isCompact_Icc)
  speed_symm i j x hx := F.reverseAbsorbedProjection_speed_symm hlu hNull Lb hb R t.toNNReal
    (hClosed i hx) (Ioo_subset_Icc_self (hyp j))

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
