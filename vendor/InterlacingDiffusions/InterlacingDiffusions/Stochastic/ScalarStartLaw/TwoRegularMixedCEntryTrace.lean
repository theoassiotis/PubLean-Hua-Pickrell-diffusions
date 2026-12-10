module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedLebesgueDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedKernelClosedJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedKernelJointTime
public import InterlacingDiffusions.Analysis.ScalarScaleDerivativePDE

/-! The actual mixed C entry at both physical walls. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology Interval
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

local notation "mid" => (l+u)/2



local notation "d" => F.actualFiniteMixedRelativeDensity G hWall hlu hNull R D L hb hρ hNoise
local notation "hc" => (show mid ∈ Ioo l u from ⟨by linarith,by linarith⟩)

local notation "J" => Icc l u
local notation "s'" => scalarScaleDensity a b mid 1
local notation "m" => scalarSpeedDensity a b mid 1
local notation "p" => F.actualFiniteMixedDensity G hWall hlu hNull R D L hb hρ hNoise
local notation "pt" => fun (t x y : ℝ) => deriv (fun s => d s.toNNReal x y) t

include G hWall hlu in
/-- The mixed C entry extends its divided start derivative using the
physical flux anchored at the primal reflecting wall. -/
def actualFiniteMixedCEntry (t x y : ℝ) : ℝ :=
  -m y * ∫ z in wall..x, m z * pt t z y

local notation "C" => F.actualFiniteMixedCEntry G hWall hlu hNull R D L hb hρ hNoise

include G hWall hlu in
/-- On the open physical interval the continuation is the source C entry. -/
theorem actualFiniteMixedCEntry_eq_scalarBlockCEntry {t x : ℝ} (ht : 0 < t)
    (hx : x ∈ Ioo l u) (y : ℝ) :
    C t x y = scalarBlockCEntry a b mid 1 (fun s z => p s.toNNReal z y) t x := by
  have hxJ := Ioo_subset_Icc_self hx
  let u₀ (z : ℝ) := d t.toNNReal z y
  have hDiff := (F.actualFiniteMixedRelativeDensity_contDiffOn_closed G hWall hlu hNull R D L hb hρ hNoise
    ht y).differentiableOn (by norm_num) x hxJ
  have hAt := hDiff.differentiableAt (mem_of_superset (isOpen_Ioo.mem_nhds hx) Ioo_subset_Icc_self)
  have hDer : deriv (fun z => p t.toNNReal z y) x = m y * deriv u₀ x :=
    (hAt.hasDerivAt.const_mul (m y)).deriv
  have hWithin : derivWithin u₀ J x = deriv u₀ x :=
    hAt.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlu x hxJ)
  have hFlux := (F.actualFiniteMixedRelativeDensity_closed_flux G hWall hlu hNull R D L hb hρ hNoise
    ht y).1 hxJ
  change derivWithin u₀ J x = s' x * ∫ z in wall..x, m z * pt t z y at hFlux
  rw [scalarBlockCEntry, hDer, ← hWithin, hFlux, actualFiniteMixedCEntry]
  field_simp [(scalarScaleDensity_pos a b mid one_pos x).ne']

include G hWall hlu in
/-- At the primal reflecting wall, which absorbs the dual, the C entry is zero. -/
theorem actualFiniteMixedCEntry_eq_zero_at_primal_reflecting (t y : ℝ) : C t wall y = 0 := by
  simp [actualFiniteMixedCEntry]

include G hWall hlu in
/-- The first physical start derivative of C follows from the time jet
of the actual killed primal density. -/
theorem actualFiniteMixedCEntry_hasDerivWithinAt {t x y : ℝ}
    (ht : 0 < t) (hx : x ∈ J) :
    HasDerivWithinAt (fun z => C t z y) (-m y * (m x * pt t x y)) J x := by
  let u₀ (z : ℝ) := d t.toNNReal z y
  obtain ⟨v,hv,hV,_,_,hBack⟩ := F.actualFiniteMixedRelativeDensity_exists_neumann
    G hWall hlu hNull R D L hb hρ hNoise ht y
  let O := Ioo (l-1) (u+1)
  have hJO : J ⊆ O := fun _ hz => ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hcJ : mid ∈ J := Ioo_subset_Icc_self (hc : mid ∈ Ioo l u)
  let S : ScalarDiffusionRegularOn A.diffusion A.drift O :=
    ⟨isOpen_Ioo,ordConnected_Ioo,A.regular.diffusion.mono (subset_univ _),
      fun z _ => A.regular.positive z (mem_univ _), A.regular.drift.mono (subset_univ _)⟩
  have hScale (z : ℝ) (hz : z ∈ J) :
      scalarScaleDensity A.diffusion A.drift mid 1 z = s' z := A.scaleDensity_eq hcJ hz 1
  have hSpeed : scalarSpeedDensity A.diffusion A.drift mid 1 x = m x := by
    simp only [scalarSpeedDensity,A.diffusion_eq hx,hScale x hx]
  have hGen : scalarDiffusionGenerator A.diffusion A.drift v x = pt t x y :=
    (A.source_generator_eq hx v).trans (hBack x hx).deriv.symm
  have hFlux := S.hasDerivAt_scaleFlux hv (hJO hcJ) one_pos (hJO hx)
  rw [hSpeed,hGen] at hFlux
  refine (hFlux.const_mul (-m y)).hasDerivWithinAt.congr_of_mem ?_ hx
  intro z hz
  have hAt := (hv.contDiffAt (isOpen_Ioo.mem_nhds (hJO hz))).differentiableAt (by norm_num)
  have hWithin : derivWithin u₀ J z = deriv v z :=
    (hAt.hasDerivAt.hasDerivWithinAt.congr_of_mem hV hz).derivWithin (uniqueDiffOn_Icc hlu z hz)
  have hID := (F.actualFiniteMixedRelativeDensity_closed_flux G hWall hlu hNull R D L hb hρ hNoise
    ht y).1 hz
  change derivWithin u₀ J z = s' z * ∫ q in wall..z, m q * pt t q y at hID
  rw [hWithin] at hID
  change C t z y = -m y * scalarScaleFlux A.diffusion A.drift mid 1 v z
  rw [actualFiniteMixedCEntry,scalarScaleFlux,hScale z hz,hID]
  field_simp [(scalarScaleDensity_pos a b mid one_pos z).ne']

include G hWall hlu in
/-- At the primal absorbing wall, where the dual reflects, the actual
continued C entry has zero inward derivative. -/
theorem actualFiniteMixedCEntry_hasDerivWithinAt_primal_absorbing {t y : ℝ}
    (ht : 0 < t) :
    HasDerivWithinAt (fun z => C t z y) 0 J (if isLower then u else l) := by
  let e := if isLower then u else l
  have he : e ∈ J := by cases isLower <;> simp [e,hlu.le]
  have hZero (s : ℝ) (hs : 0 < s) : d s.toNNReal e y = 0 := by
    obtain ⟨v,_,hEq,_,hAbs,_⟩ := F.actualFiniteMixedRelativeDensity_exists_neumann
      G hWall hlu hNull R D L hb hρ hNoise hs y
    exact (hEq he).trans hAbs
  have hZero' : (fun s : ℝ => d s.toNNReal e y) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using hZero s hs
  have hTime : pt t e y = 0 := hZero'.deriv_eq.trans (deriv_const t 0)
  simpa only [hTime,mul_zero,e] using
    F.actualFiniteMixedCEntry_hasDerivWithinAt G hWall hlu hNull R D L hb hρ hNoise (y := y) ht he

include G hWall hlu in
/-- The physical mixed C entry and its first start derivative are jointly
continuous at positive time through both physical endpoints. -/
theorem actualFiniteMixedCEntry_value_space_continuousOn :
    let Dom := Ioi (0 : ℝ) ×ˢ (J ×ˢ J)
    ContinuousOn (fun z : ℝ × ℝ × ℝ => C z.1 z.2.1 z.2.2) Dom ∧
      ContinuousOn (fun z : ℝ × ℝ × ℝ => derivWithin (fun x => C z.1 x z.2.2) J z.2.1) Dom := by
  let Dom := Ioi (0 : ℝ) ×ˢ (J ×ˢ J)
  have hcJ : mid ∈ J := Ioo_subset_Icc_self (hc : mid ∈ Ioo l u)
  have hm : ContinuousOn m J :=
    ((A.regular.speedDensity_continuousOn (mem_univ mid) one_pos).mono (subset_univ J)).congr
      (fun z hz => by simp only [scalarSpeedDensity,A.diffusion_eq hz,A.scaleDensity_eq hcJ hz])
  have hs : ContinuousOn s' J :=
    ((A.regular.scaleDensity_continuousOn (mem_univ mid) 1).mono (subset_univ J)).congr
      (fun z hz => (A.scaleDensity_eq hcJ hz 1).symm)
  have hY : ContinuousOn (fun z : ℝ × ℝ × ℝ => m z.2.2) Dom :=
    hm.comp continuous_snd.snd.continuousOn (fun _ hz => hz.2.2)
  have hX : ContinuousOn (fun z : ℝ × ℝ × ℝ => m z.2.1) Dom :=
    hm.comp continuous_snd.fst.continuousOn (fun _ hz => hz.2.1)
  have hS : ContinuousOn (fun z : ℝ × ℝ × ℝ => s' z.2.1) Dom :=
    hs.comp continuous_snd.fst.continuousOn (fun _ hz => hz.2.1)
  have hTime : ContinuousOn (fun z : ℝ × ℝ × ℝ => pt z.1 z.2.1 z.2.2) Dom :=
    (F.actualFiniteMixedRelativeDensity_value_timeJets_continuousOn
      G hWall hlu hNull R D L hb hρ hNoise).2.1
  let px (z : ℝ × ℝ × ℝ) := derivWithin (fun x => d z.1.toNNReal x z.2.2) J z.2.1
  have hPx : ContinuousOn px Dom :=
    (F.actualFiniteMixedRelativeDensity_closedSpatialJets_continuousOn G hWall hlu hNull R D L hb hρ hNoise
      Subset.rfl hTime).1
  have hDen (z : ℝ × ℝ × ℝ) (_ : z ∈ Dom) : s' z.2.1 ≠ 0 :=
    (scalarScaleDensity_pos a b mid one_pos z.2.1).ne'
  refine ⟨(hY.neg.mul (hPx.div hS hDen)).congr ?_,(hY.neg.mul (hX.mul hTime)).congr ?_⟩
  · intro z hz
    have hFlux := (F.actualFiniteMixedRelativeDensity_closed_flux G hWall hlu hNull R D L hb hρ hNoise
      hz.1 z.2.2).1 hz.2.1
    change px z = s' z.2.1 * ∫ q in wall..z.2.1, m q * pt z.1 q z.2.2 at hFlux
    change C z.1 z.2.1 z.2.2 = -m z.2.2 * (px z / s' z.2.1)
    rw [actualFiniteMixedCEntry,hFlux]
    field_simp [hDen z hz]
  · intro z hz
    exact (F.actualFiniteMixedCEntry_hasDerivWithinAt G hWall hlu hNull R D L hb hρ hNoise
      (y := z.2.2) hz.1 hz.2.1).derivWithin (uniqueDiffOn_Icc hlu z.2.1 hz.2.1)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
