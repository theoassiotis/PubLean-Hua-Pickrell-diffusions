module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedKernelNeumann
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallActualDensityJointContinuity

/-! Spatial jets of the actual mixed scalar density on the compact
physical interval, recovered by integrating the generator from the
reflecting wall. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option quotPrecheck false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology Interval
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u wall : ℝ} {isLower : Bool}
  {E : ScalarOneWallExhaustion (Ioo l u) isLower wall}
  {A : ScalarTwoRegularExtension a b l u}
  (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
  (G : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  (hWall : wall = if isLower then l else u) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (D : ScalarRegularEndpointLimits a b (Ioo l u) wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u)) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hnoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "J" => Icc l u
local notation "anchor" => ((l+u)/2)

include G hWall hlu in
/-- The first two starting derivatives of the actual mixed relative
density on the closed interval are determined by its time derivative
and the zero flux at the reflecting wall. -/
theorem actualFiniteMixedRelativeDensity_closed_flux {t : ℝ} (ht : 0 < t) (y : ℝ) :
    let d := F.actualFiniteMixedRelativeDensity G hWall hlu hNull R D L hb hρ hnoise
    let p := fun x => d t.toNNReal x y
    let pt := fun x => deriv (fun s : ℝ => d s.toNNReal x y) t
    EqOn (derivWithin p J)
      (fun x => scalarScaleDensity a b anchor 1 x *
        ∫ z in wall..x, scalarSpeedDensity a b anchor 1 z * pt z) J ∧
      EqOn (derivWithin (derivWithin p J) J)
        (fun x => (pt x-b x * derivWithin p J x)/a x) J := by
  let d := F.actualFiniteMixedRelativeDensity G hWall hlu hNull R D L hb hρ hnoise
  let p := fun x => d t.toNNReal x y
  let pt := fun x => deriv (fun s : ℝ => d s.toNNReal x y) t
  obtain ⟨v,hv,hV,hVwall,_,hBack⟩ :=
    F.actualFiniteMixedRelativeDensity_exists_neumann G hWall hlu hNull R D L hb hρ hnoise ht y
  let O := Ioo (l-1) (u+1)
  have hJO : J ⊆ O := fun _ hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hc : anchor ∈ J := ⟨by linarith,by linarith⟩
  have hw : wall ∈ J := by
    rw [hWall]
    cases isLower <;> simp [hlu.le]
  let S : ScalarDiffusionRegularOn A.diffusion A.drift O :=
    ⟨isOpen_Ioo,ordConnected_Ioo,A.regular.diffusion.mono (subset_univ _),
      fun x _ => A.regular.positive x (mem_univ _), A.regular.drift.mono (subset_univ _)⟩
  have hv₁ : ContDiffOn ℝ 1 (deriv v) O := hv.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hv₂ : ContDiffOn ℝ 0 (deriv (deriv v)) O := hv₁.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hFirst (x : ℝ) (hx : x ∈ J) : derivWithin p J x = deriv v x := by
    have hDeriv := (hv.contDiffAt (isOpen_Ioo.mem_nhds (hJO hx))).differentiableAt
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
    exact (hDeriv.hasDerivAt.hasDerivWithinAt.congr_of_mem hV hx).derivWithin (uniqueDiffOn_Icc hlu x hx)
  have hSecond (x : ℝ) (hx : x ∈ J) :
      derivWithin (derivWithin p J) J x = deriv (deriv v) x := by
    have hDeriv := (hv₁.contDiffAt (isOpen_Ioo.mem_nhds (hJO hx))).differentiableAt one_ne_zero
    exact (hDeriv.hasDerivAt.hasDerivWithinAt.congr_of_mem hFirst hx).derivWithin (uniqueDiffOn_Icc hlu x hx)
  have hGen (x : ℝ) (hx : x ∈ J) : scalarDiffusionGenerator A.diffusion A.drift v x = pt x :=
    (A.source_generator_eq hx v).trans (hBack x hx).deriv.symm
  have hGen₀ : ContinuousOn (scalarDiffusionGenerator A.diffusion A.drift v) O := by
    unfold scalarDiffusionGenerator
    exact (S.diffusion.continuousOn.mul hv₂.continuousOn).add (S.drift.mul hv₁.continuousOn)
  have hPt : ContinuousOn pt J := (hGen₀.mono hJO).congr (fun x hx => (hGen x hx).symm)
  have hScale (x : ℝ) (hx : x ∈ J) :
      scalarScaleDensity A.diffusion A.drift anchor 1 x = scalarScaleDensity a b anchor 1 x :=
    A.scaleDensity_eq hc hx 1
  have hSpeed (x : ℝ) (hx : x ∈ J) :
      scalarSpeedDensity A.diffusion A.drift anchor 1 x = scalarSpeedDensity a b anchor 1 x := by
    simp only [scalarSpeedDensity,A.diffusion_eq hx,hScale x hx]
  constructor
  · intro x hx
    have hSub : uIcc wall x ⊆ J := uIcc_subset_Icc hw hx
    have hDeriv (z : ℝ) (hz : z ∈ uIcc wall x) :
        HasDerivAt (scalarScaleFlux A.diffusion A.drift anchor 1 v)
          (scalarSpeedDensity A.diffusion A.drift anchor 1 z * pt z) z := by
      rw [← hGen z (hSub hz)]
      exact S.hasDerivAt_scaleFlux hv (hJO hc) one_pos (hJO (hSub hz))
    have hInt : IntervalIntegrable
        (fun z => scalarSpeedDensity A.diffusion A.drift anchor 1 z * pt z) volume wall x :=
      ((((S.speedDensity_continuousOn (hJO hc) one_pos).mono hJO).mul hPt).mono hSub).intervalIntegrable
    have hFlux := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt
    have hw0 : scalarScaleFlux A.diffusion A.drift anchor 1 v wall = 0 := by
      simp only [scalarScaleFlux,hVwall.deriv,zero_div]
    rw [hw0,sub_zero] at hFlux
    change derivWithin p J x = scalarScaleDensity a b anchor 1 x *
      ∫ z in wall..x, scalarSpeedDensity a b anchor 1 z * pt z
    rw [hFirst x hx,← hScale x hx]
    have hIe : (∫ z in wall..x, scalarSpeedDensity a b anchor 1 z * pt z) =
        ∫ z in wall..x, scalarSpeedDensity A.diffusion A.drift anchor 1 z * pt z := by
      apply intervalIntegral.integral_congr
      intro z hz
      change scalarSpeedDensity a b anchor 1 z * pt z =
        scalarSpeedDensity A.diffusion A.drift anchor 1 z * pt z
      rw [hSpeed z (hSub hz)]
    rw [hIe,hFlux,scalarScaleFlux]
    have hne := (scalarScaleDensity_pos A.diffusion A.drift anchor one_pos x).ne'
    field_simp [hne]
  · intro x hx
    have hPos : 0 < a x := by rw [← A.diffusion_eq hx]; exact S.positive x (hJO hx)
    have hpEq := (hBack x hx).deriv
    change pt x = scalarDiffusionGenerator a b v x at hpEq
    change derivWithin (derivWithin p J) J x = (pt x-b x * derivWithin p J x)/a x
    rw [hSecond x hx,hFirst x hx,hpEq,scalarDiffusionGenerator]
    field_simp [hPos.ne']
    ring


include G hWall hlu in
/-- At positive time the actual mixed relative density is spatially
C² within the physical interval, including both endpoints. -/
theorem actualFiniteMixedRelativeDensity_contDiffOn_closed {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ContDiffOn ℝ 2 (fun x => F.actualFiniteMixedRelativeDensity
      G hWall hlu hNull R D L hb hρ hnoise t.toNNReal x y) J := by
  obtain ⟨v,hv,hMatch,_,_,_⟩ :=
    F.actualFiniteMixedRelativeDensity_exists_neumann G hWall hlu hNull R D L hb hρ hnoise ht y
  refine (hv.mono ?_).congr hMatch
  exact fun _ hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩

include G hWall hlu in
/-- Joint continuity of the time derivative on a positive-time physical
rectangle yields joint continuity of both within-interval spatial
derivatives, including at either endpoint. -/
theorem actualFiniteMixedRelativeDensity_closedSpatialJets_continuousOn
    {T : Set ℝ} (hT : T ⊆ Ioi (0 : ℝ))
    (hTime :
      ContinuousOn (fun z : ℝ × ℝ × ℝ =>
        deriv (fun s : ℝ => F.actualFiniteMixedRelativeDensity
          G hWall hlu hNull R D L hb hρ hnoise s.toNNReal z.2.1 z.2.2) z.1)
        (T ×ˢ (J ×ˢ J))) :
    let d := F.actualFiniteMixedRelativeDensity G hWall hlu hNull R D L hb hρ hnoise
    let Q := T ×ˢ (J ×ˢ J)
    ContinuousOn (fun z : ℝ × ℝ × ℝ =>
      derivWithin (fun x => d z.1.toNNReal x z.2.2) J z.2.1) Q ∧
    ContinuousOn (fun z : ℝ × ℝ × ℝ =>
      derivWithin (derivWithin (fun x => d z.1.toNNReal x z.2.2) J) J z.2.1) Q := by
  let d := F.actualFiniteMixedRelativeDensity G hWall hlu hNull R D L hb hρ hnoise
  let Q := T ×ˢ (J ×ˢ J)
  let pt (z : ℝ × ℝ × ℝ) := deriv (fun s : ℝ => d s.toNNReal z.2.1 z.2.2) z.1
  let px (z : ℝ × ℝ × ℝ) := derivWithin (fun x => d z.1.toNNReal x z.2.2) J z.2.1
  have hc : anchor ∈ J := ⟨by linarith,by linarith⟩
  have hw : wall ∈ J := by
    rw [hWall]
    cases isLower <;> simp [hlu.le]
  have hA : ContinuousOn a J :=
    (A.regular.diffusion.continuousOn.mono (subset_univ J)).congr (fun _ hx => (A.diffusion_eq hx).symm)
  have hB : ContinuousOn b J :=
    (A.regular.drift.mono (subset_univ J)).congr (fun _ hx => (A.drift_eq hx).symm)
  have hScale : ContinuousOn (scalarScaleDensity a b anchor 1) J :=
    ((A.regular.scaleDensity_continuousOn (mem_univ anchor) 1).mono (subset_univ J)).congr
      (fun _ hx => (A.scaleDensity_eq hc hx 1).symm)
  have hSpeed : ContinuousOn (scalarSpeedDensity a b anchor 1) J :=
    ((A.regular.speedDensity_continuousOn (mem_univ anchor) one_pos).mono (subset_univ J)).congr
      (fun x hx => by simp only [scalarSpeedDensity,A.diffusion_eq hx,A.scaleDensity_eq hc hx])
  have hX : MapsTo (fun z : ℝ × ℝ × ℝ => z.2.1) Q J := fun _ hz => hz.2.1
  let φ (p : (ℝ × ℝ × ℝ) × ℝ) : ℝ × ℝ × ℝ := (p.1.1,p.2,p.1.2.2)
  have hφ : Continuous φ := continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd.snd)
  have hφm : MapsTo φ (Q ×ˢ J) Q := fun _ hz => ⟨hz.1.1,hz.2,hz.1.2.2⟩
  have hG : ContinuousOn
      (Function.uncurry (fun (z : ℝ × ℝ × ℝ) (w : ℝ) =>
        scalarSpeedDensity a b anchor 1 w * pt (z.1,w,z.2.2))) (Q ×ˢ J) :=
    (hSpeed.comp continuous_snd.continuousOn (fun _ hz => hz.2)).mul (hTime.comp hφ.continuousOn hφm)
  have hInt : ContinuousOn (fun z : ℝ × ℝ × ℝ => ∫ w in wall..z.2.1,
      scalarSpeedDensity a b anchor 1 w * pt (z.1,w,z.2.2)) Q :=
    continuousOn_intervalIntegral_param hlu.le hG continuousOn_const continuous_snd.fst.continuousOn
      (fun _ _ => hw) hX
  have h1 : ContinuousOn px Q :=
    ((hScale.comp continuous_snd.fst.continuousOn hX).mul hInt).congr fun z hz =>
      (F.actualFiniteMixedRelativeDensity_closed_flux G hWall hlu hNull R D L hb hρ hnoise
        (hT hz.1) z.2.2).1 hz.2.1
  have hNum : ContinuousOn (fun z => pt z-b z.2.1 * px z) Q :=
    hTime.sub ((hB.comp continuous_snd.fst.continuousOn hX).mul h1)
  have hDen : ∀ z ∈ Q, a z.2.1 ≠ 0 := by
    intro z hz
    rw [← A.diffusion_eq (hX hz)]
    exact (A.regular.positive z.2.1 (mem_univ _)).ne'
  refine ⟨h1,((hNum.div (hA.comp continuous_snd.fst.continuousOn hX) hDen)).congr ?_⟩
  intro z hz
  exact (F.actualFiniteMixedRelativeDensity_closed_flux G hWall hlu hNull R D L hb hρ hnoise
    (hT hz.1) z.2.2).2 hz.2.1

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
