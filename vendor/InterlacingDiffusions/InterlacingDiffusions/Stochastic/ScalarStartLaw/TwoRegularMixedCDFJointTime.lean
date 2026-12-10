module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedCDF
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedKernelJointTime

/-! Joint positive-time continuity of the actual mixed full CDF and its time jet. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology InnerProductSpace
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
local notation "ν" => scalarSpeedMeasure a b (Ioo l u) mid 1


local notation "finiteSpeed" => (ScalarTwoRegularSiegmundFamily.twoRegular_speed_measure_isFinite hlu A)

local notation "bound" =>
  (F.exists_mixedKernelSpeedEnvelope G hWall hlu hNull R D L hb hρ hNoise).choose
local notation "bound_spec" =>
  (F.exists_mixedKernelSpeedEnvelope G hWall hlu hNull R D L hb hρ hNoise).choose_spec
local notation "H" => Lp ℂ 2 ν
local notation "q" => (letI : IsFiniteMeasure ν := finiteSpeed; F.dominatedRieszRow R D hNull L hb hρ hNoise bound bound_spec)
local notation "Act" => (letI : IsFiniteMeasure ν := finiteSpeed; F.dominatedKernelL2Action R D hNull L hb hρ hNoise bound bound_spec)
local notation "Q" => F.actualFiniteMixedFullCDF hNull R D L hb hρ hNoise
local notation "hc" => (show mid ∈ Ioo l u from ⟨by linarith,by linarith⟩)
local notation "S" => F.l2Operator hNull R D L hb hρ hNoise (c := mid) hc one_pos
local notation "T" => (fun t : ℝ => S (Real.toNNReal t))

include G hWall hlu in
/-- The closed physical CDF and its time derivative are jointly continuous
at positive time, with the interior threshold as a parameter. -/
theorem actualFiniteMixedFullCDF_value_time_continuousOn :
    let Dom := (Ioi (0 : ℝ) ×ˢ Icc l u) ×ˢ (univ : Set (Ioo l u))
    ContinuousOn (fun z : (ℝ × ℝ) × Ioo l u => Q z.1.1.toNNReal z.1.2 z.2) Dom ∧
      ContinuousOn (fun z : (ℝ × ℝ) × Ioo l u =>
        deriv (fun s : ℝ => Q s.toNNReal z.1.2 z.2) z.1.1) Dom := by
  let _ : IsFiniteMeasure ν := finiteSpeed
  let Dom := (Ioi (0 : ℝ) ×ˢ Icc l u) ×ˢ (univ : Set (Ioo l u))
  let f := regularWallCDFSideIndicator W R D hc one_pos
  have hf : Continuous f := regularWallCDFSideIndicator_continuous W R D hc one_pos
  have hQ (s : ℝ) (hs : 0 < s) (x : ℝ) (y : Ioo l u) :
      Q s.toNNReal x y = if isLower then (Act s x (f y)).re else 1-(Act s x (f y)).re := by
    let side := regularWallCDFSide isLower wall y.val
    have hInd := F.dominatedRieszRow_indicator R D hNull L hb hρ hNoise hc one_pos bound bound_spec
      (Real.toNNReal_pos.mpr hs) x side (measurableSet_regularWallCDFSide isLower wall y.val)
      (regularWallCDFSide_speedMeasure_lt_top W R D hc one_pos y).ne
    have hRe : (Act s x (f y)).re = (κ s.toNNReal x).real side :=
      (congrArg Complex.re hInd).trans (Complex.ofReal_re _)
    rw [hRe]
    rfl
  have hPair (p : (ℝ × ℝ) × Ioo l u) (hp : p ∈ Dom) :
      ContinuousWithinAt (fun z : (ℝ × ℝ) × Ioo l u => Q z.1.1.toNNReal z.1.2 z.2) Dom p ∧
        ContinuousWithinAt (fun z : (ℝ × ℝ) × Ioo l u =>
          deriv (fun s : ℝ => Q s.toNNReal z.1.2 z.2) z.1.1) Dom p := by
    have hp0 : 0 < p.1.1 := hp.1.1
    let r := (p.1.1/2).toNNReal
    have hr : 0 < r := Real.toNNReal_pos.mpr (half_pos hp0)
    have hrp : (r : ℝ) < p.1.1 := by
      rw [show (r : ℝ) = p.1.1/2 from Real.coe_toNNReal _ (div_nonneg hp0.le (by norm_num))]
      exact half_lt_self hp0
    let E := (Ioi (r : ℝ) ×ˢ Icc l u) ×ˢ (univ : Set (Ioo l u))
    have hE : E ∈ 𝓝[Dom] p := by
      have hT : {z : (ℝ × ℝ) × Ioo l u | (r : ℝ) < z.1.1} ∈ 𝓝[Dom] p := nhdsWithin_le_nhds
        ((continuous_fst.fst.continuousAt (x := p)).tendsto.eventually (Ioi_mem_nhds hrp))
      filter_upwards [hT,self_mem_nhdsWithin (s := Dom)] with z hz hDom
      exact ⟨⟨hz,hDom.1.2⟩,hDom.2⟩
    obtain ⟨_,hLip⟩ := F.exists_actualFiniteMixedRieszRow_lipschitzOn G hWall hlu hNull R D L hb hρ hNoise hr
    have hR : ContinuousOn (fun z : (ℝ × ℝ) × Ioo l u => q r z.1.2) E :=
      hLip.continuousOn.comp continuous_fst.snd.continuousOn (fun _ hz => hz.1.2)
    have hF : Continuous (fun z : (ℝ × ℝ) × Ioo l u => f z.2) := hf.comp continuous_snd
    have hWrap (J : ℝ → H →L[ℂ] H) (hJ : ContinuousOn J (Ioi (0 : ℝ))) :
        ContinuousWithinAt (fun z : (ℝ × ℝ) × Ioo l u =>
          (inner ℂ (q r z.1.2) (J (z.1.1-(r : ℝ)) (f z.2))).re) Dom p := by
      have ht := hJ.comp (continuous_fst.fst.sub continuous_const).continuousOn
        (show MapsTo (fun z : (ℝ × ℝ) × Ioo l u => z.1.1-(r : ℝ)) E (Ioi (0 : ℝ)) from
          fun _ hz => sub_pos.mpr hz.1.1)
      have hCont := Complex.continuous_re.comp_continuousOn (hR.inner (ht.clm_apply hF.continuousOn))
      exact (hCont p ⟨⟨hrp,hp.1.2⟩,hp.2⟩).mono_of_mem_nhdsWithin hE
    have hT : ContinuousOn T (Ioi (0 : ℝ)) := by
      intro t ht
      exact (F.l2Operator_hasDerivAt hNull R D L hb hρ hNoise hc one_pos ht).continuousAt.continuousWithinAt
    have hD := F.l2Operator_deriv_continuousOn hNull R D L hb hρ hNoise hc one_pos
    let V (z : (ℝ × ℝ) × Ioo l u) := (inner ℂ (q r z.1.2) (T (z.1.1-(r : ℝ)) (f z.2))).re
    let Vt (z : (ℝ × ℝ) × Ioo l u) :=
      (inner ℂ (q r z.1.2) (deriv T (z.1.1-(r : ℝ)) (f z.2))).re
    have hV : ContinuousWithinAt (fun z => if isLower then V z else 1-V z) Dom p := by
      split_ifs with h
      · exact hWrap T hT
      · exact continuous_const.continuousWithinAt.sub (hWrap T hT)
    have hVt : ContinuousWithinAt (fun z => if isLower then Vt z else -Vt z) Dom p := by
      split_ifs with h
      · exact hWrap (deriv T) hD
      · exact (hWrap (deriv T) hD).neg
    refine ⟨hV.congr_of_eventuallyEq_of_mem ?_ hp,hVt.congr_of_eventuallyEq_of_mem ?_ hp⟩
    · filter_upwards [hE] with z hz
      have hs := r.coe_nonneg.trans_lt hz.1.1
      have hAnchor := F.dominatedKernelL2Action_eq_fixed_anchor R D hNull L hb hρ hNoise
        hc one_pos bound bound_spec hr hz.1.1.le z.1.2 (f z.2)
      have hRe : (Act z.1.1 z.1.2 (f z.2)).re = V z := by
        simpa only [V,dominatedKernelL2Action,Real.toNNReal_coe] using congrArg Complex.re hAnchor
      exact (hQ z.1.1 hs z.1.2 z.2).trans (by rw [hRe])
    · filter_upwards [hE] with z hz
      have hs := r.coe_nonneg.trans_lt hz.1.1
      have hA := F.dominatedKernelL2Action_hasDerivAt_fixed_anchor R D hNull L hb hρ hNoise
        hc one_pos bound bound_spec hr hz.1.1 z.1.2 (f z.2)
      have hDer : HasDerivAt (fun s : ℝ => (Act s z.1.2 (f z.2)).re) (Vt z) z.1.1 := by
        simpa only [Vt,dominatedKernelL2Action,Real.toNNReal_coe,Function.comp_def,Complex.reCLM_apply] using
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt z.1.1 hA
      have hEq : (fun s => Q s.toNNReal z.1.2 z.2) =ᶠ[𝓝 z.1.1]
          (fun s => if isLower then (Act s z.1.2 (f z.2)).re else 1-(Act s z.1.2 (f z.2)).re) := by
        filter_upwards [Ioi_mem_nhds hs] with s h using hQ s h z.1.2 z.2
      split_ifs at hEq ⊢ with h
      · exact (hDer.congr_of_eventuallyEq hEq).deriv
      · exact ((hDer.const_sub 1).congr_of_eventuallyEq hEq).deriv
  exact ⟨fun p hp => (hPair p hp).1,fun p hp => (hPair p hp).2⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
