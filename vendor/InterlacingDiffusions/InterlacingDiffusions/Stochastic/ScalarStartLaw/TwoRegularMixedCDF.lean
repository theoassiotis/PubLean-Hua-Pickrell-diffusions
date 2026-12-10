module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedKernelNeumann
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallCDFSideIndicator

/-! The full physical CDF with one reflecting and one absorbing endpoint. -/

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
local notation "q" => (letI : IsFiniteMeasure ν := finiteSpeed; F.dominatedRieszRow R D hNull L hb hρ hNoise bound bound_spec)
local notation "hc" => (show mid ∈ Ioo l u from ⟨by linarith,by linarith⟩)

/-- Closed physical CDF at an interior threshold. The complement in the
right-reflecting orientation retains the atom at the absorbing left endpoint. -/
def actualFiniteMixedFullCDF (t : ℝ≥0) (x : ℝ) (y : Ioo l u) : ℝ :=
  let side := regularWallCDFSide isLower wall y.val
  if isLower then (κ t x).real side else 1-(κ t x).real side

local notation "Q" => F.actualFiniteMixedFullCDF hNull R D L hb hρ hNoise

/-- At all live starts the closed physical CDF agrees with the original
stopped law, including at the reflecting wall. -/
theorem actualFiniteMixedFullCDF_eq_absorbedRealCDF {x : ℝ} (hx : x ∈ insert wall (Ioo l u))
    (t : ℝ≥0) (y : Ioo l u) : Q t x y = F.absorbedRealCDF t x y.val := by
  have hk : κ t x = F.law ⟨x,hx⟩ t :=
    F.realStartKernel_apply_of_mem hNull R D L hb hρ hNoise (x,t) hx
  rw [actualFiniteMixedFullCDF,hk]
  exact (F.absorbedRealCDF_eq_regularWall_side_law R D ⟨x,hx⟩ t y).symm

include hWall hlu in
/-- A start at the absorbing endpoint has its unit atom at that endpoint. -/
theorem actualFiniteMixedFullCDF_absorbing (t : ℝ≥0) (y : Ioo l u) :
    Q t (if isLower then u else l) y = if isLower then 0 else 1 := by
  have hOut : (if isLower then u else l) ∉ insert wall (Ioo l u) := by
    rw [hWall]
    cases isLower <;> simp [hlu.ne,hlu.ne.symm]
  have hZero : κ t (if isLower then u else l) = 0 :=
    F.realStartKernel_apply_of_notMem hNull R D L hb hρ hNoise _ hOut
  simp [actualFiniteMixedFullCDF,hZero]

include G hWall hlu in
/-- Each actual closed CDF slice has a C² representative through the
physical interval, with zero reflecting derivative and its exact backward
operator. The start at the opposite endpoint is absorbed. -/
theorem actualFiniteMixedFullCDF_exists_neumann {t : ℝ} (ht : 0 < t) (y : Ioo l u) :
    ∃ v : ℝ → ℝ, ContDiffOn ℝ 2 v (Ioo (l-1) (u+1)) ∧
      EqOn (fun x => Q t.toNNReal x y) v (Icc l u) ∧
      HasDerivAt v 0 wall ∧ v (if isLower then u else l) = (if isLower then 0 else 1) ∧
      ∀ x ∈ Icc l u, HasDerivAt (fun s : ℝ => Q s.toNNReal x y)
        (scalarDiffusionGenerator a b v x) t := by
  let _ : IsFiniteMeasure ν := finiteSpeed
  let f := regularWallCDFSideIndicator W R D hc one_pos y
  let side := regularWallCDFSide isLower wall y.val
  have hEval (s : ℝ) (hs : 0 < s) (x : ℝ) :
      (∫ z, f z ∂κ s.toNNReal x).re = (κ s.toNNReal x).real side := by
    have hRow := F.dominatedRieszRow_eval R D hNull L hb hρ hNoise bound bound_spec
      (Real.toNNReal_pos.mpr hs) x f
    have hInd := F.dominatedRieszRow_indicator R D hNull L hb hρ hNoise hc one_pos bound bound_spec
      (Real.toNNReal_pos.mpr hs) x side (measurableSet_regularWallCDFSide isLower wall y.val)
      (regularWallCDFSide_speedMeasure_lt_top W R D hc one_pos y).ne
    exact (congrArg Complex.re (hRow.symm.trans hInd)).trans (Complex.ofReal_re _)
  obtain ⟨v,hv,hMatch,hNeu,hAbs,hTime⟩ :=
    F.mixed_realTimeKernel_l2Action_real_exists_neumann G hWall hlu hNull R D L hb hρ hNoise f ht
  let V (x : ℝ) := if isLower then v x else 1-v x
  have hEq (s : ℝ) (hs : 0 < s) (x : ℝ) : Q s.toNNReal x y =
      if isLower then (∫ z, f z ∂κ s.toNNReal x).re else 1-(∫ z, f z ∂κ s.toNNReal x).re := by
    rw [hEval s hs x]
    rfl
  refine ⟨V,?_,fun x hx => ?_,?_,?_,fun x hx => ?_⟩
  · cases isLower
    · exact contDiffOn_const.sub hv
    · exact hv
  · change Q t.toNNReal x y = V x
    rw [hEq t ht x, hMatch x hx]
  · cases isLower
    · simpa only [V,Bool.false_eq_true,ite_false,neg_zero] using hNeu.const_sub (1 : ℝ)
    · exact hNeu
  · cases isLower <;> simp_all [V]
  · have hLocal : (fun s : ℝ => Q s.toNNReal x y) =ᶠ[𝓝 t]
        (fun s => if isLower then (∫ z, f z ∂κ s.toNNReal x).re
          else 1-(∫ z, f z ∂κ s.toNNReal x).re) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using hEq s hs x
    have hGen : scalarDiffusionGenerator a b (fun z => 1-v z) x = -scalarDiffusionGenerator a b v x := by
      have hFirst : deriv (fun z => 1-v z) = fun z => -deriv v z := deriv_const_sub' (1 : ℝ)
      rw [scalarDiffusionGenerator,hFirst,deriv.fun_neg,scalarDiffusionGenerator]
      ring
    cases isLower
    · change HasDerivAt _ (scalarDiffusionGenerator a b (fun z => 1-v z) x) t
      rw [hGen]
      exact ((hTime x hx).const_sub (1 : ℝ)).congr_of_eventuallyEq hLocal
    · exact (hTime x hx).congr_of_eventuallyEq hLocal

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
