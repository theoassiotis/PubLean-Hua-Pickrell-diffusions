module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftTestedBoundary

/-! Positive remaining-time continuity of the actual absorbing-left
determinant against compact product tests. -/

@[expose] public section
noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I true wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
    scalarFellerUpperN a b I c k q₀.val = ⊤)

local notation "mhat" => scalarScaleDensity a b c k
local notation "kd" => 1/(a c*k)
local notation "hkd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "p" => actualLifetimeRegularDensity X R hNull hc hk
local notation "pd" => Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc hkd

local notation "C₀" => absorbingLeftBlockC Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "D₀" => fun (t x z : ℝ) => pd t.toNNReal u v x z
local notation "P₀" => fun (t x z : ℝ) => p t.toNNReal x z
local notation "F₀" => absorbingLeftBlockCDF (wall := wall) X
local notation "Q₀" => absorbingLeftProductBlockTest X Y G R R' D' hNull hc hk L hbd hρ hNoise u v


variable {n : ℕ}
local notation "ι" => Fin n ⊕ Fin n
local notation "e" => equalFlowRankEquiv n
local notation "entry" => absorbingLeftBlockEntry X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

include D hd q₀ huv hEnd in
/-- For a fixed half-closed source configuration, a tested block is
continuous at each positive remaining time, also when its source sits
on the reflecting or absorbing left wall. -/
theorem absorbingLeftProductBlockTest_continuousAt_positive
    {l r : ℝ} (hJ : Icc l r ⊆ I) (rank : Matrix (Fin n) (Fin n) ℝ)
    (f : ι → ℝ → ℝ) (hf : ∀ j, ContinuousOn (f j) (Icc l r))
    (w : ι → ℝ) (hw : ∀ i, w i ∈ insert wall I) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun t => Q₀ (Measure.pi (fun _ : ι => volume.restrict (Icc l r))) rank
      (fun z => ∏ j, f j (z j)) t w) t := by
  let A (s : ℝ) : Matrix ι ι ℝ :=
    Matrix.of fun i j => ∫ z in Icc l r, f j z * entry rank i j s (w i) z
  have hEntry (i j : ι) : ContinuousAt
      (fun s => ∫ z in Icc l r, f j z * entry rank i j s (w i) z) t := by
    obtain ⟨m,hm⟩ : ∃ m, w i ∈ Icc wall (W.cutoff m) := by
      rcases mem_insert_iff.mp (hw i) with hi | hi
      · exact ⟨0,hi.ge,(hi.trans_le (W.wall_gap 0).le)⟩
      · obtain ⟨m,hm⟩ := W.covers (w i) hi
        exact ⟨m,(W.strict_side_of_mem R.ordConnected D.endpoint_outside hi).le,hm.le⟩
    have hC := absorbingLeftBlock_testedEntry_continuousOn_chart X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd hJ rank i j (f j) (hf j) m
    let g (s : ℝ) : ℝ × ℝ := (s,w i)
    have hg : Continuous g := continuous_id.prodMk continuous_const
    have hMap : MapsTo g (Ioi (0 : ℝ)) (Ioi (0 : ℝ) ×ˢ Icc wall (W.cutoff m)) :=
      fun s hs => ⟨hs,hm⟩
    have hSlice := hC.comp hg.continuousOn hMap
    simpa only [Function.comp_def,g] using hSlice.continuousAt (Ioi_mem_nhds ht)
  have hA : ContinuousAt A t := continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => hEntry i j
  have h := (continuous_id.matrix_det.continuousAt (x := A t)).comp hA
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact absorbingLeftProductBlockTest_eq_det X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
    q₀ u v huv hEnd hJ hs rank w hw f hf

end InterlacingDiffusions.Stochastic.ScalarStartLaw
