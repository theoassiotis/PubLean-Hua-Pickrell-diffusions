module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftBlockRows
public import InterlacingDiffusions.Kernel.FlowBlockPositivity

/-! Joint continuity of the actual absorbing-left equal-size determinant
in its half-closed starting rows and interior terminal rows. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2500000

open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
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
local notation "p" => actualLifetimeRegularDensity X R hNull hc hk
local notation "pd" => Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "C₀" => absorbingLeftBlockC Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "F₀" => absorbingLeftBlockCDF (wall := wall) X
local notation "P₀" => (fun (t x z : ℝ) => p t.toNNReal x z)
local notation "D₀" => (fun (t x z : ℝ) => pd t.toNNReal u v x z)

variable {n : ℕ}
local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "rank" => (fun i j : Fin (n+1) => flowRankShift equalFlowRank (.inl i) (.inr j))
local notation "M" => closedProductBlockMatrix rank P₀ F₀ C₀ D₀ mhat

local notation "T" => (univ.pi fun _ : ι => I)
local notation "U" => (univ.pi fun _ : ι => insert wall I)
local notation "Box" => fun m : ℕ => (univ.pi fun _ : ι => Icc wall (W.cutoff m))
local notation "Q" => fun (t : ℝ) (w : (ι → ℝ) × (ι → ℝ)) => (M t w.1 w.2).det

include D hd q₀ huv hEnd in
/-- Joint start and terminal continuity on every physical compact chart. -/
theorem absorbingLeftEqualBlockMatrix_det_continuousOn_chart_terminal
    {t : ℝ} (ht : 0 < t) (m : ℕ) :
    ContinuousOn (Q t) (Box m ×ˢ T) := by
  let S := Box m ×ˢ T
  obtain ⟨O,_,hO,K,hK,J,_⟩ := exists_absorbingLeftBlock_joint_row_jets
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd rank m
  apply continuousOn_iff_continuous_domRestrict.mpr
  let z (w : S) (i : ι) : I := ⟨w.val.2 i,(mem_univ_pi.mp w.property.2) i⟩
  have hz : Continuous z := by
    apply continuous_pi
    intro i
    have hv : Continuous (fun w : S => w.val.2 i) :=
      (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
    exact hv.subtype_mk (fun w => (mem_univ_pi.mp w.property.2) i)
  let H (w : S) : Matrix ι ι ℝ := Matrix.of fun i j => K (z w) i t (w.val.1 i) j
  have hH : Continuous H := by
    apply continuous_matrix
    intro i j
    rw [← continuousOn_univ]
    let g (w : S) : (ℝ × ℝ) × (ι → I) := ((t,w.val.1 i),z w)
    have hw : Continuous (fun w : S => w.val.1 i) :=
      (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)
    have hg : Continuous g := (continuous_const.prodMk hw).prodMk hz
    exact (J i j).value.comp hg.continuousOn
      (fun w _ => ⟨⟨ht,hO (mem_univ_pi.mp w.property.1 i)⟩,mem_univ _⟩)
  have hEq (w : S) : (M t w.val.1 w.val.2).det = (H w).det := by
    apply congrArg Matrix.det
    ext i j
    rw [show H w i j = K (z w) i t (w.val.1 i) j from rfl,
      hK _ _ _ _ _ ht (mem_univ_pi.mp w.property.1 i)]
    cases i <;> cases j <;> rfl
  change Continuous (fun w : S => (M t w.val.1 w.val.2).det)
  simp_rw [hEq]
  exact continuous_id.matrix_det.comp hH

include D hd q₀ huv hEnd in
/-- The exact determinant is jointly continuous at arbitrary half-closed
starts and interior terminals, including simultaneous contacts at the wall. -/
theorem absorbingLeftEqualBlockMatrix_det_continuousOn_halfClosed_terminal
    {t : ℝ} (ht : 0 < t) :
    ContinuousOn (Q t) (U ×ˢ T) := by
  classical
  intro w hw
  have hSide (s : ℝ) (hs : s ∈ I) : wall < s :=
    W.strict_side_of_mem R.ordConnected D.endpoint_outside hs
  have hCov (i : ι) : ∃ m, w.1 i < W.cutoff m := by
    rcases (mem_univ_pi.mp hw.1) i with h | h
    · exact ⟨0,h ▸ W.wall_gap 0⟩
    · exact W.covers _ h
  choose m hm using hCov
  let m₀ := Finset.univ.sup m
  have hm₀ (i : ι) : w.1 i < W.cutoff m₀ :=
    (hm i).trans_le (W.ordered _ _ (Finset.le_sup (Finset.mem_univ i)))
  have hWL (y : (ι → ℝ) × (ι → ℝ)) (hy : y ∈ U ×ˢ T) (i : ι) : wall ≤ y.1 i :=
    ((mem_univ_pi.mp hy.1) i).elim (fun he => he.ge) (fun he => (hSide _ he).le)
  have hM : w ∈ Box m₀ ×ˢ T :=
    ⟨mem_univ_pi.mpr (fun i => ⟨hWL w hw i,(hm₀ i).le⟩),hw.2⟩
  have htN : ∀ᶠ y : (ι → ℝ) × (ι → ℝ) in 𝓝 w, ∀ i, y.1 i < W.cutoff m₀ := by
    apply eventually_all.mpr
    intro i
    exact ((continuous_apply i).comp continuous_fst).continuousAt (Iio_mem_nhds (hm₀ i))
  have hNear : ∀ᶠ y in 𝓝[U ×ˢ T] w, y ∈ Box m₀ ×ˢ T := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds htN] with y hy hh
    exact ⟨mem_univ_pi.mpr (fun i => ⟨hWL y hy i,(hh i).le⟩),hy.2⟩
  exact (absorbingLeftEqualBlockMatrix_det_continuousOn_chart_terminal
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd ht m₀ w hM).mono_left
    (nhdsWithin_le_iff.mpr hNear)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
