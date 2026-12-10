module

public import InterlacingDiffusions.Analysis.BlockProductTests
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightBlockRowsContacts

/-! Smooth compact product tests against the actual right-wall greater-Y
determinant. The differentiated lower-left columns can be evaluated
using just the mass of the reflecting-dual scalar transition. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option quotPrecheck false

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
  {W : ScalarOneWallExhaustion I false wall}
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
  (hEnd : scalarFellerLowerN a b I c k q₀.val = ⊤)

local notation "mhat" => scalarScaleDensity a b c k
local notation "kd" => 1/(a c*k)
local notation "hkd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "p" => actualLifetimeRegularDensity X R hNull hc hk
local notation "pd" => Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc hkd

local notation "C₀" => absorbingRightBlockC Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "D₀" => fun (t x z : ℝ) => pd t.toNNReal u v x z
local notation "P₀" => fun (t x z : ℝ) => p t.toNNReal x z
local notation "F₀" => fun (t x z : ℝ) => X.absorbedRealCDF t.toNNReal x z
local notation "Q₀" => absorbingRightProductBlockTest X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

variable {nx ny : ℕ}
local notation "ι" => Fin nx ⊕ Fin ny

/-- A single actual entry as a function of its terminal coordinate. -/
def absorbingRightBlockEntry (rank : Matrix (Fin nx) (Fin ny) ℝ) (i j : ι) (t x z : ℝ) : ℝ :=
  closedProductBlockMatrix rank P₀ F₀ C₀ D₀ mhat t (fun _ => x) (fun _ => z) i j

local notation "entry" => absorbingRightBlockEntry X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

include D hd q₀ huv hEnd in
/-- Actual scalar entries are continuous on the interior terminal
interval for every half-closed start. -/
theorem absorbingRightBlockEntry_continuousOn_terminal
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (i j : ι) {t x : ℝ} (ht : 0 < t)
    (hx : x ∈ insert wall I) : ContinuousOn (entry rank i j t x) I := by
  obtain ⟨n,hn⟩ : ∃ n, x ∈ Icc (W.cutoff n) wall := by
    rcases mem_insert_iff.mp hx with rfl | hxI
    · exact ⟨0,(W.wall_gap 0).le,le_rfl⟩
    · obtain ⟨n,hn⟩ := W.covers x hxI
      exact ⟨n,hn.le,(W.strict_side_of_mem R.ordConnected D.endpoint_outside hxI).le⟩
  obtain ⟨O,hO,hChart,K,hK,J,_⟩ :=
    exists_absorbingRightBlock_joint_row_jets X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
      q₀ u v huv hEnd rank n
  let e (z : I) : (ℝ × ℝ) × (ι → I) := ((t,x),fun _ => z)
  have he : Continuous e := continuous_const.prodMk (continuous_pi fun _ => continuous_id)
  have hKI : Continuous (fun z : I => K (fun _ => z) i t x j) :=
    (J i j).value.comp_continuous he (fun z => ⟨⟨ht,hChart hn⟩,mem_univ _⟩)
  rw [continuousOn_iff_continuous_domRestrict]
  apply hKI.congr
  intro z
  exact hK (fun _ => z) i j t x ht hn

include X D hd q₀ huv hEnd in
/-- Exact terminal integration by parts for the C entry, also for the
actual dual start at the reflecting wall. -/
theorem absorbingRightBlockC_setIntegral_eq
    {l r t x : ℝ} (hlr : l ≤ r) (hJ : Icc l r ⊆ I) (ht : 0 < t) (hx : x ∈ insert wall I)
    (f f' : ℝ → ℝ) (hf : ∀ z ∈ Icc l r, HasDerivAt f (f' z) z)
    (hf' : ContinuousOn f' (Icc l r)) (hl : f l = 0) (hr : f r = 0) :
    (∫ z in Icc l r, f z * C₀ t x z) =
      -(∫ z in Icc l r, (f' z / mhat z) * D₀ t x z) := by
  have hder (z : ℝ) (hz : z ∈ Icc l r) :
      HasDerivAt (fun s => D₀ t x s / mhat s) (C₀ t x z) z :=
    absorbingRightBlockC_hasDerivAt_normalized_D X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd ht hx ⟨z,hJ hz⟩
  have hCont : ContinuousOn (C₀ t x) (Icc l r) := by
    have h := absorbingRightBlockEntry_continuousOn_terminal X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (.inr 0) (.inl 0) ht hx
    exact h.mono hJ
  rw [setIntegral_mul_terminalDeriv_eq_neg hlr f f' (fun z => D₀ t x z/mhat z)
    (C₀ t x) hf hder hf' hCont hl hr]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => by dsimp only [Pi.div_apply]; ring

include D hd q₀ huv hEnd in
/-- A compact product test against the actual block is a determinant
of scalar tested entries. Each column uses only its own terminal
coordinate. -/
theorem absorbingRightProductBlockTest_eq_det
    {l u' t : ℝ} (hJ : Icc l u' ⊆ I) (ht : 0 < t)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (w : ι → ℝ)
    (hw : ∀ i, w i ∈ insert wall I)
    (f : ι → ℝ → ℝ) (hf : ∀ j, ContinuousOn (f j) (Icc l u')) :
    Q₀ (Measure.pi (fun _ : ι => volume.restrict (Icc l u'))) rank
      (fun z => ∏ j, f j (z j)) t w =
        (Matrix.of fun i j => ∫ z in Icc l u', f j z * entry rank i j t (w i) z).det := by
  unfold absorbingRightProductBlockTest closedProductBlockTest
  have hMatrix (z : ι → ℝ) : closedProductBlockMatrix rank P₀ F₀ C₀ D₀ mhat t w z =
      (Matrix.of fun i j => entry rank i j t (w i) (z j)) := by
    funext i j
    cases i <;> cases j <;> rfl
  simp_rw [hMatrix]
  apply integral_productTest_det_columns_pi (fun _ => volume.restrict (Icc l u')) f
    (fun i j z => entry rank i j t (w i) z)
  intro i j
  have h := absorbingRightBlockEntry_continuousOn_terminal X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd rank i j ht (hw i)
  exact ((hf j).mul (h.mono hJ)).integrableOn_compact isCompact_Icc

end InterlacingDiffusions.Stochastic.ScalarStartLaw
