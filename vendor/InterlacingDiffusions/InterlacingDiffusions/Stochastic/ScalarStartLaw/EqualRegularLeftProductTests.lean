module

public import InterlacingDiffusions.Analysis.BlockProductTests
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftBlockRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FellerDensityGlobalStartBounds
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularAColumnMass

/-! Smooth compact product tests against the actual absorbing-left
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

variable {nx ny : ℕ}
local notation "ι" => Fin nx ⊕ Fin ny

/-- A single actual entry as a function of its terminal coordinate. -/
def absorbingLeftBlockEntry (rank : Matrix (Fin nx) (Fin ny) ℝ) (i j : ι) (t x z : ℝ) : ℝ :=
  closedProductBlockMatrix rank P₀ F₀ C₀ D₀ mhat t (fun _ => x) (fun _ => z) i j

local notation "entry" => absorbingLeftBlockEntry X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

include D hd q₀ huv hEnd in
/-- Actual scalar entries are continuous on the interior terminal
interval for every half-closed start. -/
theorem absorbingLeftBlockEntry_continuousOn_terminal
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (i j : ι) {t x : ℝ} (ht : 0 < t)
    (hx : x ∈ insert wall I) : ContinuousOn (entry rank i j t x) I := by
  obtain ⟨n,hn⟩ : ∃ n, x ∈ Icc wall (W.cutoff n) := by
    rcases mem_insert_iff.mp hx with rfl | hxI
    · exact ⟨0,le_rfl,(W.wall_gap 0).le⟩
    · obtain ⟨n,hn⟩ := W.covers x hxI
      exact ⟨n,(W.strict_side_of_mem R.ordConnected D.endpoint_outside hxI).le,hn.le⟩
  obtain ⟨O,hO,hChart,K,hK,J,_⟩ :=
    exists_absorbingLeftBlock_joint_row_jets X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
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
theorem absorbingLeftBlockC_setIntegral_eq
    {l r t x : ℝ} (hlr : l ≤ r) (hJ : Icc l r ⊆ I) (ht : 0 < t) (hx : x ∈ insert wall I)
    (f f' : ℝ → ℝ) (hf : ∀ z ∈ Icc l r, HasDerivAt f (f' z) z)
    (hf' : ContinuousOn f' (Icc l r)) (hl : f l = 0) (hr : f r = 0) :
    (∫ z in Icc l r, f z * C₀ t x z) =
      -(∫ z in Icc l r, (f' z / mhat z) * D₀ t x z) := by
  obtain ⟨C,_,hC,_⟩ :=
    exists_regularAbsorbingLeft_CEntry_closed_jets_of_normalized_D X Y G R R' D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd D
  have hder (z : ℝ) (hz : z ∈ Icc l r) :
      HasDerivAt (fun s => D₀ t x s / mhat s) (C₀ t x z) z := by
    have h := hC ⟨z,hJ hz⟩ t ht x hx
    exact h.congr_deriv h.deriv.symm
  have hCont : ContinuousOn (C₀ t x) (Icc l r) := by
    have h := absorbingLeftBlockEntry_continuousOn_terminal X Y G R R' D D' hd hNull hc hk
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
theorem absorbingLeftProductBlockTest_eq_det
    {l u' t : ℝ} (hJ : Icc l u' ⊆ I) (ht : 0 < t)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (w : ι → ℝ)
    (hw : ∀ i, w i ∈ insert wall I)
    (f : ι → ℝ → ℝ) (hf : ∀ j, ContinuousOn (f j) (Icc l u')) :
    Q₀ (Measure.pi (fun _ : ι => volume.restrict (Icc l u'))) rank
      (fun z => ∏ j, f j (z j)) t w =
        (Matrix.of fun i j => ∫ z in Icc l u', f j z * entry rank i j t (w i) z).det := by
  unfold absorbingLeftProductBlockTest closedProductBlockTest
  have hMatrix (z : ι → ℝ) : closedProductBlockMatrix rank P₀ F₀ C₀ D₀ mhat t w z =
      (Matrix.of fun i j => entry rank i j t (w i) (z j)) := by
    funext i j
    cases i <;> cases j <;> rfl
  simp_rw [hMatrix]
  apply integral_productTest_det_columns_pi (fun _ => volume.restrict (Icc l u')) f
    (fun i j z => entry rank i j t (w i) z)
  intro i j
  have h := absorbingLeftBlockEntry_continuousOn_terminal X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd rank i j ht (hw i)
  exact ((hf j).mul (h.mono hJ)).integrableOn_compact isCompact_Icc

include hd q₀ huv hEnd in
/-- The absolute D-row mass on a compact terminal interval is exactly
the mass of the actual reflected scalar transition on that interval. -/
theorem absorbingLeftBlockD_absMass_eq
    {l r t x : ℝ} (hJ : Icc l r ⊆ I) (ht : 0 < t) (hx : x ∈ insert wall I) :
    IntegrableOn (D₀ t x) (Icc l r) volume ∧
      (∫ z in Icc l r, |D₀ t x z|) =
        (Y.realTimeKernel hNull R' D' L hbd hρ hNoise t.toNNReal x).real (Icc l r) := by
  have hEndD := regularAbsorbingLeft_dual_opposite_nonregular R R' hd hc hk q₀ hEnd
  have ht' := Real.toNNReal_pos.mpr ht
  have hPos : ∀ᵐ z ∂volume.restrict (Icc l r), 0 ≤ D₀ t x z := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    exact Y.averagedDensity_nonneg_insertWall G R' D' hNull hc hkd L hbd hρ hNoise
      q₀ u v huv hEndD ht' hx (hJ hz)
  have habs : (fun z => |D₀ t x z|) =ᵐ[volume.restrict (Icc l r)] D₀ t x :=
    hPos.mono fun z hz => abs_of_nonneg hz
  have hi := (Y.integrableOn_abs_averagedDensity_and_integral_le_one G R' D' hNull hc hkd
    L hbd hρ hNoise q₀ u v huv hEndD isCompact_Icc hJ ht' hx).1.congr habs
  refine ⟨hi,?_⟩
  rw [integral_congr_ae habs,measureReal_def,
    Y.realTimeKernel_eq_withDensity_averagedDensity_insertWall G R' D' hNull hc hkd
      L hbd hρ hNoise q₀ u v huv hEndD ht' hx,
    withDensity_apply _ measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr hJ,← ofReal_integral_eq_lintegral_ofReal hi hPos,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hPos)]


include D in
private theorem absorbingLeft_primalAbsMass_le_one {t x : ℝ} (ht : 0 < t)
    (hx : x ∈ insert wall I) :
    Integrable (P₀ t x) volume ∧ (∫ z, |P₀ t x z|) ≤ 1 := by
  rcases mem_insert_iff.mp hx with hWall | hxI
  · subst x
    have h : (P₀ t wall) = 0 := by
      funext z
      simp [actualLifetimeRegularDensity,lifetimeHalfTimeLebesgueDensity,halfTimeRieszDensity,
        actualLifetimeRieszRow,D.endpoint_outside]
    simp [h]
  · let X₀ : I := ⟨x,hxI⟩
    have h := actualLifetimeRegularDensity_properties X R hNull hc hk (Real.toNNReal_pos.mpr ht)
    obtain ⟨hi,hK⟩ := h.1 X₀
    have hp : ∀ᵐ z ∂volume, 0 ≤ P₀ t x z := Eventually.of_forall (h.2.1 X₀)
    have he : (∫ z, |P₀ t x z|) = (X.kernel R (X₀,t.toNNReal)).real univ := by
      rw [integral_congr_ae (hp.mono fun _ hz => abs_of_nonneg hz),measureReal_def,hK,
        withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hi hp,ENNReal.toReal_ofReal (integral_nonneg_of_ae hp)]
    exact ⟨hi,he.trans_le (by
      simpa only [measureReal_def,ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (X.kernel_mass_le_one R (X₀,t.toNNReal)))⟩

private theorem absorbingLeft_cdf_mem_unitInterval (t x z : ℝ) (hx : x ∈ insert wall I) :
    F₀ t x z ∈ Icc 0 1 := by
  by_cases h : x = wall
  · simp [absorbingLeftBlockCDF,h]
  · rw [absorbingLeftBlockCDF,ite_eq_right h]
    exact X.absorbedRealCDF_mem_unitInterval ((mem_insert_iff.mp hx).resolve_left h)

include D hd q₀ huv hEnd in
/-- All tested entries share a bound for every legal start and positive
remaining time. The bound uses only scalar row masses. -/
theorem exists_absorbingLeftProductBlockEntry_uniform_bound
    {l r : ℝ} (hlr : l ≤ r) (hJ : Icc l r ⊆ I)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (f f' : ι → ℝ → ℝ)
    (hf : ∀ j, ContinuousOn (f j) (Icc l r))
    (hfD : ∀ j z, z ∈ Icc l r → HasDerivAt (f j) (f' j z) z)
    (hfC : ∀ j, ContinuousOn (f' j) (Icc l r))
    (hl : ∀ j, f j l = 0) (hr : ∀ j, f j r = 0) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ t > (0 : ℝ), ∀ x ∈ insert wall I, ∀ i j,
      ‖∫ z in Icc l r, f j z * entry rank i j t x z‖ ≤ N := by
  classical
  have hmC : ContinuousOn mhat (Icc l r) := (R.scaleDensity_continuousOn hc k).mono hJ
  have hM (i j : ι) : ∃ M : ℝ, ∀ t > (0 : ℝ), ∀ x ∈ insert wall I,
      ‖∫ z in Icc l r, f j z * entry rank i j t x z‖ ≤ M := by
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf (.inl j))
        refine ⟨max M 0,fun t ht x hx => ?_⟩
        obtain ⟨hi,ha⟩ := absorbingLeft_primalAbsMass_le_one X R D hNull hc hk ht hx
        have hb : (∫ z in Icc l r, |P₀ t x z|) ≤ 1 :=
          (setIntegral_le_integral hi.abs (Eventually.of_forall fun _ => abs_nonneg _)).trans ha
        have h := norm_setIntegral_mul_le_mul_absMass (M := max M 0) (f (.inl j)) (P₀ t x)
          (fun z hz => (hM z hz).trans (le_max_left _ _)) hi.integrableOn
        exact h.trans (by simpa using mul_le_mul_of_nonneg_left hb (le_max_right M 0))
      | inr j =>
        obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hf (.inr j)).mul hmC)
        let B := max M 0 * (1+‖rank i j‖)
        refine ⟨∫ _ in Icc l r, B,fun t ht x hx => ?_⟩
        apply norm_integral_le_of_norm_le (integrable_const B)
        filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
        change ‖f (.inr j) z * (mhat z * (F₀ t x z-rank i j))‖ ≤ B
        have hcdf := absorbingLeft_cdf_mem_unitInterval X t x z hx
        rw [← mul_assoc,norm_mul]
        have hnorm : ‖F₀ t x z‖ ≤ 1 := by
          simpa only [Real.norm_eq_abs,abs_of_nonneg hcdf.1] using hcdf.2
        exact mul_le_mul ((hM z hz).trans (le_max_left _ _))
          ((norm_sub_le _ _).trans (add_le_add hnorm le_rfl)) (norm_nonneg _) (le_max_right _ _)
    | inr i =>
      have hd' := fun {t x : ℝ} (ht : 0 < t) (hx : x ∈ insert wall I) =>
        absorbingLeftBlockD_absMass_eq Y G R R' D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd
          hJ ht hx
      have hD (t x : ℝ) (ht : 0 < t) (hx : x ∈ insert wall I) :
          (∫ z in Icc l r, |D₀ t x z|) ≤ 1 := by
        rw [(hd' ht hx).2]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by
          rw [ENNReal.ofReal_one]
          change (Y.realStartKernel hNull R' D' L hbd hρ hNoise (x,t.toNNReal)) (Icc l r) ≤ 1
          exact (measure_mono (subset_univ (Icc l r))).trans
            (Y.realStartKernel_mass_le_one hNull R' D' L hbd hρ hNoise (x,t.toNNReal)))
      cases j with
      | inl j =>
        have hC : ContinuousOn (fun z => f' (.inl j) z / mhat z) (Icc l r) :=
          (hfC _).div hmC (fun z _ => (scalarScaleDensity_pos a b c hk z).ne')
        obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hC
        refine ⟨max M 0,fun t ht x hx => ?_⟩
        change ‖∫ z in Icc l r, f (.inl j) z * C₀ t x z‖ ≤ _
        rw [absorbingLeftBlockC_setIntegral_eq X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
          q₀ u v huv hEnd hlr hJ ht hx _ _ (hfD _) (hfC _) (hl _) (hr _),norm_neg]
        have h := norm_setIntegral_mul_le_mul_absMass (M := max M 0)
          (fun z => f' (.inl j) z / mhat z) (D₀ t x)
          (fun z hz => (hM z hz).trans (le_max_left _ _)) (hd' ht hx).1
        exact h.trans (by simpa using mul_le_mul_of_nonneg_left (hD t x ht hx) (le_max_right M 0))
      | inr j =>
        obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf (.inr j))
        refine ⟨max M 0,fun t ht x hx => ?_⟩
        have h := norm_setIntegral_mul_le_mul_absMass (M := max M 0) (f (.inr j)) (D₀ t x)
          (fun z hz => (hM z hz).trans (le_max_left _ _)) (hd' ht hx).1
        exact h.trans (by simpa using mul_le_mul_of_nonneg_left (hD t x ht hx) (le_max_right M 0))
  choose M hM using hM
  let K := Finset.univ.sup (fun ij : ι × ι => (M ij.1 ij.2).toNNReal)
  refine ⟨max (K : ℝ) 1,le_max_right _ _,fun t ht x hx i j => ?_⟩
  exact (((hM i j t ht x hx).trans (Real.le_coe_toNNReal _)).trans
    (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun ij : ι × ι => (M ij.1 ij.2).toNNReal)
      (Finset.mem_univ (i,j))))).trans (le_max_left _ _)

include D hd q₀ huv hEnd in
/-- Smooth product tests have a single bound for all legal starts and
all positive remaining times. The test need not have a sign. -/
theorem exists_absorbingLeftProductBlockTest_uniform_bound
    {l r : ℝ} (hlr : l ≤ r) (hJ : Icc l r ⊆ I)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (f f' : ι → ℝ → ℝ)
    (hf : ∀ j, ContinuousOn (f j) (Icc l r))
    (hfD : ∀ j z, z ∈ Icc l r → HasDerivAt (f j) (f' j z) z)
    (hfC : ∀ j, ContinuousOn (f' j) (Icc l r))
    (hl : ∀ j, f j l = 0) (hr : ∀ j, f j r = 0) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t > (0 : ℝ), ∀ w : ι → ℝ, (∀ i, w i ∈ insert wall I) →
      ‖Q₀ (Measure.pi (fun _ : ι => volume.restrict (Icc l r))) rank
        (fun z => ∏ j, f j (z j)) t w‖ ≤ N := by
  obtain ⟨M,_,hM⟩ := exists_absorbingLeftProductBlockEntry_uniform_bound
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd hlr hJ rank
    f f' hf hfD hfC hl hr
  obtain ⟨N,hN,hbound⟩ := exists_det_norm_bound_of_entry_norm_le ι M
  refine ⟨N,hN,fun t ht w hw => ?_⟩
  rw [absorbingLeftProductBlockTest_eq_det X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v
    huv hEnd hJ ht rank w hw f hf]
  apply hbound
  exact fun i j => hM t ht (w i) (hw i) i j

end InterlacingDiffusions.Stochastic.ScalarStartLaw
