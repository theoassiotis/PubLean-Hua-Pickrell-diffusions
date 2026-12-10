module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularScalarInitialTests
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularBlockFormula

/-! Exact product tests and a time-uniform envelope for the reversed
finite block, with both reflected physical lower walls included. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option Elab.async false
open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology Interval BigOperators
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
  (hlu : l < u) (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u) {k : ℝ} (hk : 0 < k)

local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "Pos" => Ioi (0 : ℝ)
local notation "mid" => ((l+u)/2)
local notation "m" => scalarSpeedDensity E.diffusion E.drift mid 1
local notation "pA" => closedActualDualDensity G hNull hc hk
local notation "pD" => F.reflectedLebesgueDensity hlu hNull L hb R
local notation "C" => F.reverseAbsorbedCEntry hlu hNull L hb R
local notation "B₀" => F.reverseAbsorbedCDFTestRow hlu
local notation "κ" => F.ambientReflectedTimeKernel hlu hNull L hb

variable {nx ny : ℕ}
local notation "ι" => Fin nx ⊕ Fin ny

/-- A single exact ambient row entry, with the terminal cumulative
represented on the interior by its original absorbed law. -/
def reverseAbsorbedBlockEntry (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (i j : ι) (t x z : ℝ) : ℝ :=
  match i,j with
  | .inl _,.inl _ => pA t x z
  | .inl i,.inr j => m z * (B₀ t.toNNReal x z-rank i j)
  | .inr _,.inl _ => C t x z
  | .inr _,.inr _ => pD t.toNNReal x z

local notation "entry" => F.reverseAbsorbedBlockEntry hlu hNull L hb R G hc hk
local notation "Q₀" => F.reverseAbsorbedProductBlockTest hlu hNull L hb R G hc hk

/-- Every terminal column is continuous on the physical interior,
including when a reflected lower start lies at a wall. -/
theorem reverseAbsorbedBlockEntry_continuousOn_terminal
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (i j : ι)
    {t x : ℝ} (ht : 0 < t) (hx : x ∈ J) :
    ContinuousOn (entry rank i j t x) I := by
  have hA : ContinuousOn (pA t x) I := by
    by_cases hxI : x ∈ I
    · have h := actualLifetimeRegularDensity_continuousOn_terminal G
        (dualInteriorRegular (E := E)) hNull hc hk (Real.toNNReal_pos.mpr ht) ⟨x,hxI⟩
      exact h.congr (fun z _ => closedActualDualDensity_eq_of_start_mem G hNull hc hk hxI t z)
    · have h : ContinuousOn (fun _ : ℝ => (0 : ℝ)) I := continuousOn_const
      exact h.congr (fun z _ => closedActualDualDensity_eq_zero_of_start_notMem G hNull hc hk hxI t z)
  have hB := F.reverseAbsorbedCDFTestRow_continuousOn_terminal hlu hNull L hb
    (Real.toNNReal_pos.mpr ht) x
  let e (z : ℝ) : ℝ × ℝ × ℝ := (t,x,z)
  have he : Continuous e := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hMap : MapsTo e I (Pos ×ˢ (J ×ˢ I)) := fun z hz => ⟨ht,hx,hz⟩
  have hC₀ := F.reverseAbsorbedCEntry_continuousOn hlu hNull L hb R
  have hC : ContinuousOn (C t x) I := hC₀.comp (f := e) he.continuousOn hMap
  have hM : ContinuousOn m I :=
    (E.regular.speedDensity_continuousOn (mem_univ mid) one_pos).mono (subset_univ I)
  cases i <;> cases j
  · exact hA
  · exact hM.mul (hB.sub continuousOn_const)
  · exact hC
  · exact F.reflectedLebesgueDensity_continuousOn_terminal hlu hNull L hb R (Real.toNNReal_pos.mpr ht) x

/-- Integrating the actual signed block against a compact product test
is exactly the determinant of its tested scalar columns. -/
theorem reverseAbsorbedProductBlockTest_eq_det
    {r s t : ℝ} (hK : Icc r s ⊆ I) (ht : 0 < t)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (w : ι → ℝ) (hw : ∀ i, w i ∈ J)
    (f : ι → ℝ → ℝ) (hf : ∀ j, ContinuousOn (f j) (Icc r s)) :
    Q₀ (Measure.pi (fun _ : ι => volume.restrict (Icc r s))) rank
      (fun z => ∏ j, f j (z j)) t w =
        (Matrix.of fun i j => ∫ z in Icc r s, f j z * entry rank i j t (w i) z).det := by
  have hAE : ∀ᵐ z ∂Measure.pi (fun _ : ι => volume.restrict (Icc r s)), ∀ i, z i ∈ I := by
    apply ae_all_iff.mpr
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : ι => volume.restrict (Icc r s)) (i := i))
      ((ae_restrict_mem measurableSet_Icc).mono fun z hz => hK hz)
  have hMat (z : ι → ℝ) (hz : ∀ i, z i ∈ I) :
      F.reverseAbsorbedBlockDensity hlu hNull L hb R G hc hk rank t w z =
        (Matrix.of fun i j => entry rank i j t (w i) (z j)).det := by
    rw [reverseAbsorbedBlockDensity,dite_eq_left hz]
    congr 1
    funext i j
    cases i <;> cases j <;>
      simp only [reverseAbsorbedBlockMatrix,Matrix.of_apply,reverseAbsorbedBlockEntry,
        reverseAbsorbedCDFTestRow,dite_eq_left (hz _)]
  unfold reverseAbsorbedProductBlockTest
  calc
    _ = ∫ z : ι → ℝ, (∏ j, f j (z j)) *
        (Matrix.of fun i j => entry rank i j t (w i) (z j)).det ∂
          Measure.pi (fun _ : ι => volume.restrict (Icc r s)) := by
      apply integral_congr_ae
      filter_upwards [hAE] with z hz
      rw [hMat z hz]
    _ = _ := integral_productTest_det_columns_pi (fun _ => volume.restrict (Icc r s)) f
      (fun i j z => entry rank i j t (w i) z)
      (fun i j => ((hf j).mul ((F.reverseAbsorbedBlockEntry_continuousOn_terminal
        hlu hNull L hb R G hc hk rank i j ht (hw i)).mono hK)).integrableOn_compact isCompact_Icc)

include F hlu hb R in
/-- The actual A density has uniformly subprobability mass on each
compact terminal interval, including its zero physical start traces. -/
theorem reverseAbsorbedA_absMass_le_one
    {r s t x : ℝ} (hK : Icc r s ⊆ I) (ht : 0 < t) (hx : x ∈ J) :
    IntegrableOn (pA t x) (Icc r s) volume ∧ (∫ z in Icc r s, |pA t x z|) ≤ 1 := by
  have hCont := F.reverseAbsorbedBlockEntry_continuousOn_terminal hlu hNull L hb R G hc hk
    (0 : Matrix (Fin 1) (Fin 1) ℝ) (.inl 0) (.inl 0) ht hx
  refine ⟨(hCont.mono hK).integrableOn_compact isCompact_Icc,?_⟩
  by_cases hxI : x ∈ I
  · have hEq : (∫ z in Icc r s, |pA t x z|) =
        ∫ z in Icc r s, (1 : ℝ) * actualLifetimeRegularDensity G
          (dualInteriorRegular (E := E)) hNull hc hk t.toNNReal x z := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        dsimp only
        rw [closedActualDualDensity_eq_of_start_mem G hNull hc hk hxI]
        change |actualLifetimeRegularDensity G (dualInteriorRegular (E := E)) hNull hc hk t.toNNReal x z| = _
        rw [abs_of_nonneg ((actualLifetimeRegularDensity_properties G (dualInteriorRegular (E := E))
            hNull hc hk (Real.toNNReal_pos.mpr ht)).2.1 ⟨x,hxI⟩ z),one_mul]
    rw [hEq,reverseAbsorbedA_setIntegral_eq hNull G hc hk (Real.toNNReal_pos.mpr ht) ⟨x,hxI⟩ hK,
      setIntegral_const,smul_eq_mul,mul_one]
    have hLe := (measure_mono (μ := G.kernel (dualInteriorRegular (E := E)) (⟨x,hxI⟩,t.toNNReal))
      (subset_univ (Icc r s))).trans (G.kernel_mass_le_one (dualInteriorRegular (E := E)) _)
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hLe).trans_eq ENNReal.toReal_one
  · have he : (fun z => |pA t x z|) = fun _ => (0 : ℝ) := by
      funext z
      rw [closedActualDualDensity_eq_zero_of_start_notMem G hNull hc hk hxI,abs_zero]
    rw [he,integral_zero]
    exact zero_le_one

/-- The actual reflected D density has at most unit compact mass,
uniformly over the entire physical start carrier. -/
theorem reverseAbsorbedD_absMass_le_one
    {r s t x : ℝ} (hK : Icc r s ⊆ I) (ht : 0 < t) :
    IntegrableOn (pD t.toNNReal x) (Icc r s) volume ∧
      (∫ z in Icc r s, |pD t.toNNReal x z|) ≤ 1 := by
  have hCont := (F.reflectedLebesgueDensity_continuousOn_terminal hlu hNull L hb R
    (Real.toNNReal_pos.mpr ht) x).mono hK
  refine ⟨hCont.integrableOn_compact isCompact_Icc,?_⟩
  have hEq : (∫ z in Icc r s, |pD t.toNNReal x z|) = ∫ z in Icc r s, (1 : ℝ) * pD t.toNNReal x z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    rw [abs_of_nonneg (F.reflectedLebesgueDensity_nonneg hlu hNull L hb R
      (Real.toNNReal_pos.mpr ht) x (hK hz)),one_mul]
  rw [hEq,F.reverseAbsorbedD_setIntegral_eq hlu hNull L hb R (Real.toNNReal_pos.mpr ht) x hK,
    setIntegral_const,smul_eq_mul,mul_one]
  have hLe := (measure_mono (μ := κ t.toNNReal x) (subset_univ (Icc r s))).trans
    (F.ambientReflectedTimeKernel_mass_le_one hlu hNull L hb t.toNNReal x)
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hLe).trans_eq ENNReal.toReal_one

/-- Every actual full cumulative is in the unit interval, including its
constant absorbed start traces at both physical walls. -/
theorem reverseAbsorbedCDFTestRow_mem_unit_of_start_mem
    (t : ℝ≥0) {x : ℝ} (hx : x ∈ J) (z : I) : B₀ t x z.val ∈ Icc (0 : ℝ) 1 := by
  by_cases hxI : x ∈ I
  · exact F.reverseAbsorbedCDFTestRow_mem_unit hlu t ⟨x,hxI⟩ z
  · simp only [reverseAbsorbedCDFTestRow,dite_eq_left z.property,projIcc_of_mem hlu.le hx,
      reverseAbsorbedRealCDF,dite_eq_right hxI]
    split_ifs <;> norm_num

/-- Smooth compact product tests have one bound for all positive times
and all closed physical starts. The C bound uses its actual terminal
primitive and the reflected D subprobability mass. -/
theorem exists_reverseAbsorbedProductBlockTest_uniform_bound
    {r s : ℝ} (hrs : r ≤ s) (hK : Icc r s ⊆ I)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (f f' : ι → ℝ → ℝ)
    (hf : ∀ j, ContinuousOn (f j) (Icc r s))
    (hfD : ∀ j z, z ∈ Icc r s → HasDerivAt (f j) (f' j z) z)
    (hfC : ∀ j, ContinuousOn (f' j) (Icc r s))
    (hr : ∀ j, f j r = 0) (hs : ∀ j, f j s = 0) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t > (0 : ℝ), ∀ w : ι → ℝ, (∀ i, w i ∈ J) →
      ‖Q₀ (Measure.pi (fun _ : ι => volume.restrict (Icc r s))) rank
        (fun z => ∏ j, f j (z j)) t w‖ ≤ N := by
  have hmC : ContinuousOn m (Icc r s) :=
    (E.regular.speedDensity_continuousOn (mem_univ mid) one_pos).mono (subset_univ _)
  have hM (i j : ι) : ∃ M : ℝ, ∀ t > (0 : ℝ), ∀ x ∈ J,
      ‖∫ z in Icc r s, f j z * entry rank i j t x z‖ ≤ M := by
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf (.inl j))
        refine ⟨max M 0,fun t ht x hx => ?_⟩
        have hD := F.reverseAbsorbedA_absMass_le_one hlu hNull L hb R G hc hk hK ht hx
        have h := norm_setIntegral_mul_le_mul_absMass (M := max M 0)
          (f (.inl j)) (pA t x) (fun z hz => (hM z hz).trans (le_max_left _ _)) hD.1
        exact h.trans (by simpa using mul_le_mul_of_nonneg_left hD.2 (le_max_right M 0))
      | inr j =>
        obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hf (.inr j)).mul hmC)
        let B := max M 0 * (1 + ‖rank i j‖)
        refine ⟨∫ _ in Icc r s, B,fun t ht x hx => ?_⟩
        apply norm_integral_le_of_norm_le (integrable_const B)
        filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
        change ‖f (.inr j) z * (m z * (B₀ t.toNNReal x z-rank i j))‖ ≤ B
        have hCDF := F.reverseAbsorbedCDFTestRow_mem_unit_of_start_mem hlu t.toNNReal hx ⟨z,hK hz⟩
        have hNorm : ‖B₀ t.toNNReal x z‖ ≤ 1 := by
          simpa only [Real.norm_eq_abs,abs_of_nonneg hCDF.1] using hCDF.2
        rw [← mul_assoc,norm_mul]
        exact mul_le_mul ((hM z hz).trans (le_max_left _ _))
          ((norm_sub_le _ _).trans (add_le_add hNorm le_rfl)) (norm_nonneg _) (le_max_right _ _)
    | inr i =>
      cases j with
      | inl j =>
        have hC : ContinuousOn (fun z => f' (.inl j) z / m z) (Icc r s) :=
          (hfC _).div hmC (fun z _ => (E.regular.speedDensity_pos (c := mid) one_pos (mem_univ z)).ne')
        obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hC
        refine ⟨max M 0,fun t ht x hx => ?_⟩
        change ‖∫ z in Icc r s, f (.inl j) z * C t x z‖ ≤ _
        rw [F.reverseAbsorbedC_setIntegral_eq hlu hNull L hb R hrs hK ht hx _ _ (hfD _) (hfC _) (hr _) (hs _),norm_neg]
        have hD := F.reverseAbsorbedD_absMass_le_one hlu hNull L hb R hK ht (x := x)
        have h := norm_setIntegral_mul_le_mul_absMass (M := max M 0)
          (fun z => f' (.inl j) z / m z) (pD t.toNNReal x)
          (fun z hz => (hM z hz).trans (le_max_left _ _)) hD.1
        exact h.trans (by simpa using mul_le_mul_of_nonneg_left hD.2 (le_max_right M 0))
      | inr j =>
        obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf (.inr j))
        refine ⟨max M 0,fun t ht x hx => ?_⟩
        have hD := F.reverseAbsorbedD_absMass_le_one hlu hNull L hb R hK ht (x := x)
        have h := norm_setIntegral_mul_le_mul_absMass (M := max M 0)
          (f (.inr j)) (pD t.toNNReal x) (fun z hz => (hM z hz).trans (le_max_left _ _)) hD.1
        exact h.trans (by simpa using mul_le_mul_of_nonneg_left hD.2 (le_max_right M 0))
  choose M hM using hM
  let K := Finset.univ.sup (fun ij : ι × ι => (M ij.1 ij.2).toNNReal)
  obtain ⟨N,hN,hbound⟩ := exists_det_norm_bound_of_entry_norm_le ι (K : ℝ)
  refine ⟨N,hN,fun t ht w hw => ?_⟩
  rw [F.reverseAbsorbedProductBlockTest_eq_det hlu hNull L hb R G hc hk hK ht rank w hw f hf]
  apply hbound
  intro i j
  exact ((hM i j t ht (w i) (hw i)).trans (Real.le_coe_toNNReal _)).trans
    (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun ij : ι × ι => (M ij.1 ij.2).toNNReal)
      (Finset.mem_univ (i,j))))

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
