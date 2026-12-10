module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedNormalizedKernel
public import InterlacingDiffusions.Analysis.ConfluentWronskianLimit
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedFirstLowerFibre

/-! Rectangular differences of determinant normalizers. The differences
are finite signed sums over the actual box vertices; the associated
measure identities concern ordinary finite-dimensional Lebesgue density. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter MeasureTheory Matrix
open scoped BigOperators ENNReal NNReal Topology

namespace InterlacingDiffusions

/-- Choose the upper bound in the selected coordinates and the lower
bound in the other coordinates. -/
def rectangularVertex {n : ℕ} (a b : Fin n → ℝ) (s : Finset (Fin n)) : Fin n → ℝ :=
  fun j => if j ∈ s then b j else a j

/-- The usual inclusion-exclusion sign, with one minus sign for each
lower endpoint chosen. -/
def rectangularVertexSign {n : ℕ} (s : Finset (Fin n)) : ℝ :=
  ∏ j, if j ∈ s then (1 : ℝ) else -1

/-- The actual mixed rectangular difference of a scalar function. -/
def rectangularDifference {n : ℕ} (H : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) : ℝ :=
  ∑ s : Finset (Fin n), rectangularVertexSign s * H (rectangularVertex a b s)

/-- Column multilinearity turns the rectangular difference of an
evaluation determinant into the determinant of the scalar differences. -/
theorem rectangularDifference_evaluationDeterminant {n : ℕ}
    (g : Fin n → ℝ → ℝ) (a b : Fin n → ℝ) :
    rectangularDifference (evaluationDeterminant g) a b =
      (Matrix.of fun i j => g i (b j)-g i (a j)).det := by
  classical
  let U : Matrix (Fin n) (Fin n) ℝ := fun j i => g i (b j)
  let V : Matrix (Fin n) (Fin n) ℝ := fun j i => -g i (a j)
  have hAdd := (Matrix.detRowAlternating : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ).map_add_univ U V
  change (U+V).det = ∑ s : Finset (Fin n), Matrix.det (s.piecewise U V) at hAdd
  have hTerm (s : Finset (Fin n)) :
      Matrix.det (s.piecewise U V) = rectangularVertexSign s * evaluationDeterminant g (rectangularVertex a b s) := by
    have he : s.piecewise U V = Matrix.of (fun j i =>
        (if j ∈ s then (1 : ℝ) else -1)*g i (rectangularVertex a b s j)) := by
      ext j i
      by_cases hj : j ∈ s <;> simp [U,V,Finset.piecewise,rectangularVertex,hj]
    rw [he,Matrix.det_mul_column]
    rfl
  simp_rw [hTerm] at hAdd
  unfold rectangularDifference
  rw [← hAdd,← Matrix.det_transpose]
  congr 1

/-- Genuine coordinatewise half-open box, not an order interval on the
function space. -/
def coordinateBoxIoc {n : ℕ} (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun i => Ioc (a i) (b i))

theorem measurableSet_coordinateBoxIoc {n : ℕ} (a b : Fin n → ℝ) :
    MeasurableSet (coordinateBoxIoc a b) :=
  MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioc)

theorem rectangularVertex_strictMono {n : ℕ} (a b : Fin n → ℝ)
    (hab : ∀ i, a i ≤ b i) (hsep : ∀ ⦃i j⦄, i<j → b i<a j) (s : Finset (Fin n)) :
    StrictMono (rectangularVertex a b s) := by
  intro i j hij
  have hi : rectangularVertex a b s i ≤ b i := by simp only [rectangularVertex]; split <;> simp_all
  have hj : a j ≤ rectangularVertex a b s j := by simp only [rectangularVertex]; split <;> simp_all
  exact hi.trans_lt ((hsep hij).trans_le hj)

set_option backward.isDefEq.respectTransparency true in
/-- The mixed threshold determinant is the literal ordered coordinate box. -/
theorem rectangularDifference_thresholdDet {n : ℕ} (a b y : Fin n → ℝ)
    (hab : ∀ i, a i ≤ b i) (hsep : ∀ ⦃i j⦄, i<j → b i<a j) (hy : StrictMono y) :
    rectangularDifference (fun x => (cumulativeThresholdMatrix x y).det) a b =
      (coordinateBoxIoc a b).indicator (fun _ => (1 : ℝ)) y := by
  classical
  letI (i j : Fin n) : Decidable (y i ∈ Ioc (a j) (b j)) := Classical.propDecidable _
  let g (i : Fin n) (t : ℝ) : ℝ := if y i ≤ t then 1 else 0
  have hEval (x : Fin n → ℝ) : evaluationDeterminant g x=(cumulativeThresholdMatrix x y).det := by
    rw [← Matrix.det_transpose]
    rfl
  rw [← show evaluationDeterminant g = (fun x => (cumulativeThresholdMatrix x y).det) from funext hEval,
    rectangularDifference_evaluationDeterminant]
  have he : (Matrix.of fun i j => g i (b j)-g i (a j)) =
      Matrix.of (fun i j => if y i ∈ Ioc (a j) (b j) then (1 : ℝ) else 0) := by
    ext i j
    simp only [Matrix.of_apply,g,mem_Ioc]
    split_ifs <;> simp_all <;> linarith [hab j]
  rw [he]
  have hJ : ∀ ⦃i j : Fin n⦄, i<j → ∀ r∈Ioc (a i) (b i), ∀ t∈Ioc (a j) (b j), r<t := by
    intro i j hij r hr t ht
    exact hr.2.trans_lt ((hsep hij).trans ht.1)
  have hd := det_indicator_of_ordered_sets hy (fun j => Ioc (a j) (b j)) hJ
  have hi : (if ∀ j, y j ∈ Ioc (a j) (b j) then (1 : ℝ) else 0) =
      (coordinateBoxIoc a b).indicator (fun _ => (1 : ℝ)) y := by
    by_cases hm : y ∈ coordinateBoxIoc a b
    · rw [Set.indicator_of_mem hm]
      simp [coordinateBoxIoc,Set.mem_pi] at hm
      simp [hm]
    · rw [Set.indicator_of_notMem hm]
      simp [coordinateBoxIoc,Set.mem_pi] at hm
      simp [hm]
  exact hd.trans hi

/-- Density-weighted ordinary volume on the actual ordered interior carrier. -/
def equalWeightedChamberMeasure {n : ℕ} (I : Set ℝ) (w : (Fin n → ℝ) → ℝ≥0∞) : Measure (Fin n → ℝ) :=
  ((volume : Measure (Fin n → ℝ)).restrict (interiorStrictChamber I n)).withDensity w

theorem equalWeightedChamberMeasure_absolutelyContinuous {n : ℕ} (I : Set ℝ)
    (w : (Fin n → ℝ) → ℝ≥0∞) : equalWeightedChamberMeasure I w ≪ volume :=
  (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict

theorem ae_equalWeightedChamberMeasure_mem {n : ℕ} {I : Set ℝ} (hI : MeasurableSet I)
    (w : (Fin n → ℝ) → ℝ≥0∞) :
    ∀ᵐ y ∂equalWeightedChamberMeasure I w, y ∈ interiorStrictChamber I n :=
  (ae_restrict_mem ((measurableSet_strictChamber n).inter (measurableSet_scalarInteriorProduct hI n))).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

/-- The mixed difference of the actual finite fibre masses is exactly the
mass of the separated coordinate rectangle. No differentiability premise
or abstract integration operator is used. -/
theorem equalInitialFibre_measure_rectangularDifference {n : ℕ} {I : Set ℝ}
    (hI : MeasurableSet I) (μ : Measure (Fin (n+1) → ℝ)) (hac : μ ≪ volume)
    (hspace : ∀ᵐ y ∂μ, y ∈ interiorStrictChamber I (n+1))
    (a b : Fin (n+1) → ℝ) (hab : ∀ i, a i ≤ b i)
    (hsep : ∀ ⦃i j⦄, i<j → b i<a j)
    (hfinite : ∀ s : Finset (Fin (n+1)), μ (equalInitialFibre I (rectangularVertex a b s)) ≠ ∞) :
    rectangularDifference (fun x => μ.real (equalInitialFibre I x)) a b =
      μ.real (coordinateBoxIoc a b) := by
  classical
  have hNoTie (s : Finset (Fin (n+1))) :
      ∀ᵐ y ∂μ, ∀ i j, y i ≠ rectangularVertex a b s j := by
    apply hac.ae_le
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    rw [volume_pi]
    exact Measure.ae_eval_ne (fun _ : Fin (n+1) => (volume : Measure ℝ)) i _
  have hThreshold (s : Finset (Fin (n+1))) :
      (fun y => (cumulativeThresholdMatrix (rectangularVertex a b s) y).det) =ᵐ[μ]
        (equalInitialFibre I (rectangularVertex a b s)).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hspace,hNoTie s] with y hy hne
    rw [det_cumulativeThresholdMatrix_of_ne (rectangularVertex_strictMono a b hab hsep s).monotone hy.1 hne]
    by_cases he : equalInterlaces (rectangularVertex a b s) y
    · rw [ite_eq_left he,Set.indicator_of_mem (show y ∈ equalInitialFibre I (rectangularVertex a b s) from ⟨he,hy.2⟩)]
    · rw [ite_eq_right he,Set.indicator_of_notMem (show y ∉ equalInitialFibre I (rectangularVertex a b s) from fun h => he h.1)]
  have hInd (s : Finset (Fin (n+1))) :
      Integrable ((equalInitialFibre I (rectangularVertex a b s)).indicator (fun _ => (1 : ℝ))) μ :=
    (integrableOn_const (hfinite s)).integrable_indicator (measurableSet_equalInitialFibre hI _)
  have hPoint : (coordinateBoxIoc a b).indicator (fun _ => (1 : ℝ)) =ᵐ[μ]
      (fun y => ∑ s : Finset (Fin (n+1)), rectangularVertexSign s *
        (equalInitialFibre I (rectangularVertex a b s)).indicator (fun _ => (1 : ℝ)) y) := by
    filter_upwards [hspace,ae_all_iff.mpr hThreshold] with y hy he
    rw [← rectangularDifference_thresholdDet a b y hab hsep hy.1]
    unfold rectangularDifference
    exact Finset.sum_congr rfl fun s _ => congrArg (fun r => rectangularVertexSign s*r) (he s)
  have hIntegral := integral_congr_ae hPoint
  rw [integral_indicator_const (1 : ℝ) (measurableSet_coordinateBoxIoc a b),smul_eq_mul,mul_one,
    integral_finsetSum _ (fun s _ => (hInd s).const_mul (rectangularVertexSign s))] at hIntegral
  simp_rw [integral_const_mul,integral_indicator_const (1 : ℝ) (measurableSet_equalInitialFibre hI _),
    smul_eq_mul,mul_one] at hIntegral
  exact hIntegral.symm

/-- Applying the genuine normalizer identity H=det(g) yields the exact
weighted box mass as the determinant of scalar increments. -/
theorem equalInitialFibre_measure_box_eq_det_increments {n : ℕ} {I : Set ℝ}
    (hI : MeasurableSet I) (μ : Measure (Fin (n+1) → ℝ)) (hac : μ ≪ volume)
    (hspace : ∀ᵐ y ∂μ, y ∈ interiorStrictChamber I (n+1))
    (g : Fin (n+1) → ℝ → ℝ) (a b : Fin (n+1) → ℝ)
    (hab : ∀ i, a i ≤ b i) (hsep : ∀ ⦃i j⦄, i<j → b i<a j)
    (hfinite : ∀ s : Finset (Fin (n+1)), μ (equalInitialFibre I (rectangularVertex a b s)) ≠ ∞)
    (hDet : ∀ s : Finset (Fin (n+1)), μ.real (equalInitialFibre I (rectangularVertex a b s)) =
      evaluationDeterminant g (rectangularVertex a b s)) :
    μ.real (coordinateBoxIoc a b) = (Matrix.of fun i j => g i (b j)-g i (a j)).det := by
  rw [← equalInitialFibre_measure_rectangularDifference hI μ hac hspace a b hab hsep hfinite]
  unfold rectangularDifference
  simp_rw [hDet]
  exact rectangularDifference_evaluationDeterminant g a b

/-- Restricting to ordered interior rows does not alter any genuine
source fibre integral: unordered boundary rows have Lebesgue measure zero. -/
theorem equalWeightedChamberMeasure_fibre {n : ℕ} {I : Set ℝ} (hI : MeasurableSet I)
    (w : (Fin n → ℝ) → ℝ≥0∞) (x : Fin n → ℝ) :
    equalWeightedChamberMeasure I w (equalInitialFibre I x) =
      ∫⁻ y in equalInitialFibre I x, w y := by
  have hF := measurableSet_equalInitialFibre hI x
  have hAE := ae_mem_equalInitialFibre_interiorStrictChamber hI x
  have hImp : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)), y∈equalInitialFibre I x →
      y∈interiorStrictChamber I n := (ae_restrict_iff' hF).mp hAE
  have hEq : equalInitialFibre I x ∩ interiorStrictChamber I n =ᵐ[(volume : Measure (Fin n → ℝ))]
      equalInitialFibre I x := hImp.mono fun y hy => propext ⟨fun h => h.1,fun h => ⟨h,hy h⟩⟩
  unfold equalWeightedChamberMeasure
  rw [withDensity_apply _ hF,Measure.restrict_restrict hF,Measure.restrict_congr_set hEq]

/-- The actual finite mixed normalizer is the family of fibre masses of
one genuine absolutely continuous ordered lower-row measure. -/
theorem exists_equalFiniteMixedNormalizer_measure {a b : ℝ → ℝ} {l u : ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) {n : ℕ}
    (h : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞) (hh : Measurable h) :
    ∃ μ : Measure (Fin (n+1) → ℝ), μ ≪ volume ∧
      (∀ᵐ y ∂μ, y ∈ interiorStrictChamber (Ioo l u) (n+1)) ∧
      ∀ x : interiorStrictChamber (Ioo l u) (n+1), μ (equalInitialFibre (Ioo l u) x.val) =
        Stochastic.ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x := by
  obtain ⟨hbar,hbarM,hAgree,hNorm⟩ :=
    Stochastic.ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer_eq_lintegral R h hh
  let w (y : Fin (n+1) → ℝ) : ℝ≥0∞ :=
    (∏ i, Stochastic.ScalarStartLaw.actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 (y i))*hbar y
  refine ⟨equalWeightedChamberMeasure (Ioo l u) w,
    equalWeightedChamberMeasure_absolutelyContinuous _ _,ae_equalWeightedChamberMeasure_mem measurableSet_Ioo w,?_⟩
  intro x
  rw [equalWeightedChamberMeasure_fibre measurableSet_Ioo]
  exact (hNorm x).symm

/-- The rectangle mass in the identity is genuinely finite, not the
zero assigned by `toReal` to an infinite measure. -/
theorem equalInitialFibre_measure_box_ne_top {n : ℕ} {I : Set ℝ}
    (μ : Measure (Fin (n+1) → ℝ))
    (hspace : ∀ᵐ y ∂μ, y ∈ interiorStrictChamber I (n+1))
    (a b : Fin (n+1) → ℝ) (hsep : ∀ ⦃i j⦄, i<j → b i<a j)
    (hfinite : μ (equalInitialFibre I b) ≠ ∞) : μ (coordinateBoxIoc a b) ≠ ∞ := by
  apply ne_top_of_le_ne_top hfinite
  apply measure_mono_ae
  filter_upwards [hspace] with y hy hbox
  have hb : ∀ i, y i ∈ Ioc (a i) (b i) := fun i => hbox i (mem_univ i)
  refine ⟨⟨fun i => (hb i).2,?_⟩,hy.2⟩
  intro i j hij
  exact ((hsep (show i<j by change i.val<j.val; omega)).trans (hb j).1).le

/-- For the actual finite mixed source normalizer, its determinant
representation determines every separated interior rectangle mass.
The explicit positive finite normalizer is retained. -/
theorem exists_equalFiniteMixedNormalizer_box_measure {a b : ℝ → ℝ} {l u : ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) {n : ℕ}
    (h : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞) (hh : Measurable h)
    (hH : ∀ x : interiorStrictChamber (Ioo l u) (n+1),
      0 < Stochastic.ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x ∧
      Stochastic.ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x < ∞)
    (g : Fin (n+1) → ℝ → ℝ)
    (hDet : ∀ x : interiorStrictChamber (Ioo l u) (n+1), ENNReal.ofReal (evaluationDeterminant g x.val) =
      Stochastic.ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x) :
    ∃ μ : Measure (Fin (n+1) → ℝ), μ ≪ volume ∧
      (∀ᵐ y ∂μ, y ∈ interiorStrictChamber (Ioo l u) (n+1)) ∧
      (∀ x : interiorStrictChamber (Ioo l u) (n+1), μ (equalInitialFibre (Ioo l u) x.val) =
        Stochastic.ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x) ∧
      ∀ A B : Fin (n+1) → ℝ, (∀ i, A i ≤ B i) → (∀ ⦃i j⦄, i<j → B i<A j) →
        (∀ i, A i ∈ Ioo l u) → (∀ i, B i ∈ Ioo l u) →
        μ (coordinateBoxIoc A B) ≠ ∞ ∧
        μ.real (coordinateBoxIoc A B) = (Matrix.of fun i j => g i (B j)-g i (A j)).det := by
  obtain ⟨μ,hac,hspace,hMass⟩ := exists_equalFiniteMixedNormalizer_measure R h hh
  refine ⟨μ,hac,hspace,hMass,?_⟩
  intro A B hab hsep hA hB
  have hV (s : Finset (Fin (n+1))) : rectangularVertex A B s ∈ interiorStrictChamber (Ioo l u) (n+1) := by
    refine ⟨rectangularVertex_strictMono A B hab hsep s,?_⟩
    intro i
    simp only [rectangularVertex]
    split <;> simp_all
  have hFinite (s : Finset (Fin (n+1))) : μ (equalInitialFibre (Ioo l u) (rectangularVertex A B s)) ≠ ∞ := by
    rw [hMass ⟨_,hV s⟩]
    exact (hH ⟨_,hV s⟩).2.ne
  have hDB (s : Finset (Fin (n+1))) : μ.real (equalInitialFibre (Ioo l u) (rectangularVertex A B s)) =
      evaluationDeterminant g (rectangularVertex A B s) := by
    unfold Measure.real
    rw [hMass ⟨_,hV s⟩,← hDet ⟨_,hV s⟩]
    exact ENNReal.toReal_ofReal ((ENNReal.ofReal_pos.mp (by rw [hDet ⟨_,hV s⟩]; exact (hH ⟨_,hV s⟩).1)).le)
  refine ⟨?_,equalInitialFibre_measure_box_eq_det_increments measurableSet_Ioo μ hac hspace g A B hab hsep hFinite hDB⟩
  apply equalInitialFibre_measure_box_ne_top μ hspace A B hsep
  have hB' : B ∈ interiorStrictChamber (Ioo l u) (n+1) := by
    have he : rectangularVertex A B Finset.univ=B := by ext i; simp [rectangularVertex]
    exact he ▸ hV Finset.univ
  rw [hMass ⟨B,hB'⟩]
  exact (hH ⟨B,hB'⟩).2.ne

/-- The actual symmetric secant converges to the ordinary derivative. -/
theorem tendsto_symmetricDerivativeQuotient {f : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAt f d x) :
    Tendsto (fun r => (f (x+r)-f (x-r))/(2*r)) (𝓝[>] 0) (𝓝 d) := by
  have h0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hNeg : Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [neg_zero] using h0.neg,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact neg_ne_zero.mpr (ne_of_gt hr)
  have hp := hf.tendsto_slope_zero_right
  have hm := hf.tendsto_slope_zero.comp hNeg
  have ht := (hp.add hm).div_const 2
  have hEq : (fun r => (f (x+r)-f (x-r))/(2*r)) =ᶠ[𝓝[>] 0]
      (fun r => ((r⁻¹ • (f (x+r)-f x))+((-r)⁻¹ • (f (x+-r)-f x)))/2) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [smul_eq_mul]
    field_simp
    ring
  have hd : (d+d)/2=d := by ring
  rw [hd] at ht
  exact ht.congr' hEq.symm

/-- Normalized small-box determinant increments converge to the literal
determinant of the scalar derivatives, with no assumed density limit. -/
theorem tendsto_det_symmetricDerivativeQuotient {n : ℕ} (g : Fin n → ℝ → ℝ)
    (y : Fin n → ℝ) (d : Fin n → Fin n → ℝ)
    (hg : ∀ i j, HasDerivAt (g i) (d i j) (y j)) :
    Tendsto (fun r => (Matrix.of fun i j => (g i (y j+r)-g i (y j-r))/(2*r)).det)
      (𝓝[>] 0) (𝓝 (Matrix.of d).det) := by
  have hm : Tendsto (fun r => Matrix.of (fun i j => (g i (y j+r)-g i (y j-r))/(2*r)))
      (𝓝[>] 0) (𝓝 (Matrix.of d)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact tendsto_symmetricDerivativeQuotient (hg i j)
  exact continuous_id.matrix_det.continuousAt.tendsto.comp hm

/-- Actual small closed-ball mass ratios are the determinant of symmetric
secants whenever the corresponding genuine box-mass formula holds. -/
theorem real_closedBallRatio_eq_det_secants {n : ℕ} (μ : Measure (Fin n → ℝ))
    (hac : μ ≪ volume) (g : Fin n → ℝ → ℝ) (y : Fin n → ℝ) {r : ℝ} (hr : 0<r)
    (hMass : μ.real (coordinateBoxIoc (fun i => y i-r) (fun i => y i+r)) =
      (Matrix.of fun i j => g i (y j+r)-g i (y j-r)).det) :
    μ.real (Metric.closedBall y r)/(volume (Metric.closedBall y r)).toReal =
      (Matrix.of fun i j => (g i (y j+r)-g i (y j-r))/(2*r)).det := by
  have hBall : Metric.closedBall y r=Icc (fun i => y i-r) (fun i => y i+r) := by
    rw [closedBall_pi y hr.le]
    simp only [Real.closedBall_eq_Icc]
    exact Set.pi_univ_Icc _ _
  have hSets : coordinateBoxIoc (fun i => y i-r) (fun i => y i+r) =ᵐ[(volume : Measure (Fin n → ℝ))]
      Icc (fun i => y i-r) (fun i => y i+r) := by
    unfold coordinateBoxIoc
    rw [volume_pi]
    exact Measure.univ_pi_Ioc_ae_eq_Icc
  have hm : μ.real (Metric.closedBall y r) = μ.real (coordinateBoxIoc (fun i => y i-r) (fun i => y i+r)) := by
    rw [hBall]
    exact congrArg ENNReal.toReal (measure_congr (hac.ae_le hSets)).symm
  have hv : (volume (Metric.closedBall y r)).toReal=(2*r)^n := by
    rw [hBall,Real.volume_Icc_pi_toReal (fun i => by linarith)]
    simp only [show ∀ i : Fin n, (y i+r)-(y i-r)=2*r from fun _ => by ring]
    simp
  have hMat : (Matrix.of fun i j => (g i (y j+r)-g i (y j-r))/(2*r)) =
      (2*r)⁻¹ • (Matrix.of fun i j => g i (y j+r)-g i (y j-r)) := by
    ext i j
    simp [div_eq_mul_inv,mul_comm]
  rw [hm,hMass,hv,hMat,Matrix.det_smul]
  simp only [Fintype.card_fin,div_eq_mul_inv,inv_pow]
  ring

/-- Genuine absolutely continuous finite measure, locally given by the
box mass formula, has the expected local derivative determinant density. -/
theorem ae_rnDeriv_eq_det_deriv_of_box_formula {n : ℕ}
    (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] (hac : μ ≪ volume)
    (g : Fin n → ℝ → ℝ) (U : Set (Fin n → ℝ))
    (hg : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)), y∈U → ∀ i j, DifferentiableAt ℝ (g i) (y j))
    (hBox : ∀ y∈U, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      μ.real (coordinateBoxIoc (fun i => y i-r) (fun i => y i+r)) =
        (Matrix.of fun i j => g i (y j+r)-g i (y j-r)).det) :
    ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)), y∈U →
      (μ.rnDeriv volume y).toReal=(Matrix.of fun i j => deriv (g i) (y j)).det := by
  have hDiff := Besicovitch.ae_tendsto_rnDeriv μ (volume : Measure (Fin n → ℝ))
  filter_upwards [hDiff,Measure.rnDeriv_lt_top μ (volume : Measure (Fin n → ℝ)),hg] with y hy hfin hgy hU
  have hReal := (ENNReal.continuousAt_toReal hfin.ne).tendsto.comp hy
  simp only [Function.comp_def,ENNReal.toReal_div] at hReal
  have hLim := tendsto_det_symmetricDerivativeQuotient g y
    (fun i j => deriv (g i) (y j)) (fun i j => (hgy hU i j).hasDerivAt)
  have hEq : (fun r => μ.real (Metric.closedBall y r)/(volume (Metric.closedBall y r)).toReal) =ᶠ[𝓝[>] 0]
      (fun r => (Matrix.of fun i j => (g i (y j+r)-g i (y j-r))/(2*r)).det) := by
    filter_upwards [hBox y hU,self_mem_nhdsWithin] with r hm hr
    exact real_closedBallRatio_eq_det_secants μ hac g y hr hm
  exact tendsto_nhds_unique hReal (hLim.congr' hEq.symm)

/-- Open coordinate box used for the local density statement. -/
def coordinateBoxIoo {n : ℕ} (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun i => Ioo (a i) (b i))

theorem isOpen_coordinateBoxIoo {n : ℕ} (a b : Fin n → ℝ) : IsOpen (coordinateBoxIoo a b) :=
  isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)

/-- Finite localization of the actual box-mass identity gives the actual
Radon--Nikodym density on the interior of the box. -/
theorem ae_restrict_box_rnDeriv_eq_det_deriv {n : ℕ}
    (μ : Measure (Fin n → ℝ)) (hac : μ ≪ volume) (g : Fin n → ℝ → ℝ)
    (A B : Fin n → ℝ) (hFinite : μ (coordinateBoxIoc A B) ≠ ∞)
    (hg : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)), y∈coordinateBoxIoo A B →
      ∀ i j, DifferentiableAt ℝ (g i) (y j))
    (hMass : ∀ a b : Fin n → ℝ, a∈coordinateBoxIoo A B → b∈coordinateBoxIoo A B →
      (∀ i, a i≤b i) → μ.real (coordinateBoxIoc a b) =
        (Matrix.of fun i j => g i (b j)-g i (a j)).det) :
    ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)), y∈coordinateBoxIoo A B →
      ((μ.restrict (coordinateBoxIoc A B)).rnDeriv volume y).toReal =
        (Matrix.of fun i j => deriv (g i) (y j)).det := by
  let ρ := μ.restrict (coordinateBoxIoc A B)
  let _ : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr hFinite
  have hacρ : ρ ≪ volume := Measure.absolutelyContinuous_restrict.trans hac
  apply ae_rnDeriv_eq_det_deriv_of_box_formula ρ hacρ g (coordinateBoxIoo A B) hg
  intro y hy
  have h0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ha : Tendsto (fun r : ℝ => (fun i => y i-r)) (𝓝[>] 0) (𝓝 y) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [sub_zero] using (tendsto_const_nhds.sub h0 : Tendsto (fun r : ℝ => y i-r) _ _)
  have hb : Tendsto (fun r : ℝ => (fun i => y i+r)) (𝓝[>] 0) (𝓝 y) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [add_zero] using (tendsto_const_nhds.add h0 : Tendsto (fun r : ℝ => y i+r) _ _)
  filter_upwards [ha.eventually ((isOpen_coordinateBoxIoo A B).mem_nhds hy),
    hb.eventually ((isOpen_coordinateBoxIoo A B).mem_nhds hy),self_mem_nhdsWithin] with r har hbr hr
  have hsub : coordinateBoxIoc (fun i => y i-r) (fun i => y i+r) ⊆ coordinateBoxIoc A B := by
    intro z hz i hi
    exact ⟨(har i (mem_univ i)).1.trans (hz i hi).1,
      (hz i hi).2.trans (hbr i (mem_univ i)).2.le⟩
  have hEq : ρ.real (coordinateBoxIoc (fun i => y i-r) (fun i => y i+r)) =
      μ.real (coordinateBoxIoc (fun i => y i-r) (fun i => y i+r)) := by
    unfold ρ Measure.real
    rw [Measure.restrict_apply (measurableSet_coordinateBoxIoc _ _),inter_eq_left.mpr hsub]
  rw [hEq,hMass _ _ har hbr (fun i => by have hr' : 0<r := hr; linarith)]

/-- Source-facing local density identification. The density is the
Radon--Nikodym derivative of the actual speed-weighted lower-row measure,
not an independently postulated density. Only local scalar differentiability
is used in the density conclusion; the measure itself needs none. -/
theorem exists_equalFiniteMixedNormalizer_local_density {a b : ℝ → ℝ} {l u : ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) {n : ℕ}
    (h : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞) (hh : Measurable h)
    (hH : ∀ x : interiorStrictChamber (Ioo l u) (n+1),
      0 < Stochastic.ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x ∧
      Stochastic.ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x < ∞)
    (g : Fin (n+1) → ℝ → ℝ)
    (hDet : ∀ x : interiorStrictChamber (Ioo l u) (n+1), ENNReal.ofReal (evaluationDeterminant g x.val) =
      Stochastic.ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x) :
    ∃ μ : Measure (Fin (n+1) → ℝ), μ ≪ volume ∧
      (∀ᵐ y ∂μ, y ∈ interiorStrictChamber (Ioo l u) (n+1)) ∧
      (∀ x : interiorStrictChamber (Ioo l u) (n+1), μ (equalInitialFibre (Ioo l u) x.val) =
        Stochastic.ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x) ∧
      ∀ A B : Fin (n+1) → ℝ, (∀ i, A i≤B i) → (∀ ⦃i j⦄, i<j → B i<A j) →
        (∀ i, A i∈Ioo l u) → (∀ i, B i∈Ioo l u) →
        (∀ᵐ y ∂(volume : Measure (Fin (n+1) → ℝ)), y∈coordinateBoxIoo A B →
          ∀ i j, DifferentiableAt ℝ (g i) (y j)) →
        ∀ᵐ y ∂(volume : Measure (Fin (n+1) → ℝ)), y∈coordinateBoxIoo A B →
          ((μ.restrict (coordinateBoxIoc A B)).rnDeriv volume y).toReal =
            (Matrix.of fun i j => deriv (g i) (y j)).det := by
  obtain ⟨μ,hac,hspace,hFibres,hBoxes⟩ := exists_equalFiniteMixedNormalizer_box_measure R h hh hH g hDet
  refine ⟨μ,hac,hspace,hFibres,?_⟩
  intro A B hab hsep hA hB hg
  apply ae_restrict_box_rnDeriv_eq_det_deriv μ hac g A B (hBoxes A B hab hsep hA hB).1 hg
  intro A' B' ha hb hab'
  have haI (i) : A' i∈Ioo l u :=
    ⟨(hA i).1.trans (ha i (mem_univ i)).1,(ha i (mem_univ i)).2.trans (hB i).2⟩
  have hbI (i) : B' i∈Ioo l u :=
    ⟨(hA i).1.trans (hb i (mem_univ i)).1,(hb i (mem_univ i)).2.trans (hB i).2⟩
  have hs : ∀ ⦃i j⦄, i<j → B' i<A' j := by
    intro i j hij
    exact (hb i (mem_univ i)).2.trans ((hsep hij).trans (ha j (mem_univ j)).1)
  exact (hBoxes A' B' hab' hs haI hbI).2

theorem coordinateBoxIoc_subset_interiorStrictChamber {n : ℕ} {l u : ℝ}
    (A B : Fin n → ℝ) (hsep : ∀ ⦃i j⦄, i<j → B i<A j)
    (hA : ∀ i, A i∈Ioo l u) (hB : ∀ i, B i∈Ioo l u) :
    coordinateBoxIoc A B ⊆ interiorStrictChamber (Ioo l u) n := by
  intro y hy
  have hmem (i) : y i∈Ioc (A i) (B i) := hy i (mem_univ i)
  exact ⟨fun i j hij => (hmem i).2.trans_lt ((hsep hij).trans (hmem j).1),
    fun i => ⟨(hA i).1.trans (hmem i).1,(hmem i).2.trans_lt (hB i).2⟩⟩

/-- On a separated interior box the ordered weighted measure is exactly
its literal Lebesgue density, without an extra ordering restriction. -/
theorem equalWeightedChamberMeasure_box {n : ℕ} {l u : ℝ}
    (w : (Fin n → ℝ) → ℝ≥0∞) (A B : Fin n → ℝ)
    (hsep : ∀ ⦃i j⦄, i<j → B i<A j)
    (hA : ∀ i, A i∈Ioo l u) (hB : ∀ i, B i∈Ioo l u) :
    equalWeightedChamberMeasure (Ioo l u) w (coordinateBoxIoc A B)=
      ∫⁻ y in coordinateBoxIoc A B, w y := by
  unfold equalWeightedChamberMeasure
  rw [withDensity_apply _ (measurableSet_coordinateBoxIoc A B),
    Measure.restrict_restrict (measurableSet_coordinateBoxIoc A B),
    inter_eq_left.mpr (coordinateBoxIoc_subset_interiorStrictChamber A B hsep hA hB)]

/-- A positive actual lower weight gives strictly positive mass to every
nonempty separated interior coordinate box. -/
theorem equalWeightedChamberMeasure_box_pos {n : ℕ} {l u : ℝ}
    (w : (Fin n → ℝ) → ℝ≥0∞) (hw : Measurable w)
    (hpos : ∀ y∈interiorStrictChamber (Ioo l u) n, 0<w y)
    (A B : Fin n → ℝ) (hab : ∀ i, A i<B i)
    (hsep : ∀ ⦃i j⦄, i<j → B i<A j)
    (hA : ∀ i, A i∈Ioo l u) (hB : ∀ i, B i∈Ioo l u) :
    0<equalWeightedChamberMeasure (Ioo l u) w (coordinateBoxIoc A B) := by
  rw [equalWeightedChamberMeasure_box w A B hsep hA hB,setLIntegral_pos_iff hw]
  have he : Function.support w ∩ coordinateBoxIoc A B=coordinateBoxIoc A B := by
    apply inter_eq_right.mpr
    intro y hy
    exact (hpos y (coordinateBoxIoc_subset_interiorStrictChamber A B hsep hA hB hy)).ne'
  rw [he]
  unfold coordinateBoxIoc
  rw [Real.volume_pi_Ioc]
  apply pos_iff_ne_zero.mpr
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hab i))).ne'

/-- The local derivative determinant is the literal weighted Lebesgue
density, not merely an unspecified Radon--Nikodym representative. -/
theorem ae_equalWeightedChamberDensity_eq_det_deriv {n : ℕ} {l u : ℝ}
    (w : (Fin n → ℝ) → ℝ≥0∞) (hw : Measurable w) (g : Fin n → ℝ → ℝ)
    (A B : Fin n → ℝ) (hFinite : equalWeightedChamberMeasure (Ioo l u) w (coordinateBoxIoc A B) ≠ ∞)
    (hsep : ∀ ⦃i j⦄, i<j → B i<A j) (hA : ∀ i, A i∈Ioo l u) (hB : ∀ i, B i∈Ioo l u)
    (hg : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)), y∈coordinateBoxIoo A B →
      ∀ i j, DifferentiableAt ℝ (g i) (y j))
    (hMass : ∀ a b : Fin n → ℝ, a∈coordinateBoxIoo A B → b∈coordinateBoxIoo A B →
      (∀ i, a i≤b i) → (equalWeightedChamberMeasure (Ioo l u) w).real (coordinateBoxIoc a b) =
        (Matrix.of fun i j => g i (b j)-g i (a j)).det) :
    ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)), y∈coordinateBoxIoo A B →
      (w y).toReal=(Matrix.of fun i j => deriv (g i) (y j)).det := by
  let μ := equalWeightedChamberMeasure (Ioo l u) w
  have hd := ae_restrict_box_rnDeriv_eq_det_deriv μ
    (equalWeightedChamberMeasure_absolutelyContinuous _ _) g A B hFinite hg hMass
  have hEq : μ.restrict (coordinateBoxIoc A B)=
      volume.withDensity ((coordinateBoxIoc A B).indicator w) := by
    unfold μ equalWeightedChamberMeasure
    rw [restrict_withDensity (measurableSet_coordinateBoxIoc A B) w,
      Measure.restrict_restrict (measurableSet_coordinateBoxIoc A B),
      inter_eq_left.mpr (coordinateBoxIoc_subset_interiorStrictChamber A B hsep hA hB),
      withDensity_indicator (measurableSet_coordinateBoxIoc A B) w]
  have hRN := Measure.rnDeriv_withDensity (volume : Measure (Fin n → ℝ))
    (hw.indicator (measurableSet_coordinateBoxIoc A B))
  rw [← hEq] at hRN
  filter_upwards [hd,hRN] with y hdy hry hy
  have hyK : y∈coordinateBoxIoc A B := fun i hi => ⟨(hy i hi).1,(hy i hi).2.le⟩
  rw [Set.indicator_of_mem hyK] at hry
  exact (congrArg ENNReal.toReal hry).symm.trans (hdy hy)

/-- Literal source-density form of the result. A measurable extension of
h gives exactly the speed product times h, strictly positive on ordered
interior rows; wherever the scalar functions are a.e. differentiable this
actual density equals their derivative determinant almost everywhere. -/
theorem exists_equalFiniteMixed_literal_box_density {a b : ℝ → ℝ} {l u : ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l<u) {n : ℕ}
    (h : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞) (hh : Measurable h)
    (hpos : ∀ y, 0<h y)
    (hH : ∀ x : interiorStrictChamber (Ioo l u) (n+1),
      0 < Stochastic.ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x ∧
      Stochastic.ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x < ∞)
    (g : Fin (n+1) → ℝ → ℝ)
    (hDet : ∀ x : interiorStrictChamber (Ioo l u) (n+1), ENNReal.ofReal (evaluationDeterminant g x.val) =
      Stochastic.ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x) :
    ∃ hbar : (Fin (n+1) → ℝ) → ℝ≥0∞, Measurable hbar ∧ (∀ y, hbar y.val=h y) ∧
      let w (y : Fin (n+1) → ℝ) :=
        (∏ i, Stochastic.ScalarStartLaw.actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 (y i))*hbar y
      Measurable w ∧ (∀ y∈interiorStrictChamber (Ioo l u) (n+1), 0<w y) ∧
      ∀ A B : Fin (n+1) → ℝ, (∀ i, A i≤B i) → (∀ ⦃i j⦄, i<j → B i<A j) →
        (∀ i, A i∈Ioo l u) → (∀ i, B i∈Ioo l u) →
        equalWeightedChamberMeasure (Ioo l u) w (coordinateBoxIoc A B) ≠ ∞ ∧
        ((∀ i, A i<B i) → 0<equalWeightedChamberMeasure (Ioo l u) w (coordinateBoxIoc A B)) ∧
        ((∀ᵐ y ∂(volume : Measure (Fin (n+1) → ℝ)), y∈coordinateBoxIoo A B →
            ∀ i j, DifferentiableAt ℝ (g i) (y j)) →
          ∀ᵐ y ∂(volume : Measure (Fin (n+1) → ℝ)), y∈coordinateBoxIoo A B →
            (w y).toReal=(Matrix.of fun i j => deriv (g i) (y j)).det) := by
  obtain ⟨hbar,hbarM,hAgree,hNorm⟩ :=
    Stochastic.ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer_eq_lintegral R h hh
  refine ⟨hbar,hbarM,hAgree,?_⟩
  dsimp only
  let speed := Stochastic.ScalarStartLaw.actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1
  let w (y : Fin (n+1) → ℝ) := (∏ i, speed (y i))*hbar y
  have hspeedM : Measurable speed := Stochastic.ScalarStartLaw.measurable_actualPhysicalDualSpeed R
    (show (l+u)/2∈Ioo l u from ⟨by linarith,by linarith⟩) 1
  have hw : Measurable w := (Finset.measurable_fun_prod _ (fun i _ => hspeedM.comp (measurable_pi_apply i))).mul hbarM
  have hp : ∀ y∈interiorStrictChamber (Ioo l u) (n+1), 0<w y := by
    intro y hy
    apply pos_iff_ne_zero.mpr
    apply mul_ne_zero
    · apply Finset.prod_ne_zero_iff.mpr
      intro i _
      dsimp only [speed]
      rw [Stochastic.ScalarStartLaw.actualPhysicalDualSpeed,Set.indicator_of_mem (hy.2 i)]
      exact (ENNReal.ofReal_pos.mpr (scalarScaleDensity_pos a b ((l+u)/2) one_pos (y i))).ne'
    · rw [hAgree ⟨y,hy⟩]
      exact (hpos ⟨y,hy⟩).ne'
  let μ := equalWeightedChamberMeasure (Ioo l u) w
  have hac : μ ≪ volume := equalWeightedChamberMeasure_absolutelyContinuous _ _
  have hspace : ∀ᵐ y ∂μ, y∈interiorStrictChamber (Ioo l u) (n+1) :=
    ae_equalWeightedChamberMeasure_mem measurableSet_Ioo w
  have hFibres (x : interiorStrictChamber (Ioo l u) (n+1)) : μ (equalInitialFibre (Ioo l u) x.val)=
      Stochastic.ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x := by
    rw [equalWeightedChamberMeasure_fibre measurableSet_Ioo]
    exact (hNorm x).symm
  have hBoxes (A B : Fin (n+1) → ℝ) (hab : ∀ i, A i≤B i)
      (hsep : ∀ ⦃i j⦄, i<j → B i<A j) (hA : ∀ i, A i∈Ioo l u) (hB : ∀ i, B i∈Ioo l u) :
      μ (coordinateBoxIoc A B) ≠ ∞ ∧
      μ.real (coordinateBoxIoc A B)=(Matrix.of fun i j => g i (B j)-g i (A j)).det := by
    have hV (s : Finset (Fin (n+1))) : rectangularVertex A B s∈interiorStrictChamber (Ioo l u) (n+1) := by
      refine ⟨rectangularVertex_strictMono A B hab hsep s,?_⟩
      intro i
      simp only [rectangularVertex]
      split <;> simp_all
    have hFinite (s : Finset (Fin (n+1))) : μ (equalInitialFibre (Ioo l u) (rectangularVertex A B s)) ≠ ∞ := by
      rw [hFibres ⟨_,hV s⟩]
      exact (hH ⟨_,hV s⟩).2.ne
    have hDB (s : Finset (Fin (n+1))) : μ.real (equalInitialFibre (Ioo l u) (rectangularVertex A B s)) =
        evaluationDeterminant g (rectangularVertex A B s) := by
      unfold Measure.real
      rw [hFibres ⟨_,hV s⟩,← hDet ⟨_,hV s⟩]
      exact ENNReal.toReal_ofReal ((ENNReal.ofReal_pos.mp (by rw [hDet ⟨_,hV s⟩]; exact (hH ⟨_,hV s⟩).1)).le)
    refine ⟨?_,equalInitialFibre_measure_box_eq_det_increments measurableSet_Ioo μ hac hspace g A B hab hsep hFinite hDB⟩
    apply equalInitialFibre_measure_box_ne_top μ hspace A B hsep
    have hB' : B∈interiorStrictChamber (Ioo l u) (n+1) := by
      have he : rectangularVertex A B Finset.univ=B := by ext i; simp [rectangularVertex]
      exact he ▸ hV Finset.univ
    rw [hFibres ⟨B,hB'⟩]
    exact (hH ⟨B,hB'⟩).2.ne
  refine ⟨hw,hp,?_⟩
  intro A B hab hsep hA hB
  refine ⟨(hBoxes A B hab hsep hA hB).1,?_,?_⟩
  · intro hlt
    exact equalWeightedChamberMeasure_box_pos w hw hp A B hlt hsep hA hB
  · intro hg
    apply ae_equalWeightedChamberDensity_eq_det_deriv w hw g A B (hBoxes A B hab hsep hA hB).1 hsep hA hB hg
    intro A' B' ha hb hab'
    have haI (i) : A' i∈Ioo l u :=
      ⟨(hA i).1.trans (ha i (mem_univ i)).1,(ha i (mem_univ i)).2.trans (hB i).2⟩
    have hbI (i) : B' i∈Ioo l u :=
      ⟨(hA i).1.trans (hb i (mem_univ i)).1,(hb i (mem_univ i)).2.trans (hB i).2⟩
    have hs : ∀ ⦃i j⦄, i<j → B' i<A' j := by
      intro i j hij
      exact (hb i (mem_univ i)).2.trans ((hsep hij).trans (ha j (mem_univ j)).1)
    exact (hBoxes A' B' hab' hs haI hbI).2

/-- The positive source weight makes every nonempty separated interior
box have positive finite actual mass, with the exact scalar-increment
determinant. This exposes the same actual normalizer measure for anchor
arguments, without requiring scalar derivatives. -/
theorem exists_equalFiniteMixedNormalizer_positive_box_measure {a b : ℝ → ℝ} {l u : ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l<u) {n : ℕ}
    (h : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞) (hh : Measurable h)
    (hpos : ∀ y, 0<h y)
    (hH : ∀ x : interiorStrictChamber (Ioo l u) (n+1),
      0 < Stochastic.ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x ∧
      Stochastic.ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x < ∞)
    (g : Fin (n+1) → ℝ → ℝ)
    (hDet : ∀ x : interiorStrictChamber (Ioo l u) (n+1), ENNReal.ofReal (evaluationDeterminant g x.val) =
      Stochastic.ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x) :
    ∃ μ : Measure (Fin (n+1) → ℝ), μ ≪ volume ∧
      (∀ᵐ y ∂μ, y∈interiorStrictChamber (Ioo l u) (n+1)) ∧
      (∀ x : interiorStrictChamber (Ioo l u) (n+1), μ (equalInitialFibre (Ioo l u) x.val) =
        Stochastic.ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x) ∧
      ∀ A B : Fin (n+1) → ℝ, (∀ i, A i<B i) → (∀ ⦃i j⦄, i<j → B i<A j) →
        (∀ i, A i∈Ioo l u) → (∀ i, B i∈Ioo l u) →
        μ (coordinateBoxIoc A B) ≠ ∞ ∧ 0<μ.real (coordinateBoxIoc A B) ∧
        μ.real (coordinateBoxIoc A B)=(Matrix.of fun i j => g i (B j)-g i (A j)).det := by
  obtain ⟨hbar,hbarM,hAgree,hNorm⟩ :=
    Stochastic.ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer_eq_lintegral R h hh
  let speed := Stochastic.ScalarStartLaw.actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1
  let w (y : Fin (n+1) → ℝ) := (∏ i, speed (y i))*hbar y
  have hspeedM : Measurable speed := Stochastic.ScalarStartLaw.measurable_actualPhysicalDualSpeed R
    (show (l+u)/2∈Ioo l u from ⟨by linarith,by linarith⟩) 1
  have hw : Measurable w := (Finset.measurable_fun_prod _ (fun i _ => hspeedM.comp (measurable_pi_apply i))).mul hbarM
  have hp : ∀ y∈interiorStrictChamber (Ioo l u) (n+1), 0<w y := by
    intro y hy
    apply pos_iff_ne_zero.mpr
    apply mul_ne_zero
    · apply Finset.prod_ne_zero_iff.mpr
      intro i _
      dsimp only [speed]
      rw [Stochastic.ScalarStartLaw.actualPhysicalDualSpeed,Set.indicator_of_mem (hy.2 i)]
      exact (ENNReal.ofReal_pos.mpr (scalarScaleDensity_pos a b ((l+u)/2) one_pos (y i))).ne'
    · rw [hAgree ⟨y,hy⟩]
      exact (hpos ⟨y,hy⟩).ne'
  let μ := equalWeightedChamberMeasure (Ioo l u) w
  have hac : μ ≪ volume := equalWeightedChamberMeasure_absolutelyContinuous _ _
  have hspace : ∀ᵐ y ∂μ, y∈interiorStrictChamber (Ioo l u) (n+1) :=
    ae_equalWeightedChamberMeasure_mem measurableSet_Ioo w
  have hFibres (x : interiorStrictChamber (Ioo l u) (n+1)) : μ (equalInitialFibre (Ioo l u) x.val)=
      Stochastic.ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x := by
    rw [equalWeightedChamberMeasure_fibre measurableSet_Ioo]
    exact (hNorm x).symm
  have hBoxes (A B : Fin (n+1) → ℝ) (hab : ∀ i, A i≤B i)
      (hsep : ∀ ⦃i j⦄, i<j → B i<A j) (hA : ∀ i, A i∈Ioo l u) (hB : ∀ i, B i∈Ioo l u) :
      μ (coordinateBoxIoc A B) ≠ ∞ ∧
      μ.real (coordinateBoxIoc A B)=(Matrix.of fun i j => g i (B j)-g i (A j)).det := by
    have hV (s : Finset (Fin (n+1))) : rectangularVertex A B s∈interiorStrictChamber (Ioo l u) (n+1) := by
      refine ⟨rectangularVertex_strictMono A B hab hsep s,?_⟩
      intro i
      simp only [rectangularVertex]
      split <;> simp_all
    have hFinite (s : Finset (Fin (n+1))) : μ (equalInitialFibre (Ioo l u) (rectangularVertex A B s)) ≠ ∞ := by
      rw [hFibres ⟨_,hV s⟩]
      exact (hH ⟨_,hV s⟩).2.ne
    have hDB (s : Finset (Fin (n+1))) : μ.real (equalInitialFibre (Ioo l u) (rectangularVertex A B s)) =
        evaluationDeterminant g (rectangularVertex A B s) := by
      unfold Measure.real
      rw [hFibres ⟨_,hV s⟩,← hDet ⟨_,hV s⟩]
      exact ENNReal.toReal_ofReal ((ENNReal.ofReal_pos.mp (by rw [hDet ⟨_,hV s⟩]; exact (hH ⟨_,hV s⟩).1)).le)
    refine ⟨?_,equalInitialFibre_measure_box_eq_det_increments measurableSet_Ioo μ hac hspace g A B hab hsep hFinite hDB⟩
    apply equalInitialFibre_measure_box_ne_top μ hspace A B hsep
    have hB' : B∈interiorStrictChamber (Ioo l u) (n+1) := by
      have he : rectangularVertex A B Finset.univ=B := by ext i; simp [rectangularVertex]
      exact he ▸ hV Finset.univ
    rw [hFibres ⟨B,hB'⟩]
    exact (hH ⟨B,hB'⟩).2.ne
  refine ⟨μ,hac,hspace,hFibres,?_⟩
  intro A B hab hsep hA hB
  have hb := hBoxes A B (fun i => (hab i).le) hsep hA hB
  have hpBox : 0<μ (coordinateBoxIoc A B) := equalWeightedChamberMeasure_box_pos w hw hp A B hab hsep hA hB
  exact ⟨hb.1,ENNReal.toReal_pos hpBox.ne' hb.1,hb.2⟩

end InterlacingDiffusions
