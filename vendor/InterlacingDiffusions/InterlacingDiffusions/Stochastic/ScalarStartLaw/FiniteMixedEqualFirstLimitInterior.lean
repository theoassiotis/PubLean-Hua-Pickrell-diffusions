module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualConfluentFirstLowerLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedFibreAnchorBand

/-! Endpoint behavior of the genuine first lower Wronskian profile. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

open Set Filter MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal Topology BigOperators

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw

variable {a b : ℝ → ℝ} {l u x₀ : ℝ} {n : ℕ}

local notation "I" => Ioo l u
local notation "X" => interiorStrictChamber I (n+1)
local notation "Row" => Fin (n+1) → ℝ
local notation "Live" => interlacingLiveSet {z : Row × Row | equalInterlaces z.1 z.2} I I
local notation "H" => actualFiniteMixedEqualNormalizer (n := n)
local notation "Λ" => actualFiniteMixedEqualNormalizedLink (n := n)

private def wronskianMatrix (g : Fin (n+1) → ℝ → ℝ) (x : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of fun i j => iteratedDeriv i.val (g j) x

private def wronskianCut (g : Fin (n+1) → ℝ → ℝ) (x : ℝ) (v : Row) : ℝ :=
  ((wronskianMatrix g x).updateRow 0 v).det / derivativeDeterminant g x

private theorem continuous_wronskianCut (g : Fin (n+1) → ℝ → ℝ) (x : ℝ) :
    Continuous (wronskianCut g x) :=
  ((continuous_const.matrix_updateRow 0 continuous_id).matrix_det).div_const _

private def evaluationCut (g : Fin (n+1) → ℝ → ℝ) (v p : Row) : ℝ :=
  (evaluationDeterminant (fun j z => g j z + v j) p - evaluationDeterminant g p) /
    evaluationDeterminant g p

private theorem continuous_evaluationCut (g : Fin (n+1) → ℝ → ℝ) (p : Row) :
    Continuous (fun v => evaluationCut g v p) := by
  have h : Continuous (fun v : Row => Matrix.of fun i j => g j (p i) + v j) :=
    continuous_matrix (fun _ j => continuous_const.add (continuous_apply j))
  exact (h.matrix_det.sub continuous_const).div_const _

/-- The Wronskian cut tends to one at the common upper start. -/
theorem tendsto_firstLowerWronskianRatio_at_common
    (g : Fin (n+1) → ℝ → ℝ) (hg : ∀ j, ContinuousAt (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0) :
    Tendsto (firstLowerConfluentWronskianRatio g x₀) (𝓝 x₀) (𝓝 1) := by
  have hG : Tendsto (fun z j => g j z) (𝓝 x₀) (𝓝 (fun j => g j x₀)) :=
    tendsto_pi_nhds.mpr hg
  have hCut := ((continuous_wronskianCut g x₀).tendsto _).comp hG
  have hRow : (fun j => g j x₀) = wronskianMatrix g x₀ 0 := by
    funext j
    simp [wronskianMatrix]
  change Tendsto (firstLowerConfluentWronskianRatio g x₀) (𝓝 x₀)
    (𝓝 (wronskianCut g x₀ (fun j => g j x₀))) at hCut
  rw [hRow,wronskianCut,Matrix.updateRow_eq_self]
    at hCut
  change Tendsto _ _ (𝓝 (derivativeDeterminant g x₀ / derivativeDeterminant g x₀)) at hCut
  simpa only [div_self hW] using hCut

set_option maxHeartbeats 1800000 in
/-- The true normalized finite mixed fibre has zero Wronskian cut at the
lower reflecting endpoint. The primitive on a lower band supplies the
one-sided endpoint row and the actual fixed-start fibres identify its
value before coalescing the upper configuration. -/
theorem tendsto_actualFirstLowerWronskianRatio_at_wall
    (R : ScalarDiffusionRegularOn a b I) (hx₀ : x₀ ∈ I)
    (h : X → ℝ≥0∞) (hh : Measurable h) (hPos : ∀ y, 0 < h y)
    (hH : ∀ x : X, 0 < H R h x ∧ H R h x < ∞)
    (g : Fin (n+1) → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hDet : ∀ x : X, ENNReal.ofReal (evaluationDeterminant g x.val) = H R h x) :
    Tendsto (firstLowerConfluentWronskianRatio g x₀) (𝓝[>] l) (𝓝 0) := by
  have hlu := hx₀.1.trans hx₀.2
  let c := (x₀+u)/2
  have hxc : x₀ < c := by dsimp [c]; linarith [hx₀.2]
  have hcu : c < u := by dsimp [c]; linarith [hx₀.2]
  obtain ⟨f,hf,hPrimitive,_⟩ := exists_actualFiniteMixedEqual_primitive_on_lowerBand
    R (hx₀.1.trans hxc) hcu h hh hPos hH g hDet
  let γ (j : Fin (n+1)) := g j x₀ + ∫ v in x₀..l, f j v
  have hV : Tendsto (fun z j => g j z) (𝓝[>] l) (𝓝 γ) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have hc : Continuous (fun z => g j x₀ + ∫ v in x₀..z, f j v) :=
      continuous_const.add (intervalIntegral.continuous_primitive
        (fun s t => (hf j).2.intervalIntegrable) x₀)
    apply ((hc.tendsto l).mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi l),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hx₀.1.trans hxc))] with z hzL hzC
    exact (hPrimitive x₀ ⟨hx₀.1,hxc⟩ z ⟨hzL,hzC⟩ j).symm
  let c' := (l+u)/2
  let speed := actualPhysicalDualSpeed I a b c' 1
  have hSpeedF (z : ℝ) : speed z ≠ ∞ := actualPhysicalDualSpeed_ne_top z
  let raw : Kernel X Live := physicalWeightedFibreKernel R.isOpen (isClosed_equalInterlacing (n+1)) speed
  let : IsSFiniteKernel raw := physicalWeightedFibreKernel_isSFinite R.isOpen
    (isClosed_equalInterlacing (n+1)) hSpeedF
  let : IsMarkovKernel (Λ R h) :=
    isMarkovKernel_normalizedLink raw (hh.comp measurable_liveYProjection) hH
  let read (z : Live) : ℝ := z.val.2 0
  have hRead : Measurable read :=
    ((measurable_pi_apply 0).comp measurable_snd).comp measurable_subtype_coe
  have hCutZero (x : X) : evaluationCut g γ x.val = 0 := by
    let μ := (Λ R h x).map read
    let : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
    have h0 : μ (Iic l) = 0 := by
      rw [Measure.map_apply hRead measurableSet_Iic]
      have he : read ⁻¹' Iic l = ∅ := by
        ext p
        simp only [mem_preimage,mem_Iic,mem_empty_iff_false,iff_false]
        exact not_le_of_gt (p.property.2.2.2 0).1
      rw [he,measure_empty]
    have hT := tendsto_measure_Iic_from_right μ l
    rw [h0] at hT
    have hμ : Tendsto (fun z => (μ (Iic z)).toReal) (𝓝[>] l) (𝓝 0) := by
      change Tendsto (ENNReal.toReal ∘ fun z => μ (Iic z)) (𝓝[>] l) (𝓝 (ENNReal.toReal 0))
      exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hT
    have hTcut : Tendsto (fun z => evaluationCut g (fun j => g j z) x.val) (𝓝[>] l)
        (𝓝 (evaluationCut g γ x.val)) :=
      ((continuous_evaluationCut g x.val).tendsto γ).comp hV
    apply tendsto_nhds_unique hTcut
    apply hμ.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi l),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (x.property.2 0).1)] with z hzL hzU
    exact actualFiniteMixedEqualNormalizedLink_firstLower_cdf R hlu h hh hH g hDet x
      ⟨hzL,hzU.trans (x.property.2 0).2⟩ hzU
  let g' (j : Fin (n+1)) (z : ℝ) : ℝ := if z = l then γ j else g j z
  have hGerm (j : Fin (n+1)) : g' j =ᶠ[𝓝 x₀] g j := by
    filter_upwards [Ioi_mem_nhds hx₀.1] with z hz
    exact ite_eq_right (show l < z from hz).ne'
  have hg' (j : Fin (n+1)) : ContDiffAt ℝ ((n+1)-1 : ℕ) (g' j) x₀ :=
    (hg j).congr_of_eventuallyEq (hGerm j)
  have hMatrix : wronskianMatrix g' x₀ = wronskianMatrix g x₀ := by
    ext i j
    exact (hGerm j).iteratedDeriv_eq i.val
  have hW' : derivativeDeterminant g' x₀ = derivativeDeterminant g x₀ :=
    congrArg Matrix.det hMatrix
  have hAtL (j : Fin (n+1)) : g' j l = γ j := ite_eq_left rfl
  have hPatch := tendsto_evaluationDeterminant_firstLower_cutRatio l hg' (hW' ▸ hW)
  rw [show firstLowerConfluentWronskianRatio g' x₀ l = wronskianCut g x₀ γ by
    change wronskianCut g' x₀ (fun j => g' j l) = _
    rw [wronskianCut, hW', hMatrix, show (fun j => g' j l) = γ from funext hAtL]
    rfl] at hPatch
  have hZero : Tendsto (fun _ : Row => (0:ℝ)) (coalescingStarts (n+1) x₀)
      (𝓝 (wronskianCut g x₀ γ)) := by
    apply hPatch.congr'
    have hAll : ∀ᶠ p in coalescingStarts (n+1) x₀, ∀ i, p i ∈ I :=
      eventually_all.mpr fun i => (tendsto_coalescingStarts_apply x₀ i) (isOpen_Ioo.mem_nhds hx₀)
    filter_upwards [hAll,eventually_coalescingStarts_strictMono (n := n+1) x₀] with p hp hStrict
    have hEval : evaluationDeterminant g' p = evaluationDeterminant g p := by
      unfold evaluationDeterminant
      congr 1
      ext i j
      exact ite_eq_right (hp i).1.ne'
    have hEval' : evaluationDeterminant (fun j t => g' j t + g' j l) p =
        evaluationDeterminant (fun j t => g j t + γ j) p := by
      unfold evaluationDeterminant
      congr 1
      ext i j
      change g' j (p i) + g' j l = g j (p i) + γ j
      rw [hAtL]
      change (if p i = l then γ j else g j (p i)) + γ j = _
      rw [ite_eq_right (hp i).1.ne']
    rw [hEval,hEval']
    exact hCutZero ⟨p,hStrict,hp⟩
  let : NeBot (coalescingStarts (n+1) x₀) := coalescingStarts_neBot (n+1) x₀
  have hγ : wronskianCut g x₀ γ = 0 := tendsto_nhds_unique hZero tendsto_const_nhds
  have hLimit : Tendsto (firstLowerConfluentWronskianRatio g x₀) (𝓝[>] l)
      (𝓝 (wronskianCut g x₀ γ)) :=
    ((continuous_wronskianCut g x₀).tendsto γ).comp hV
  rwa [hγ] at hLimit

/-- A first lower weak limit with the actual fibre Wronskian sandwich
has zero mass at both ends of its closed support. -/
theorem actualFirstLowerWeakLimit_no_endpoint_atoms
    (R : ScalarDiffusionRegularOn a b I) (hx₀ : x₀ ∈ I)
    (h : X → ℝ≥0∞) (hh : Measurable h) (hPos : ∀ y, 0 < h y)
    (hH : ∀ x : X, 0 < H R h x ∧ H R h x < ∞)
    (g : Fin (n+1) → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hDet : ∀ x : X, ENNReal.ofReal (evaluationDeterminant g x.val) = H R h x)
    (q : ProbabilityMeasure ℝ)
    (hCut : ∀ z ∈ Ioo l x₀, (q : Measure ℝ) (Iio z) ≤
      ENNReal.ofReal (firstLowerConfluentWronskianRatio g x₀ z) ∧
      ENNReal.ofReal (firstLowerConfluentWronskianRatio g x₀ z) ≤ (q : Measure ℝ) (Iic z)) :
    (q : Measure ℝ) {l} = 0 ∧ (q : Measure ℝ) {x₀} = 0 := by
  let Q : Measure ℝ := q
  let p (z : ℝ) := ENNReal.ofReal (firstLowerConfluentWronskianRatio g x₀ z)
  have hL : Tendsto p (𝓝[>] l) (𝓝 0) := by
    have ht : Tendsto (ENNReal.ofReal ∘ firstLowerConfluentWronskianRatio g x₀)
        (𝓝[>] l) (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_actualFirstLowerWronskianRatio_at_wall R hx₀ h hh hPos hH g hg hW hDet)
    rw [ENNReal.ofReal_zero] at ht
    exact ht
  have hU : Tendsto p (𝓝[<] x₀) (𝓝 1) := by
    have ht : Tendsto (ENNReal.ofReal ∘ firstLowerConfluentWronskianRatio g x₀)
        (𝓝[<] x₀) (𝓝 (ENNReal.ofReal 1)) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((tendsto_firstLowerWronskianRatio_at_common g (fun j => (hg j).continuousAt) hW).mono_left
          (nhdsWithin_le_nhds : 𝓝[<] x₀ ≤ 𝓝 x₀))
    rw [ENNReal.ofReal_one] at ht
    exact ht
  have hLeft : Q {l} = 0 := by
    apply le_antisymm _ bot_le
    apply ge_of_tendsto hL
    filter_upwards [self_mem_nhdsWithin (s := Ioi l),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx₀.1)] with z hzL hzU
    have hs : ({l} : Set ℝ) ⊆ Iio z := singleton_subset_iff.mpr (show l ∈ Iio z from hzL)
    exact (measure_mono hs).trans (hCut z ⟨hzL,hzU⟩).1
  have hRight : Q (Iio x₀) = 1 := by
    apply le_antisymm prob_le_one
    apply le_of_tendsto hU
    filter_upwards [self_mem_nhdsWithin (s := Iio x₀),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx₀.1)] with z hzU hzL
    exact (hCut z ⟨hzL,hzU⟩).2.trans (measure_mono (Iic_subset_Iio.mpr hzU))
  have hNull : Q (Iio x₀)ᶜ = 0 := by
    rw [measure_compl measurableSet_Iio (measure_ne_top _ _), hRight, measure_univ, tsub_self]
  exact ⟨hLeft, measure_mono_null (singleton_subset_iff.mpr (by simp)) hNull⟩

/-- The first lower limit is carried by the open physical fibre band
whenever its original weak-limit construction gives the closed band. -/
theorem actualFirstLowerWeakLimit_ae_mem_open
    (R : ScalarDiffusionRegularOn a b I) (hx₀ : x₀ ∈ I)
    (h : X → ℝ≥0∞) (hh : Measurable h) (hPos : ∀ y, 0 < h y)
    (hH : ∀ x : X, 0 < H R h x ∧ H R h x < ∞)
    (g : Fin (n+1) → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hDet : ∀ x : X, ENNReal.ofReal (evaluationDeterminant g x.val) = H R h x)
    (q : ProbabilityMeasure ℝ)
    (hCut : ∀ z ∈ Ioo l x₀, (q : Measure ℝ) (Iio z) ≤
      ENNReal.ofReal (firstLowerConfluentWronskianRatio g x₀ z) ∧
      ENNReal.ofReal (firstLowerConfluentWronskianRatio g x₀ z) ≤ (q : Measure ℝ) (Iic z))
    (hSupp : ∀ᵐ z ∂(q : Measure ℝ), z ∈ Icc l x₀) :
    ∀ᵐ z ∂(q : Measure ℝ), z ∈ Ioo l x₀ := by
  obtain ⟨hL,hU⟩ := actualFirstLowerWeakLimit_no_endpoint_atoms R hx₀ h hh hPos hH g hg hW hDet q hCut
  have hL' : ∀ᵐ z ∂(q : Measure ℝ), z ≠ l := ae_iff.mpr (by simpa using hL)
  have hU' : ∀ᵐ z ∂(q : Measure ℝ), z ≠ x₀ := ae_iff.mpr (by simpa using hU)
  filter_upwards [hSupp,hL',hU'] with z hz hzl hzu
  exact ⟨lt_of_le_of_ne hz.1 hzl.symm, lt_of_le_of_ne hz.2 hzu⟩

private theorem tendsto_ofReal_wronskianCut {g : Fin (n+1) → ℝ → ℝ}
    {z₀ : ℝ} (hG : ∀ j, ContinuousAt (g j) z₀) :
    ContinuousAt (fun z => ENNReal.ofReal (firstLowerConfluentWronskianRatio g x₀ z)) z₀ := by
  have hV : ContinuousAt (fun z j => g j z) z₀ := continuousAt_pi.mpr hG
  exact ENNReal.continuous_ofReal.continuousAt.comp
    (((continuous_wronskianCut g x₀).continuousAt).comp hV)

private theorem cdf_eq_of_wronskian_sandwich
    (q : ProbabilityMeasure ℝ) (g : Fin (n+1) → ℝ → ℝ)
    {z : ℝ} (hz : z ∈ Ioo l x₀) (hG : ∀ j, ContinuousAt (g j) z)
    (hCut : ∀ y ∈ Ioo l x₀, (q : Measure ℝ) (Iio y) ≤
      ENNReal.ofReal (firstLowerConfluentWronskianRatio g x₀ y) ∧
      ENNReal.ofReal (firstLowerConfluentWronskianRatio g x₀ y) ≤ (q : Measure ℝ) (Iic y)) :
    (q : Measure ℝ) (Iio z) = ENNReal.ofReal (firstLowerConfluentWronskianRatio g x₀ z) ∧
    (q : Measure ℝ) (Iic z) = ENNReal.ofReal (firstLowerConfluentWronskianRatio g x₀ z) := by
  let Q : Measure ℝ := q
  let p (y : ℝ) := ENNReal.ofReal (firstLowerConfluentWronskianRatio g x₀ y)
  have hC : Tendsto p (𝓝 z) (𝓝 (p z)) := tendsto_ofReal_wronskianCut hG
  have hRight : Q (Iic z) ≤ p z := by
    apply ge_of_tendsto (hC.mono_left (nhdsWithin_le_nhds : 𝓝[>] z ≤ 𝓝 z))
    filter_upwards [self_mem_nhdsWithin (s := Ioi z),
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hz)] with y hy hBand
    exact (measure_mono (Iic_subset_Iio.mpr hy)).trans (hCut y hBand).1
  have hLeft : p z ≤ Q (Iio z) := by
    apply le_of_tendsto (hC.mono_left (nhdsWithin_le_nhds : 𝓝[<] z ≤ 𝓝 z))
    filter_upwards [self_mem_nhdsWithin (s := Iio z),
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hz)] with y hy hBand
    exact (hCut y hBand).2.trans (measure_mono (Iic_subset_Iio.mpr hy))
  exact ⟨le_antisymm (hCut z hz).1 hLeft, le_antisymm hRight (hCut z hz).2⟩

private theorem actual_wronskian_cut_nonneg
    (R : ScalarDiffusionRegularOn a b I) (hx₀ : x₀ ∈ I)
    (h : X → ℝ≥0∞) (hh : Measurable h)
    (hH : ∀ x : X, 0 < H R h x ∧ H R h x < ∞)
    (g : Fin (n+1) → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hDet : ∀ x : X, ENNReal.ofReal (evaluationDeterminant g x.val) = H R h x)
    {z : ℝ} (hz : z ∈ Ioo l x₀) :
    0 ≤ firstLowerConfluentWronskianRatio g x₀ z := by
  let : NeBot (coalescingStarts (n+1) x₀) := coalescingStarts_neBot (n+1) x₀
  apply ge_of_tendsto (tendsto_evaluationDeterminant_firstLower_cutRatio z hg hW)
  have hNear : ∀ᶠ p in coalescingStarts (n+1) x₀, ∀ i, p i ∈ I :=
    eventually_all.mpr fun i => (tendsto_coalescingStarts_apply x₀ i) (R.isOpen.mem_nhds hx₀)
  filter_upwards [hNear,eventually_coalescingStarts_strictMono (n := n+1) x₀,
    (tendsto_coalescingStarts_apply (n := n+1) x₀ 0) (Ioi_mem_nhds hz.2)] with p hp hMono hBelow
  let x : X := ⟨p,hMono,hp⟩
  have he := actualFiniteMixedEqualNormalizedLink_firstLower_cdf R (hx₀.1.trans hx₀.2)
    h hh hH g hDet x ⟨hz.1,hz.2.trans hx₀.2⟩ hBelow
  rw [← he]
  exact ENNReal.toReal_nonneg

private def wronskianCofactor (g : Fin (n+1) → ℝ → ℝ) (x : ℝ) (j : Fin (n+1)) : ℝ :=
  (-1 : ℝ)^j.val * ((wronskianMatrix g x).submatrix Fin.succ j.succAbove).det /
    derivativeDeterminant g x

private theorem wronskianCut_eq_sum (g : Fin (n+1) → ℝ → ℝ) (x z : ℝ) :
    firstLowerConfluentWronskianRatio g x z = ∑ j, wronskianCofactor g x j * g j z := by
  let M := wronskianMatrix g x
  let M' := M.updateRow 0 (fun j => g j z)
  change M'.det / derivativeDeterminant g x = _
  rw [Matrix.det_succ_row_zero,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have hMinor : M'.submatrix Fin.succ j.succAbove = M.submatrix Fin.succ j.succAbove := by
    ext i k
    simp only [M',Matrix.submatrix_apply,Matrix.updateRow_apply,Fin.succ_ne_zero,ite_false]
  have hEntry : M' 0 j = g j z := by simp [M']
  rw [hMinor,hEntry]
  unfold wronskianCofactor
  ring

set_option maxHeartbeats 2100000 in
/-- The actual first lower weak limit has a Lebesgue density on the
open initial band. The density is the cofactor combination of the
integrable primitives supplied by the original finite mixed fibres. -/
theorem exists_actualFirstLowerWeakLimit_density
    (R : ScalarDiffusionRegularOn a b I) (hx₀ : x₀ ∈ I)
    (h : X → ℝ≥0∞) (hh : Measurable h) (hPos : ∀ y, 0 < h y)
    (hH : ∀ x : X, 0 < H R h x ∧ H R h x < ∞)
    (g : Fin (n+1) → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hDet : ∀ x : X, ENNReal.ofReal (evaluationDeterminant g x.val) = H R h x)
    (q : ProbabilityMeasure ℝ)
    (hCut : ∀ z ∈ Ioo l x₀, (q : Measure ℝ) (Iio z) ≤
      ENNReal.ofReal (firstLowerConfluentWronskianRatio g x₀ z) ∧
      ENNReal.ofReal (firstLowerConfluentWronskianRatio g x₀ z) ≤ (q : Measure ℝ) (Iic z))
    (hSupp : ∀ᵐ z ∂(q : Measure ℝ), z ∈ Icc l x₀) :
    ∃ d : ℝ → ℝ, Measurable d ∧ Integrable d ∧ (0 ≤ᵐ[volume] d) ∧
      (q : Measure ℝ) = volume.withDensity (fun z => ENNReal.ofReal (d z)) := by
  let Q : Measure ℝ := q
  let c := (x₀+u)/2
  have hxc : x₀ < c := by dsimp [c]; linarith [hx₀.2]
  have hcu : c < u := by dsimp [c]; linarith [hx₀.2]
  have hBand : Ioo l x₀ ⊆ Ioo l c := Ioo_subset_Ioo_right hxc.le
  have hxBand : x₀ ∈ Ioo l c := ⟨hx₀.1,hxc⟩
  obtain ⟨f,hf,hPrimitive,hDer⟩ := exists_actualFiniteMixedEqual_primitive_on_lowerBand
    R (hx₀.1.trans hxc) hcu h hh hPos hH g hDet
  let p := firstLowerConfluentWronskianRatio g x₀
  let w (j : Fin (n+1)) := wronskianCofactor g x₀ j
  let f₀ (z : ℝ) := ∑ j, w j * f j z
  let d := (Ioo l x₀).indicator f₀
  have hfm : Measurable f₀ :=
    Finset.measurable_fun_sum _ (fun j _ => (hf j).1.const_mul _)
  have hfi : Integrable f₀ := integrable_finsetSum _ (fun j _ => (hf j).2.const_mul _)
  have hdm : Measurable d := hfm.indicator measurableSet_Ioo
  have hdi : Integrable d := hfi.indicator measurableSet_Ioo
  have hCont {z : ℝ} (hz : z ∈ Ioo l c) (j : Fin (n+1)) : ContinuousAt (g j) z := by
    have hc : Continuous (fun y => g j x₀ + ∫ v in x₀..y, f j v) :=
      continuous_const.add (intervalIntegral.continuous_primitive
        (fun _ _ => (hf j).2.intervalIntegrable) x₀)
    apply hc.continuousAt.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy
    exact hPrimitive x₀ hxBand y hy j
  have hCDF (z : ℝ) (hz : z ∈ Ioo l x₀) : Q (Iic z) = ENNReal.ofReal (p z) :=
    (cdf_eq_of_wronskian_sandwich q g hz (hCont (hBand hz)) hCut).2
  have hCDFreal (z : ℝ) (hz : z ∈ Ioo l x₀) : (Q (Iic z)).toReal = p z := by
    rw [hCDF z hz,ENNReal.toReal_ofReal (actual_wronskian_cut_nonneg R hx₀ h hh hH g hg hW hDet hz)]
  have hMono : MonotoneOn p (Ioo l x₀) := by
    intro s hs t ht hst
    rw [← hCDFreal s hs,← hCDFreal t ht]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iic.mpr hst))
  have hNonneg : 0 ≤ᵐ[volume] d := by
    filter_upwards [hDer] with z hz
    change 0 ≤ d z
    by_cases hIn : z ∈ Ioo l x₀
    · have hs : HasDerivAt p (f₀ z) z := by
        have he : p = fun y => ∑ j, w j * g j y := by
          funext y
          exact wronskianCut_eq_sum g x₀ y
        rw [he]
        exact HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hz (hBand hIn) j).const_mul (w j))
      have hn : 0 ≤ derivWithin p (Ioo l x₀) z := hMono.derivWithin_nonneg
      rw [derivWithin_of_isOpen isOpen_Ioo hIn, hs.deriv] at hn
      rwa [show d z = f₀ z from indicator_of_mem hIn _]
    · rw [show d z = 0 from indicator_of_notMem hIn _]
  let μ := volume.withDensity (fun z => ENNReal.ofReal (d z))
  refine ⟨d,hdm,hdi,hNonneg,?_⟩
  have hDiff (s t : ℝ) (hs : s ∈ Ioo l c) (ht : t ∈ Ioo l c) :
      p t-p s = ∫ z in s..t, f₀ z := by
    change firstLowerConfluentWronskianRatio g x₀ t -
      firstLowerConfluentWronskianRatio g x₀ s = _
    rw [wronskianCut_eq_sum,wronskianCut_eq_sum,← Finset.sum_sub_distrib]
    change _ = ∫ z in s..t, ∑ j, w j * f j z
    rw [intervalIntegral.integral_finsetSum (fun j _ => ((hf j).2.const_mul (w j)).intervalIntegrable)]
    apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul,hPrimitive s hs t ht j]
    ring
  have hL := tendsto_actualFirstLowerWronskianRatio_at_wall R hx₀ h hh hPos hH g hg hW hDet
  have hExactInt (t : ℝ) (ht : t ∈ Ioo l c) : (∫ z in l..t, f₀ z) = p t := by
    have hContinuous : Continuous (fun s => ∫ z in s..t, f₀ z) := by
      have he : (fun s => ∫ z in s..t, f₀ z) = fun s => -(∫ z in t..s, f₀ z) :=
        funext fun s => intervalIntegral.integral_symm t s
      rw [he]
      exact (intervalIntegral.continuous_primitive (fun _ _ => hfi.intervalIntegrable) t).neg
    have hOne := (hContinuous.tendsto l).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] l ≤ 𝓝 l)
    have hTwo : Tendsto (fun s => p t-p s) (𝓝[>] l) (𝓝 (p t)) := by
      have ht : Tendsto (fun s : ℝ => p t-p s) (𝓝[>] l) (𝓝 (p t-0)) :=
        tendsto_const_nhds.sub hL
      rw [sub_zero] at ht
      exact ht
    apply tendsto_nhds_unique hOne
    apply hTwo.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi l),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hx₀.1.trans hxc))] with s hsL hsC
    exact hDiff s t ⟨hsL,hsC⟩ ht
  have hMuCDF (z : ℝ) (hz : z ∈ Ioo l x₀) : μ (Iic z) = ENNReal.ofReal (p z) := by
    change (volume.withDensity fun y => ENNReal.ofReal (d y)) (Iic z) = _
    rw [withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hdi.restrict (ae_restrict_of_ae hNonneg)]
    apply congrArg ENNReal.ofReal
    rw [← hExactInt z (hBand hz),intervalIntegral.integral_of_le hz.1.le]
    change ∫ y in Iic z, (Ioo l x₀).indicator f₀ y = _
    rw [integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo]
    have he : Ioo l x₀ ∩ Iic z = Ioc l z := by
      ext y
      exact ⟨fun hy => ⟨hy.1.1,hy.2⟩, fun hy => ⟨⟨hy.1,hy.2.trans_lt hz.2⟩,hy.2⟩⟩
    rw [he]
  have hpSelf : p x₀ = 1 := by
    have hG : ContinuousAt (fun y j => g j y) x₀ :=
      continuousAt_pi.mpr (fun j => (hg j).continuousAt)
    have hP : ContinuousAt p x₀ := (continuous_wronskianCut g x₀).continuousAt.comp hG
    exact tendsto_nhds_unique hP.tendsto
      (tendsto_firstLowerWronskianRatio_at_common g (fun j => (hg j).continuousAt) hW)
  have hMuAll : μ univ = 1 := by
    change (volume.withDensity fun y => ENNReal.ofReal (d y)) univ = _
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hdi hNonneg]
    change ENNReal.ofReal (∫ y, (Ioo l x₀).indicator f₀ y) = 1
    rw [integral_indicator measurableSet_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx₀.1.le,
      hExactInt x₀ hxBand,hpSelf,ENNReal.ofReal_one]
  have hQBand := actualFirstLowerWeakLimit_ae_mem_open R hx₀ h hh hPos hH g hg hW hDet q hCut hSupp
  have hMuBand : ∀ᵐ z ∂μ, z ∈ Ioo l x₀ := by
    have hDensity : (fun z => ENNReal.ofReal (d z)) =
        (Ioo l x₀).indicator (fun z => ENNReal.ofReal (f₀ z)) := by
      funext z
      by_cases hz : z ∈ Ioo l x₀ <;> simp [d,hz]
    change ∀ᵐ z ∂(volume.withDensity fun y => ENNReal.ofReal (d y)), z ∈ Ioo l x₀
    rw [hDensity,withDensity_indicator measurableSet_Ioo]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
  have hOthers (ν : Measure ℝ) (hν : ν univ = 1)
      (hBν : ∀ᵐ z ∂ν, z ∈ Ioo l x₀) (z : ℝ) :
      (z ≤ l → ν (Iic z) = 0) ∧ (x₀ ≤ z → ν (Iic z) = 1) := by
    constructor
    · intro hzl
      have hCompl : ν (Ioo l x₀)ᶜ = 0 := ae_iff.mp hBν
      apply measure_mono_null _ hCompl
      intro y hy hyB
      exact not_le_of_gt hyB.1 ((show y ≤ z from hy).trans hzl)
    · intro hzu
      rw [← hν]
      apply le_antisymm (measure_mono (subset_univ _))
      apply measure_mono_ae
      filter_upwards [hBν] with y hy _
      exact hy.2.le.trans hzu
  have hQAll : Q univ = 1 := measure_univ
  let : IsFiniteMeasure Q := inferInstanceAs (IsFiniteMeasure (q : Measure ℝ))
  exact Q.ext_of_Iic μ fun z => by
    by_cases hz : z ∈ Ioo l x₀
    · exact (hCDF z hz).trans (hMuCDF z hz).symm
    · by_cases hzl : z ≤ l
      · exact ((hOthers Q hQAll hQBand z).1 hzl).trans ((hOthers μ hMuAll hMuBand z).1 hzl).symm
      · have hzu : x₀ ≤ z := le_of_not_gt fun h => hz ⟨lt_of_not_ge hzl,h⟩
        exact ((hOthers Q hQAll hQBand z).2 hzu).trans ((hOthers μ hMuAll hMuBand z).2 hzu).symm

/-- The first lower weak limit is absolutely continuous. The Wronskian
formula therefore gives its exact cumulative probability at every
interior threshold. -/
theorem actualFirstLowerWeakLimit_absolutelyContinuous_and_cdf
    (R : ScalarDiffusionRegularOn a b I) (hx₀ : x₀ ∈ I)
    (h : X → ℝ≥0∞) (hh : Measurable h) (hPos : ∀ y, 0 < h y)
    (hH : ∀ x : X, 0 < H R h x ∧ H R h x < ∞)
    (g : Fin (n+1) → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hDet : ∀ x : X, ENNReal.ofReal (evaluationDeterminant g x.val) = H R h x)
    (q : ProbabilityMeasure ℝ)
    (hCut : ∀ z ∈ Ioo l x₀, (q : Measure ℝ) (Iio z) ≤
      ENNReal.ofReal (firstLowerConfluentWronskianRatio g x₀ z) ∧
      ENNReal.ofReal (firstLowerConfluentWronskianRatio g x₀ z) ≤ (q : Measure ℝ) (Iic z))
    (hSupp : ∀ᵐ z ∂(q : Measure ℝ), z ∈ Icc l x₀) :
    (q : Measure ℝ) ≪ volume ∧
      ∀ z ∈ Ioo l x₀, (q : Measure ℝ) (Iic z) =
        ENNReal.ofReal (firstLowerConfluentWronskianRatio g x₀ z) := by
  obtain ⟨d,_,_,_,hEq⟩ :=
    exists_actualFirstLowerWeakLimit_density R hx₀ h hh hPos hH g hg hW hDet q hCut hSupp
  have hac : (q : Measure ℝ) ≪ volume := by
    rw [hEq]
    exact withDensity_absolutelyContinuous _ _
  refine ⟨hac,?_⟩
  intro z hz
  have hAtom : (q : Measure ℝ) {z} = 0 := hac (measure_singleton z)
  have hDiff : Iic z \ Iio z = {z} := by
    ext y
    exact ⟨fun hy => le_antisymm hy.1 (le_of_not_gt hy.2),
      fun hy => by rw [mem_singleton_iff.mp hy]; exact ⟨le_rfl,lt_irrefl _⟩⟩
  have hSame := measure_sdiff_add_inter (Iic z) (measurableSet_Iio (a := z)) (μ := (q : Measure ℝ))
  rw [hDiff,inter_eq_right.mpr Iio_subset_Iic_self,hAtom,zero_add] at hSame
  exact le_antisymm (hSame ▸ (hCut z hz).1) (hCut z hz).2

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
