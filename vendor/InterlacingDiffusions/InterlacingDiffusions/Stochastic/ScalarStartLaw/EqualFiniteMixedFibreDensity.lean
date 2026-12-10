module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedFibreBoxDensity

/-! Countable globalization of the literal finite mixed lower density
on the strict chamber below an interior upper starting point. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped BigOperators ENNReal NNReal Topology

namespace InterlacingDiffusions

/-- Every strict ordered vector in a band lies in a separated rational
coordinate box contained in that same band. -/
theorem exists_separated_rat_box {n : ℕ} {l c : ℝ} {y : Fin n → ℝ}
    (hy : y∈interiorStrictChamber (Ioo l c) n) :
    ∃ A B : Fin n → ℚ, (∀ i, (A i : ℝ)<B i) ∧
      (∀ ⦃i j⦄, i<j → (B i : ℝ)<A j) ∧
      (∀ i, (A i : ℝ)∈Ioo l c) ∧ (∀ i, (B i : ℝ)∈Ioo l c) ∧
      y∈coordinateBoxIoo (fun i => (A i : ℝ)) (fun i => (B i : ℝ)) := by
  have hLow (i : Fin n) : ∀ᶠ r : ℝ in 𝓝 0, l<y i-r :=
    (isOpen_lt continuous_const (continuous_const.sub continuous_id)).mem_nhds (by simpa using (hy.2 i).1)
  have hUp (i : Fin n) : ∀ᶠ r : ℝ in 𝓝 0, y i+r<c :=
    (isOpen_lt (continuous_const.add continuous_id) continuous_const).mem_nhds (by simpa using (hy.2 i).2)
  have hSep (i j : Fin n) : ∀ᶠ r : ℝ in 𝓝 0, i<j → y i+r<y j-r := by
    by_cases hij : i<j
    · have h : ∀ᶠ r : ℝ in 𝓝 0, y i+r<y j-r :=
        (isOpen_lt (continuous_const.add continuous_id) (continuous_const.sub continuous_id)).mem_nhds
          (by simpa using hy.1 hij)
      exact h.mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hij h).elim
  have hAll : ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r ∧ (∀ i, l<y i-r) ∧
      (∀ i, y i+r<c) ∧ (∀ i j, i<j → y i+r<y j-r) := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_all.mpr hLow),
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_all.mpr hUp),
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_all.mpr (fun i => eventually_all.mpr (hSep i))),
      self_mem_nhdsWithin] with r hl hu hs hr
    exact ⟨hr,hl,hu,hs⟩
  obtain ⟨r,hr,hl,hu,hs⟩ := hAll.exists
  have ha (i : Fin n) : ∃ q : ℚ, y i-r<(q : ℝ) ∧ (q : ℝ)<y i :=
    exists_rat_btwn (by linarith)
  have hb (i : Fin n) : ∃ q : ℚ, y i<(q : ℝ) ∧ (q : ℝ)<y i+r :=
    exists_rat_btwn (by linarith)
  choose A hA using ha
  choose B hB using hb
  refine ⟨A,B,fun i => (hA i).2.trans (hB i).1,?_,?_,?_,?_⟩
  · intro i j hij
    exact (hB i).2.trans ((hs i j hij).trans (hA j).1)
  · intro i
    exact ⟨(hl i).trans (hA i).1,(hA i).2.trans (hy.2 i).2⟩
  · intro i
    exact ⟨(hy.2 i).1.trans (hB i).1,(hB i).2.trans (hu i)⟩
  · exact fun i _ => ⟨(hA i).2,(hB i).1⟩

/-- Countably many separated rational boxes suffice for a chamber-a.e.
conclusion. The local hypotheses are actual global-a.e. implications. -/
theorem ae_strict_band_of_ae_separated_boxes {n : ℕ} {l c : ℝ}
    (p : (Fin n → ℝ) → Prop)
    (hBox : ∀ A B : Fin n → ℚ, (∀ i, (A i : ℝ)<B i) →
      (∀ ⦃i j⦄, i<j → (B i : ℝ)<A j) →
      (∀ i, (A i : ℝ)∈Ioo l c) → (∀ i, (B i : ℝ)∈Ioo l c) →
      ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)),
        y∈coordinateBoxIoo (fun i => (A i : ℝ)) (fun i => (B i : ℝ)) → p y) :
    ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)).restrict (interiorStrictChamber (Ioo l c) n), p y := by
  have hAll : ∀ A B : Fin n → ℚ, ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)),
      (∀ i, (A i : ℝ)<B i) → (∀ ⦃i j⦄, i<j → (B i : ℝ)<A j) →
      (∀ i, (A i : ℝ)∈Ioo l c) → (∀ i, (B i : ℝ)∈Ioo l c) →
      y∈coordinateBoxIoo (fun i => (A i : ℝ)) (fun i => (B i : ℝ)) → p y := by
    intro A B
    by_cases h : (∀ i, (A i : ℝ)<B i) ∧ (∀ ⦃i j⦄, i<j → (B i : ℝ)<A j) ∧
        (∀ i, (A i : ℝ)∈Ioo l c) ∧ (∀ i, (B i : ℝ)∈Ioo l c)
    · exact (hBox A B h.1 h.2.1 h.2.2.1 h.2.2.2).mono fun _ hp _ _ _ _ => hp
    · exact Eventually.of_forall fun _ h1 h2 h3 h4 _ => (h ⟨h1,h2,h3,h4⟩).elim
  apply (ae_restrict_iff' ((measurableSet_strictChamber n).inter (measurableSet_scalarInteriorProduct measurableSet_Ioo n))).mpr
  filter_upwards [ae_all_iff.mpr (fun A => ae_all_iff.mpr (hAll A))] with y hy hY
  obtain ⟨A,B,hab,hsep,hA,hB,hMem⟩ := exists_separated_rat_box hY
  exact hy A B hab hsep hA hB hMem

/-- Scalar a.e. differentiability on the band lifts to all coordinate
entries almost everywhere under actual product Lebesgue volume. -/
theorem ae_coordinate_differentiable_on_band {n : ℕ} {l c : ℝ}
    (g : Fin n → ℝ → ℝ)
    (hg : ∀ i, ∀ᵐ z ∂(volume : Measure ℝ).restrict (Ioo l c), DifferentiableAt ℝ (g i) z) :
    ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)), (∀ j, y j∈Ioo l c) →
      ∀ i j, DifferentiableAt ℝ (g i) (y j) := by
  have hEach (i j : Fin n) : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)),
      y j∈Ioo l c → DifferentiableAt ℝ (g i) (y j) := by
    have hi : ∀ᵐ z ∂(volume : Measure ℝ), z∈Ioo l c → DifferentiableAt ℝ (g i) z :=
      (ae_restrict_iff' measurableSet_Ioo).mp (hg i)
    rw [volume_pi]
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure ℝ)) j).ae hi
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hEach i))] with y hy hY i j
  exact hy i j (hY j)

/-- Literal source finite-mixed density on the entire strict lower band.
This consumes scalar a.e. differentiability (in particular from local AC),
while the density and every finite mass identity come from the actual
normalizer and its prescribed determinant representation. -/
theorem exists_equalFiniteMixed_literal_band_density {a b : ℝ → ℝ} {l u : ℝ}
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l<u) {n : ℕ}
    (h : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞) (hh : Measurable h)
    (hpos : ∀ y, 0<h y)
    (hH : ∀ x : interiorStrictChamber (Ioo l u) (n+1),
      0 < Stochastic.ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x ∧
      Stochastic.ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x < ∞)
    (g : Fin (n+1) → ℝ → ℝ)
    (hDet : ∀ x : interiorStrictChamber (Ioo l u) (n+1), ENNReal.ofReal (evaluationDeterminant g x.val) =
      Stochastic.ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x)
    {c : ℝ} (hc : c∈Ioo l u)
    (hg : ∀ i, ∀ᵐ z ∂(volume : Measure ℝ).restrict (Ioo l c), DifferentiableAt ℝ (g i) z) :
    ∃ hbar : (Fin (n+1) → ℝ) → ℝ≥0∞, Measurable hbar ∧ (∀ y, hbar y.val=h y) ∧
      let w (y : Fin (n+1) → ℝ) :=
        (∏ i, Stochastic.ScalarStartLaw.actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1 (y i))*hbar y
      Measurable w ∧ (∀ y∈interiorStrictChamber (Ioo l u) (n+1), 0<w y) ∧
      ∀ᵐ y ∂(volume : Measure (Fin (n+1) → ℝ)).restrict (interiorStrictChamber (Ioo l c) (n+1)),
        (w y).toReal=(Matrix.of fun i j => deriv (g i) (y j)).det := by
  obtain ⟨hbar,hbarM,hAgree,hw,hp,hBoxes⟩ :=
    exists_equalFiniteMixed_literal_box_density R hlu h hh hpos hH g hDet
  refine ⟨hbar,hbarM,hAgree,hw,hp,?_⟩
  apply ae_strict_band_of_ae_separated_boxes
  intro A B hab hsep hA hB
  have hAI (i) : (A i : ℝ)∈Ioo l u := ⟨(hA i).1,(hA i).2.trans hc.2⟩
  have hBI (i) : (B i : ℝ)∈Ioo l u := ⟨(hB i).1,(hB i).2.trans hc.2⟩
  have hG := ae_coordinate_differentiable_on_band g hg
  have hLocal : ∀ᵐ y ∂(volume : Measure (Fin (n+1) → ℝ)),
      y∈coordinateBoxIoo (fun i => (A i : ℝ)) (fun i => (B i : ℝ)) →
        ∀ i j, DifferentiableAt ℝ (g i) (y j) := by
    filter_upwards [hG] with y hy hY
    apply hy
    intro j
    exact ⟨(hA j).1.trans (hY j (mem_univ j)).1,(hY j (mem_univ j)).2.trans (hB j).2⟩
  exact ((hBoxes (fun i => (A i : ℝ)) (fun i => (B i : ℝ)) (fun i => (hab i).le)
    hsep hAI hBI).2.2) hLocal

end InterlacingDiffusions
