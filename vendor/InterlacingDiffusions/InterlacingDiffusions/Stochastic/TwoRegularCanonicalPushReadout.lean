module

public import InterlacingDiffusions.Stochastic.CanonicalContactGapPushReadout
public import InterlacingDiffusions.Stochastic.MeasurableCanonicalFullLaw
public import InterlacingDiffusions.Stochastic.TwoRegularInitialContactReflectedAttachment

/-! The joint continuous position law identifies both physical pushes
and the original drivers at two regular reflecting endpoints. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1300000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic

open TwoRegularJointRandomStage PositiveTimePathLaw

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Preorder κ]

local notation "Pair" => (ι → ℝ) × (κ → ℝ)
local notation "Path" => C(ℝ≥0,ReflectedPathValues ι κ)
local notation "Obs" => canonicalReflectedPositions (ι := ι) (κ := κ)
local notation "PushPath" => C(ℝ≥0,(ι → ℝ) × (ι → ℝ))

variable {a b : ℝ → ℝ} {l u : ℝ}

private theorem twoRegular_coefficients (E : ScalarTwoRegularExtension a b l u) :
    ContinuousOn a (Icc l u) ∧ ContinuousOn b (Icc l u) :=
  ⟨(E.regular.diffusion.continuousOn.mono (subset_univ _)).congr
      (fun _ hx => (E.diffusion_eq hx).symm),
    (E.regular.drift.mono (subset_univ _)).congr
      (fun _ hx => (E.drift_eq hx).symm)⟩

private theorem twoRegularContactGaps_separated
    (hlu : l < u) (w : InterlacingWallIndices ι κ) (i : ι) (z : Pair)
    (hStrict : StrictMono z.2) (hInterior : ∀ j, z.2 j ∈ Ioo l u)
    (hL : twoRegularLowerContactGap w l i z = 0) (hU : twoRegularUpperContactGap w u i z = 0) :
    False := by
  rcases (twoRegularLowerContactGap_zero_iff w l i z).mp hL with ⟨j,hj,hL⟩ | ⟨_,hL⟩
  · rcases (twoRegularUpperContactGap_zero_iff w u i z).mp hU with ⟨k,hk,hU⟩ | ⟨_,hU⟩
    · exact (hStrict (w.ordered i j k hj hk)).ne (hL.symm.trans hU)
    · exact (hInterior j).2.ne (hL.symm.trans hU)
  · rcases (twoRegularUpperContactGap_zero_iff w u i z).mp hU with ⟨k,_,hU⟩ | ⟨_,hU⟩
    · exact (hInterior k).1.ne (hL.symm.trans hU)
    · exact hlu.ne (hL.symm.trans hU)

/-- Both moving and both physical wall contacts enter the corresponding
signed position meshes for the original individual pushes. -/
theorem canonicalTwoRegularReflectedSDER_contactMesh_limits
    (E : ScalarTwoRegularExtension a b l u) (hlu : l < u) (w : InterlacingWallIndices ι κ)
    (ν : Measure Path) [IsProbabilityMeasure ν]
    (hSDER : HasCanonicalTwoRegularReflectedSDER ν a b l u w)
    (hStrict : ∀ᵐ (p : Path) ∂ν, ∀ t : ℝ≥0, StrictMono (p t).1.2 ∧ ∀ j, (p t).1.2 j ∈ Ioo l u)
    (hNoContact : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ),
      ∀ᵐ (p : Path) ∂ν, (p t).1.1 i ≠ (p t).1.2 j)
    (hNoWall : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι),
      ∀ᵐ (p : Path) ∂ν, (p t).1.1 i ≠ l ∧ (p t).1.1 i ≠ u)
    (i : ι) (T : ℝ≥0) :
    CanonicalPairGapMeshLimit ν 1 i (twoRegularLowerContactGap w l i) T (fun p => (p T).2.1 i) ∧
    CanonicalPairGapMeshLimit ν (-1) i (twoRegularUpperContactGap w u i) T (fun p => (p T).2.2.1 i) := by
  apply canonicalContactSDER_pairGapMesh_limits ν (twoRegularLowerContactGap w l)
    (twoRegularUpperContactGap w u) ((hasCanonicalContactSDER_twoRegular_iff w ν).mpr hSDER)
    (twoRegular_coefficients E).2 i _ _ _ T
  · exact hStrict.mono fun p hp t => twoRegularContactGaps_separated hlu w i (p t).1 (hp t).1 (hp t).2
  · intro t ht
    filter_upwards [ae_all_iff.mpr (hNoContact t ht i),hNoWall t ht i] with p hP hWall he
    rcases (twoRegularLowerContactGap_zero_iff w l i (p t).1).mp he with ⟨j,_,hj⟩ | ⟨_,hL⟩
    · exact hP j hj
    · exact hWall.1 hL
  · intro t ht
    filter_upwards [ae_all_iff.mpr (hNoContact t ht i),hNoWall t ht i] with p hP hWall he
    rcases (twoRegularUpperContactGap_zero_iff w u i (p t).1).mp he with ⟨j,_,hj⟩ | ⟨_,hU⟩
    · exact hP j hj
    · exact hWall.2 hU

/-- A measurable family of two-wall position laws determines a
measurable family of the full canonical laws. -/
theorem measurable_twoRegularCanonicalReflectedLaw_of_position_law
    {A : Type*} [MeasurableSpace A]
    (E : ScalarTwoRegularExtension a b l u) (hlu : l < u) (w : InterlacingWallIndices ι κ)
    (ν : A → Measure Path) [∀ x, IsProbabilityMeasure (ν x)]
    (hSDER : ∀ x, HasCanonicalTwoRegularReflectedSDER (ν x) a b l u w)
    (hStrict : ∀ x, ∀ᵐ (p : Path) ∂ν x, ∀ t : ℝ≥0,
      StrictMono (p t).1.2 ∧ ∀ j, (p t).1.2 j ∈ Ioo l u)
    (hNoContact : ∀ x (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ),
      ∀ᵐ (p : Path) ∂ν x, (p t).1.1 i ≠ (p t).1.2 j)
    (hNoWall : ∀ x (t : ℝ≥0), 0 < t → ∀ (i : ι),
      ∀ᵐ (p : Path) ∂ν x, (p t).1.1 i ≠ l ∧ (p t).1.1 i ≠ u)
    (hPos : Measurable (fun x => (ν x).map Obs)) : Measurable ν := by
  obtain ⟨ha,hb⟩ := twoRegular_coefficients E
  have hPositive (x : ℝ) (hx : x ∈ Icc l u) : 0 < a x :=
    E.diffusion_eq hx ▸ E.regular.positive x (mem_univ x)
  apply measurable_canonicalReflectedLaw_of_positionAndPushReadout measurableSet_Icc ha hb hPositive ν
    (measurable_canonicalPositionAndPushReadout_of_gapMesh (twoRegularLowerContactGap w l)
      (twoRegularUpperContactGap w u) ν (fun x => canonicalTwoRegularReflectedSDER_contactMesh_limits
        E hlu w (ν x) (hSDER x) (hStrict x) (hNoContact x) (hNoWall x)) hPos)
  intro x i
  obtain ⟨hB,hInd,hKa,hKc,hIn,hEq,_,_⟩ := hSDER x i
  exact ⟨hB,hInd,hKa,hKc,hIn.mono (fun _ hp t => (hp t).1),hEq⟩

/-- If the two-wall position laws agree, a single Borel path map reads
both original continuous pushes from either canonical positioning. -/
theorem exists_common_measurable_twoRegularCanonicalPushPaths_readout
    (E : ScalarTwoRegularExtension a b l u) (hlu : l < u) (w : InterlacingWallIndices ι κ)
    (P Q : Measure Path) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : HasCanonicalTwoRegularReflectedSDER P a b l u w)
    (hQ : HasCanonicalTwoRegularReflectedSDER Q a b l u w)
    (hStrictP : ∀ᵐ (p : Path) ∂P, ∀ t : ℝ≥0,
      StrictMono (p t).1.2 ∧ ∀ j, (p t).1.2 j ∈ Ioo l u)
    (hStrictQ : ∀ᵐ (p : Path) ∂Q, ∀ t : ℝ≥0,
      StrictMono (p t).1.2 ∧ ∀ j, (p t).1.2 j ∈ Ioo l u)
    (hNoContactP : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ),
      ∀ᵐ (p : Path) ∂P, (p t).1.1 i ≠ (p t).1.2 j)
    (hNoContactQ : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ),
      ∀ᵐ (p : Path) ∂Q, (p t).1.1 i ≠ (p t).1.2 j)
    (hNoWallP : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι),
      ∀ᵐ (p : Path) ∂P, (p t).1.1 i ≠ l ∧ (p t).1.1 i ≠ u)
    (hNoWallQ : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι),
      ∀ᵐ (p : Path) ∂Q, (p t).1.1 i ≠ l ∧ (p t).1.1 i ≠ u)
    (hPos : P.map Obs = Q.map Obs) :
    ∃ G : C(ℝ≥0,Pair) → PushPath, Measurable G ∧ G ∘ Obs =ᵐ[P] canonicalReflectedPushPaths ∧
      G ∘ Obs =ᵐ[Q] canonicalReflectedPushPaths :=
  exists_common_measurable_canonicalPushPaths_readout_of_gapMesh (twoRegularLowerContactGap w l)
    (twoRegularUpperContactGap w u) P Q
    (canonicalTwoRegularReflectedSDER_contactMesh_limits E hlu w P hP hStrictP hNoContactP hNoWallP)
    (canonicalTwoRegularReflectedSDER_contactMesh_limits E hlu w Q hQ hStrictQ hNoContactQ hNoWallQ) hPos

/-- The joint position law identifies both original two-wall push paths
and the original upper Brownian paths in the full canonical law. -/
theorem canonicalTwoRegularReflectedSDER_law_eq_of_position_law
    (E : ScalarTwoRegularExtension a b l u) (hlu : l < u) (w : InterlacingWallIndices ι κ)
    (P Q : Measure Path) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : HasCanonicalTwoRegularReflectedSDER P a b l u w)
    (hQ : HasCanonicalTwoRegularReflectedSDER Q a b l u w)
    (hStrictP : ∀ᵐ (p : Path) ∂P, ∀ t : ℝ≥0,
      StrictMono (p t).1.2 ∧ ∀ j, (p t).1.2 j ∈ Ioo l u)
    (hStrictQ : ∀ᵐ (p : Path) ∂Q, ∀ t : ℝ≥0,
      StrictMono (p t).1.2 ∧ ∀ j, (p t).1.2 j ∈ Ioo l u)
    (hNoContactP : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ),
      ∀ᵐ (p : Path) ∂P, (p t).1.1 i ≠ (p t).1.2 j)
    (hNoContactQ : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ),
      ∀ᵐ (p : Path) ∂Q, (p t).1.1 i ≠ (p t).1.2 j)
    (hNoWallP : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι),
      ∀ᵐ (p : Path) ∂P, (p t).1.1 i ≠ l ∧ (p t).1.1 i ≠ u)
    (hNoWallQ : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι),
      ∀ᵐ (p : Path) ∂Q, (p t).1.1 i ≠ l ∧ (p t).1.1 i ≠ u)
    (hPos : P.map Obs = Q.map Obs) : P = Q := by
  let : MeasurableSpace Bool := ⊥
  let ν (side : Bool) := cond side P Q
  let (side : Bool) : IsProbabilityMeasure (ν side) := by
    cases side
    · exact inferInstanceAs (IsProbabilityMeasure Q)
    · exact inferInstanceAs (IsProbabilityMeasure P)
  have hPositions : Measurable (fun side => (ν side).map Obs) := by
    have hEq : (fun side => (ν side).map Obs) = fun _ => P.map Obs := by
      funext side
      cases side
      · exact hPos.symm
      · rfl
    rw [hEq]
    exact measurable_const
  have hMeas := measurable_twoRegularCanonicalReflectedLaw_of_position_law E hlu w ν
    (fun side => Bool.rec hQ hP side) (fun side => Bool.rec hStrictQ hStrictP side)
    (fun side => Bool.rec hNoContactQ hNoContactP side) (fun side => Bool.rec hNoWallQ hNoWallP side) hPositions
  ext A hA
  have hEval : Measurable[⊥] (fun side : Bool => ν side A) := (Measure.measurable_coe hA).comp hMeas
  obtain ⟨value,hValue⟩ := eq_const_of_measurable_bot hEval
  exact (congrFun hValue true).trans (congrFun hValue false).symm

end InterlacingDiffusions.Stochastic
