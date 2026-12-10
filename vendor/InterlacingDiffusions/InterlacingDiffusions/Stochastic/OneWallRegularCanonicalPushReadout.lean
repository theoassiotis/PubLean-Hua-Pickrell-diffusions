module

public import InterlacingDiffusions.Stochastic.CanonicalContactGapPushReadout
public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalSDER
public import InterlacingDiffusions.Stochastic.MeasurableCanonicalFullLaw

/-! In the regular-wall canonical equation the individual moving and
exposed physical-wall regulators are read from joint position meshes. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 2100000

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
open InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Preorder κ]

local notation "Pair" => (ι → ℝ) × (κ → ℝ)
local notation "Path" => C(ℝ≥0,ReflectedPathValues ι κ)
local notation "PP" => C(ℝ≥0,Pair)

omit [Fintype ι] [Fintype κ] in
private theorem oneWallContactGaps_separated
    {I : Set ℝ} {isLower : Bool} {wall : ℝ}
    (w : InterlacingWallIndices ι κ) (i : ι) (z : Pair)
    (hwall : wall ∉ I) (hI : ∀ j, z.2 j ∈ I) (hStrict : StrictMono z.2)
    (hl : oneWallLowerContactGap w isLower wall i z = 0)
    (hu : oneWallUpperContactGap w isLower wall i z = 0) : False := by
  rcases (oneWallLowerContactGap_zero_iff w isLower wall i z).mp hl with
    ⟨j,hj,hL⟩ | ⟨hLeft,_,hL⟩
  · rcases (oneWallUpperContactGap_zero_iff w isLower wall i z).mp hu with
      ⟨k,hk,hU⟩ | ⟨_,_,hU⟩
    · exact ((hStrict (w.ordered i j k hj hk)).ne) (hL.symm.trans hU)
    · exact hwall (hL.symm.trans hU ▸ hI j)
  · rcases (oneWallUpperContactGap_zero_iff w isLower wall i z).mp hu with
      ⟨k,_,hU⟩ | ⟨hRight,_,_⟩
    · exact hwall (hU.symm.trans hL ▸ hI k)
    · exact Bool.noConfusion (hLeft.symm.trans hRight)

/-- Both original push coordinates are identifiable by position meshes
even when one support is the exposed physical wall. -/
theorem canonicalOneWallReflectedSDER_contactMesh_limits
    (ν : Measure Path) [IsProbabilityMeasure ν] {a b : ℝ → ℝ} {I : Set ℝ}
    (w : InterlacingWallIndices ι κ) {isLower : Bool} {wall : ℝ}
    (hSDER : HasCanonicalOneWallReflectedSDER ν a b I w isLower wall)
    (hb : ContinuousOn b (insert wall I)) (hwall : wall ∉ I)
    (hLower : ∀ᵐ (p : Path) ∂ν, ∀ t : ℝ≥0, StrictMono (p t).1.2 ∧ ∀ j, (p t).1.2 j ∈ I)
    (hNoCross : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ),
      ∀ᵐ (p : Path) ∂ν, (p t).1.1 i ≠ (p t).1.2 j)
    (hNoWall : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι), ∀ᵐ (p : Path) ∂ν, (p t).1.1 i ≠ wall)
    (i : ι) (T : ℝ≥0) :
    CanonicalPairGapMeshLimit ν 1 i (oneWallLowerContactGap w isLower wall i) T
      (fun p => (p T).2.1 i) ∧
    CanonicalPairGapMeshLimit ν (-1) i (oneWallUpperContactGap w isLower wall i) T
      (fun p => (p T).2.2.1 i) := by
  let lower (i : ι) := oneWallLowerContactGap w isLower wall i
  let upper (i : ι) := oneWallUpperContactGap w isLower wall i
  have hContact : HasCanonicalContactSDER ν a b (insert wall I)
      (fun i => (lower i).comp canonicalReflectedPair) (fun i => (upper i).comp canonicalReflectedPair) := by
    intro i
    obtain ⟨hB,hInd,hKa,hKc,hIn,hEq,hL,hU⟩ := hSDER i
    exact ⟨hB,hInd,hKa,hKc,hIn,hEq,
      hL.mono (fun p hp => ⟨hp.1,hp.2.1,hp.2.2.mono fun t ht =>
        (oneWallLowerContactGap_zero_iff w isLower wall i (p t).1).mpr ht⟩),
      hU.mono (fun p hp => ⟨hp.1,hp.2.1,hp.2.2.mono fun t ht =>
        (oneWallUpperContactGap_zero_iff w isLower wall i (p t).1).mpr ht⟩)⟩
  apply canonicalContactSDER_pairGapMesh_limits ν lower upper hContact hb i _ _ _ T
  · exact hLower.mono fun p hp t =>
      oneWallContactGaps_separated w i (p t).1 hwall (hp t).2 (hp t).1
  · intro t ht
    filter_upwards [ae_all_iff.mpr (hNoCross t ht i),hNoWall t ht i] with p hP hWall he
    rcases (oneWallLowerContactGap_zero_iff w isLower wall i (p t).1).mp he with ⟨j,_,hj⟩ | ⟨_,_,hL⟩
    · exact hP j hj
    · exact hWall hL
  · intro t ht
    filter_upwards [ae_all_iff.mpr (hNoCross t ht i),hNoWall t ht i] with p hP hWall he
    rcases (oneWallUpperContactGap_zero_iff w isLower wall i (p t).1).mp he with ⟨j,_,hj⟩ | ⟨_,_,hU⟩
    · exact hP j hj
    · exact hWall hU

local notation "Obs" => canonicalReflectedPositions (ι := ι) (κ := κ)
local notation "PushPair" => (ι → ℝ) × (ι → ℝ)
local notation "PushPath" => C(ℝ≥0,PushPair)

variable {A : Type*} [MeasurableSpace A]

/-- A finite vector of regulator values can be adjoined to the continuous
position law measurably, using only the Borel law of those positions. -/
theorem measurable_oneWallCanonicalPositionAndPushReadout
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (w : InterlacingWallIndices ι κ) {isLower : Bool} {wall : ℝ}
    (D : ScalarRegularEndpointLimits a b I wall) (ν : A → Measure Path)
    [∀ x, IsProbabilityMeasure (ν x)]
    (hSDER : ∀ x, HasCanonicalOneWallReflectedSDER (ν x) a b I w isLower wall)
    (hStrict : ∀ x, ∀ᵐ (p : Path) ∂ν x, ∀ t : ℝ≥0,
      StrictMono (p t).1.2 ∧ ∀ j, (p t).1.2 j ∈ I)
    (hNoContact : ∀ x (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ),
      ∀ᵐ (p : Path) ∂ν x, (p t).1.1 i ≠ (p t).1.2 j)
    (hNoWall : ∀ x (t : ℝ≥0), 0 < t → ∀ (i : ι), ∀ᵐ (p : Path) ∂ν x, (p t).1.1 i ≠ wall)
    (hPos : Measurable (fun x => (ν x).map (fun (p : Path) => canonicalReflectedPositions p)))
    (S : Finset ℝ≥0) :
    Measurable (fun x => (ν x).map (fun p : Path =>
      (canonicalReflectedPositions p,
        fun v : Bool × ι × S => canonicalPushAt v.1 v.2.1 v.2.2.val p))) :=
  measurable_canonicalPositionAndPushReadout_of_gapMesh (oneWallLowerContactGap w isLower wall)
    (oneWallUpperContactGap w isLower wall) ν
    (fun x => canonicalOneWallReflectedSDER_contactMesh_limits (ν x) w (hSDER x)
      (D.continuousOn_insertWall R).2 D.endpoint_outside (hStrict x) (hNoContact x) (hNoWall x)) hPos S

/-- When two genuine regular-wall laws have the same position law, both
individual continuous push paths have a common Borel readout. -/
theorem exists_common_measurable_oneWallCanonicalPushPaths_readout
    {a b : ℝ → ℝ} {I : Set ℝ} (reg : ScalarDiffusionRegularOn a b I)
    (w : InterlacingWallIndices ι κ) {isLower : Bool} {wall : ℝ}
    (D : ScalarRegularEndpointLimits a b I wall)
    (R S : Measure Path) [IsProbabilityMeasure R] [IsProbabilityMeasure S]
    (hSDER : HasCanonicalOneWallReflectedSDER R a b I w isLower wall)
    (hSDERS : HasCanonicalOneWallReflectedSDER S a b I w isLower wall)
    (hStrict : ∀ᵐ (p : Path) ∂R, ∀ t : ℝ≥0, StrictMono (p t).1.2 ∧ ∀ j, (p t).1.2 j ∈ I)
    (hStrictS : ∀ᵐ (p : Path) ∂S, ∀ t : ℝ≥0, StrictMono (p t).1.2 ∧ ∀ j, (p t).1.2 j ∈ I)
    (hNoCross : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ),
      ∀ᵐ (p : Path) ∂R, (p t).1.1 i ≠ (p t).1.2 j)
    (hNoCrossS : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ),
      ∀ᵐ (p : Path) ∂S, (p t).1.1 i ≠ (p t).1.2 j)
    (hNoWall : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι),
      ∀ᵐ (p : Path) ∂R, (p t).1.1 i ≠ wall)
    (hNoWallS : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι),
      ∀ᵐ (p : Path) ∂S, (p t).1.1 i ≠ wall)
    (hPos : R.map Obs = S.map Obs) :
    ∃ G : PP → PushPath, Measurable G ∧ G ∘ Obs =ᵐ[R] canonicalReflectedPushPaths ∧
      G ∘ Obs =ᵐ[S] canonicalReflectedPushPaths :=
  exists_common_measurable_canonicalPushPaths_readout_of_gapMesh (oneWallLowerContactGap w isLower wall)
    (oneWallUpperContactGap w isLower wall) R S
    (canonicalOneWallReflectedSDER_contactMesh_limits R w hSDER
      (D.continuousOn_insertWall reg).2 D.endpoint_outside hStrict hNoCross hNoWall)
    (canonicalOneWallReflectedSDER_contactMesh_limits S w hSDERS
      (D.continuousOn_insertWall reg).2 D.endpoint_outside hStrictS hNoCrossS hNoWallS) hPos

/-- The original physical-wall push is included when recovering the full
one-wall law, and the inverse volatility uses its actual endpoint value. -/
theorem measurable_oneWallCanonicalReflectedLaw_of_position_law
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (w : InterlacingWallIndices ι κ) {isLower : Bool} {wall : ℝ}
    (D : ScalarRegularEndpointLimits a b I wall) (ν : A → Measure Path)
    [∀ x, IsProbabilityMeasure (ν x)]
    (hSDER : ∀ x, HasCanonicalOneWallReflectedSDER (ν x) a b I w isLower wall)
    (hStrict : ∀ x, ∀ᵐ (p : Path) ∂ν x, ∀ t : ℝ≥0,
      StrictMono (p t).1.2 ∧ ∀ j, (p t).1.2 j ∈ I)
    (hNoContact : ∀ x (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ),
      ∀ᵐ (p : Path) ∂ν x, (p t).1.1 i ≠ (p t).1.2 j)
    (hNoWall : ∀ x (t : ℝ≥0), 0 < t → ∀ (i : ι), ∀ᵐ (p : Path) ∂ν x, (p t).1.1 i ≠ wall)
    (hPos : Measurable (fun x => (ν x).map (fun (p : Path) => canonicalReflectedPositions p))) :
    Measurable ν := by
  obtain ⟨ha,hb⟩ := D.continuousOn_insertWall R
  have hPositive (u : ℝ) (hu : u ∈ insert wall I) : 0 < a u := by
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact D.positive
    · exact R.positive u hu
  apply measurable_canonicalReflectedLaw_of_positionAndPushReadout (R.isOpen.measurableSet.insert wall)
    ha hb hPositive ν
    (measurable_oneWallCanonicalPositionAndPushReadout R w D ν hSDER hStrict hNoContact hNoWall hPos)
  intro x i
  obtain ⟨hB,hInd,hKa,hKc,hIn,hEq,_,_⟩ := hSDER x i
  exact ⟨hB,hInd,hKa,hKc,hIn.mono (fun _ hp t => (hp t).1),hEq⟩

end InterlacingDiffusions.Stochastic
