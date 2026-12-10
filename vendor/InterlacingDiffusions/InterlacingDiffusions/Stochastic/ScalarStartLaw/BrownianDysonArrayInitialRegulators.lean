module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayInitialInterior
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayEntrancePushesMeasurable

/-! Induction over the rows of the actual coalesced Brownian array. The
outside coordinates have one classical wall from zero; the two-wall
coordinates use the integrable accumulated pushes of the previous row. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open InterlacingDiffusions.Reflection InterlacingDiffusions.Multilevel
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence

attribute [local instance] constructedBrownianDriverMeasure_probability

local notation "Driver" N => ConstructedBrownianDriverSpace (BrownianGTDriverIndex N)
local notation "P" N => constructedBrownianDriverMeasure (BrownianGTDriverIndex N)
local notation "w" n => InterlacingWallIndices.unequal (n+1)

/-- The classical time-zero regulators and both original contact measures
of an upper coordinate, with the orientation of the printed array. -/
structure CoincidentUpperCoordinate (N : ℕ) (c : ℝ) (n : ℕ) (i : Fin (n+2)) (T : ℝ≥0) where
  pushes : CoincidentCoordinateRegulators N c (n+1) i T
  lower_contact : ∀ᵐ p ∂P N, ∀ᵐ t ∂(pushes.lower p).measure,
    MultilevelRowContact ((w n).lower i) none (coincidentRow N c n t p)
      (coincidentRow N c (n+1) t p i)
  upper_contact : ∀ᵐ p ∂P N, ∀ᵐ t ∂(pushes.upper p).measure,
    MultilevelRowContact ((w n).upper i) none (coincidentRow N c n t p)
      (coincidentRow N c (n+1) t p i)

set_option maxHeartbeats 1000000 in
private theorem first_coordinate (N : ℕ) (c : ℝ) (n : ℕ) (hn : n < N) (T : ℝ≥0) :
    Nonempty (CoincidentUpperCoordinate N c n 0 T) := by
  let D (p : Driver N) := closedGTStep (coincidentInputs N c p) n
  let S (p : Driver N) := upperWallSolution ((D p).input 0) ((D p).walls 0) ((D p).initial 0).1
  let Z : StieltjesFunction ℝ≥0 := 0
  have hPath (p : Driver N) (t : ℝ≥0) : (S p).path t = coincidentRow N c (n+1) t p 0 := by
    change upperPath ((D p).input 0) ((D p).walls 0) t = closedGTMap (coincidentInputs N c p) (n+1) 0 t
    rw [closedGTMap_succ,closedUnequalReflection_zeroIndex]
  have hPush (p : Driver N) (t : ℝ≥0) : (S p).push t = coincidentEdgeUpperPush N c n t p := rfl
  let R : CoincidentCoordinateRegulators N c (n+1) 0 T :=
    { lower := fun _ => Z
      upper := fun p => (S p).push
      continuous_lower := fun _ => continuous_const
      continuous_upper := fun p => (S p).continuous_push
      lower_zero := fun _ => rfl
      upper_zero := fun p => (S p).push_zero
      terminal_integrable := by
        change Integrable (fun p => 0 + (S p).push T) (P N)
        simpa only [zero_add,hPush] using integrable_coincidentEdgeUpperPush N c hn T
      decomposition := Eventually.of_forall fun p t => by
        change coincidentRow N c (n+1) t p 0 = (D p).input 0 t + 0 - (S p).push t
        rw [← hPath,add_zero]
        exact (S p).decomposition t
      restart := by
        intro s G hG
        let H := constructedBrownianGTDriver_shiftedBasis N s.val
        obtain ⟨K⟩ := G.exists_stieltjesPushReadout n hn 0 H.null_initial
        filter_upwards [K.readout,coincidentEdgeUpperPush_restart N c s n hn G hG K] with p hK hR t
        rw [← (hK t).1,← (hK t).2,(hR t).1,(hR t).2,hPush,hPush]
        exact ⟨by simp [Z],rfl⟩ }
  refine ⟨⟨R,Eventually.of_forall fun p => ?_,Eventually.of_forall fun p => ?_⟩⟩
  · change ∀ᵐ _t ∂Z.measure, _
    simp [Z,StieltjesFunction.measure_zero]
  · have h := ae_contact_of_noncontact_null (S p).push.measure (S p).path ((D p).walls 0)
      (S p).upper_bound (S p).contact
    filter_upwards [h] with t ht
    refine Or.inl ⟨0,?_,?_⟩
    · simpa using InterlacingWallIndices.unequal_upper_castSucc (n := n+1) (0 : Fin (n+1))
    · rw [← hPath,ht]
      rfl

set_option maxHeartbeats 1000000 in
private theorem last_coordinate (N : ℕ) (c : ℝ) (n : ℕ) (hn : n < N) (T : ℝ≥0) :
    Nonempty (CoincidentUpperCoordinate N c n (Fin.last (n+1)) T) := by
  let D (p : Driver N) := closedGTStep (coincidentInputs N c p) n
  let i := Fin.last (n+1)
  let j := Fin.last n
  let S (p : Driver N) := lowerWallSolution ((D p).input i) ((D p).walls j) (by
    simpa only [InterlacingDiffusions.upper,j,i,Fin.succ_last] using ((D p).initial j).2)
  let Z : StieltjesFunction ℝ≥0 := 0
  have hPath (p : Driver N) (t : ℝ≥0) : (S p).path t = coincidentRow N c (n+1) t p i := by
    change lowerPath ((D p).input i) ((D p).walls j) t = closedGTMap (coincidentInputs N c p) (n+1) i t
    rw [closedGTMap_succ,closedUnequalReflection_last]
  have hPush (p : Driver N) (t : ℝ≥0) : (S p).push t = coincidentEdgeLowerPush N c n t p := rfl
  let R : CoincidentCoordinateRegulators N c (n+1) i T :=
    { lower := fun p => (S p).push
      upper := fun _ => Z
      continuous_lower := fun p => (S p).continuous_push
      continuous_upper := fun _ => continuous_const
      lower_zero := fun p => (S p).push_zero
      upper_zero := fun _ => rfl
      terminal_integrable := by
        change Integrable (fun p => (S p).push T + 0) (P N)
        simpa only [add_zero,hPush] using integrable_coincidentEdgeLowerPush N c hn T
      decomposition := Eventually.of_forall fun p t => by
        change coincidentRow N c (n+1) t p i = (D p).input i t + (S p).push t - 0
        rw [← hPath,sub_zero]
        exact (S p).decomposition t
      restart := by
        intro s G hG
        let H := constructedBrownianGTDriver_shiftedBasis N s.val
        obtain ⟨K⟩ := G.exists_stieltjesPushReadout n hn i H.null_initial
        filter_upwards [K.readout,coincidentEdgeLowerPush_restart N c s n hn G hG K] with p hK hR t
        rw [← (hK t).1,← (hK t).2,(hR t).1,(hR t).2,hPush,hPush]
        exact ⟨rfl,by simp [Z]⟩ }
  refine ⟨⟨R,Eventually.of_forall fun p => ?_,Eventually.of_forall fun p => ?_⟩⟩
  · have h := ae_contact_of_noncontact_null (S p).push.measure ((D p).walls j) (S p).path
      (S p).lower_bound (S p).contact
    filter_upwards [h] with t ht
    refine Or.inl ⟨j,?_,?_⟩
    · simpa only [i,j,Fin.succ_last] using InterlacingWallIndices.unequal_lower_succ (Fin.last n)
    · rw [← hPath,← ht]
      rfl
  · change ∀ᵐ _t ∂Z.measure, _
    simp [Z,StieltjesFunction.measure_zero]

private theorem wall_variation_measurable (N : ℕ) (c : ℝ) (s : PositiveBrownianTime)
    (m : ℕ) (hm : m < N) (j : Fin (m+1))
    (G : CoincidentRestartArray N c s)
    (hG : ∀ᵐ p ∂P N, ∀ k ≤ N, ∀ t, (G.ref k).path t p = coincidentRow N c k (s.val+t) p)
    (R : CoincidentIntervalRestart N c s (m+1) j G) (d : ℝ≥0) :
    AEStronglyMeasurable (intervalWallVariation R.lowerPush R.upperPush d) (P N) := by
  have L := aestronglyMeasurable_coincidentRestart_totalPush N c s m hm G hG j.castSucc d
  have U := aestronglyMeasurable_coincidentRestart_totalPush N c s m hm G hG j.succ d
  refine (L.add U).congr ?_
  filter_upwards [R.readout 0,R.readout 2] with p hl hu
  have h0 := hl d
  have h2 := hu d
  change R.lowerPush 0 p d = (G.ref (m+1)).lowerPush d p j.castSucc ∧
    R.upperPush 0 p d = (G.ref (m+1)).upperPush d p j.castSucc at h0
  change R.lowerPush 2 p d = (G.ref (m+1)).lowerPush d p j.succ ∧
    R.upperPush 2 p d = (G.ref (m+1)).upperPush d p j.succ at h2
  change ((G.ref (m+1)).lowerPush d p j.castSucc + (G.ref (m+1)).upperPush d p j.castSucc) +
    ((G.ref (m+1)).lowerPush d p j.succ + (G.ref (m+1)).upperPush d p j.succ) =
    R.lowerPush 0 p d + R.upperPush 0 p d + R.lowerPush 2 p d + R.upperPush 2 p d
  rw [h0.1,h0.2,h2.1,h2.2]
  ring

set_option maxHeartbeats 1300000 in
private theorem interior_coordinate (N : ℕ) (c : ℝ) (m : ℕ) (hm : m+1 < N)
    (j : Fin (m+1)) (T : ℝ≥0) (hT : 0 < T)
    (L : CoincidentUpperCoordinate N c m j.castSucc T)
    (U : CoincidentUpperCoordinate N c m j.succ T) :
    Nonempty (CoincidentUpperCoordinate N c (m+1) j.castSucc.succ T) := by
  obtain ⟨Q,R,hL,hU⟩ := exists_coincidentInteriorRegulators_of_wallRegulators N c (m+1) hm
    j T hT L.pushes U.pushes (fun s => wall_variation_measurable N c s m
      ((Nat.lt_succ_self m).trans hm) j)
  refine ⟨⟨R,?_,?_⟩⟩
  · filter_upwards [Q.solution] with p hp
    obtain ⟨S,hP,hLS,hUS,_,_⟩ := hp
    rw [hL,← hLS]
    filter_upwards [S.ae_lower_contact] with t ht
    refine Or.inl ⟨j.castSucc,by simp,?_⟩
    rw [hP,coincidentInteriorWallData_path] at ht
    exact ht
  · filter_upwards [Q.solution] with p hp
    obtain ⟨S,hP,hLS,hUS,_,_⟩ := hp
    rw [hU,← hUS]
    filter_upwards [S.ae_upper_contact] with t ht
    refine Or.inl ⟨j.succ,?_,?_⟩
    · rw [Fin.succ_castSucc,InterlacingWallIndices.unequal_upper_castSucc]
    · rw [hP,coincidentInteriorWallData_path] at ht
      exact ht

/-- Every nonbottom coordinate has genuine initial-contact regulators with
finite expected variation on any prescribed compact horizon. -/
theorem exists_coincidentUpperCoordinate (N : ℕ) (c : ℝ) (T : ℝ≥0) (hT : 0 < T) :
    ∀ n < N, ∀ i : Fin (n+2), Nonempty (CoincidentUpperCoordinate N c n i T) := by
  intro n
  induction n with
  | zero =>
    intro hn i
    refine Fin.cases (first_coordinate N c 0 hn T) (fun j => ?_) i
    refine Fin.lastCases ?_ (fun k => Fin.elim0 k) j
    simpa only [Fin.succ_last] using last_coordinate N c 0 hn T
  | succ n ih =>
    intro hn i
    refine Fin.cases (first_coordinate N c (n+1) hn T) (fun k => ?_) i
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simpa only [Fin.succ_last] using last_coordinate N c (n+1) hn T
    · obtain ⟨L⟩ := ih ((Nat.lt_succ_self n).trans hn) j.castSucc
      obtain ⟨U⟩ := ih ((Nat.lt_succ_self n).trans hn) j.succ
      exact interior_coordinate N c n hn j T hT L U

end InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence
