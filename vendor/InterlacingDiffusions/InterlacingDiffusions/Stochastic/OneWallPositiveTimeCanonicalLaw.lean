module

public import InterlacingDiffusions.Stochastic.PositiveTimeCanonicalSDER
public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalLawUnique
public import InterlacingDiffusions.Stochastic.OneWallCenteredCanonicalSDERRestart

/-! Attach the original one-wall restart laws on the positive-time carrier. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option maxRecDepth 1600

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Preorder κ]

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

local notation "Pair" => (ι → ℝ) × (κ → ℝ)
local notation "V" => ReflectedPathValues ι κ
local notation "Path" => C(ℝ≥0,V)
local notation "Obs" => canonicalReflectedPositions (ι := ι) (κ := κ)
local notation "hObs" => measurable_canonicalReflectedPositions (ι := ι) (κ := κ)

omit [Fintype ι] in
private theorem isOpen_oneWallCanonicalLowerStrict :
    IsOpen {e : V | StrictMono e.1.2} := by
  have he : {e : V | StrictMono e.1.2} = ⋂ i : κ, ⋂ j : κ, {e : V | i < j → e.1.2 i < e.1.2 j} := by
    ext e
    simp only [Set.mem_ofPred, Set.mem_iInter, StrictMono]
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  by_cases h : i < j
  · have hi : Continuous (fun e : V => e.1.2 i) :=
      (continuous_apply i).comp (continuous_snd.comp continuous_fst)
    have hj : Continuous (fun e : V => e.1.2 j) :=
      (continuous_apply j).comp (continuous_snd.comp continuous_fst)
    simpa only [h,true_implies] using isOpen_lt hi hj
  · simp only [h,false_implies,Set.ofPred_true,isOpen_univ]

/-- The data needed to identify full one-wall restart laws from positions. -/
structure OneWallCanonicalContinuation (ν : Measure Path) [IsProbabilityMeasure ν]
    (a b : ℝ → ℝ) (I : Set ℝ) (w : InterlacingWallIndices ι κ)
    (isLower : Bool) (wall : ℝ) : Prop where
  sder : HasCanonicalOneWallReflectedSDER ν a b I w isLower wall
  strictLower : ∀ᵐ p ∂ν, ∀ t : ℝ≥0, StrictMono (p t).1.2 ∧ ∀ j, (p t).1.2 j ∈ I
  noContact : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ), ∀ᵐ p ∂ν, (p t).1.1 i ≠ (p t).1.2 j
  noWall : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι), ∀ᵐ p ∂ν, (p t).1.1 i ≠ wall

omit [Fintype ι] in
private theorem isOpen_oneWallLowerInterior (I : Set ℝ) (hI : IsOpen I) :
    IsOpen {e : V | StrictMono e.1.2 ∧ ∀ j, e.1.2 j ∈ I} := by
  have hMem : IsOpen {e : V | ∀ j, e.1.2 j ∈ I} := by
    have h : {e : V | ∀ j, e.1.2 j ∈ I} = ⋂ j : κ, {e : V | e.1.2 j ∈ I} := by
      ext e
      simp only [Set.mem_ofPred, Set.mem_iInter]
    rw [h]
    exact isOpen_iInter_of_finite fun j => hI.preimage ((continuous_apply j).comp
      (continuous_snd.comp continuous_fst))
  exact isOpen_oneWallCanonicalLowerStrict.inter hMem

/-- The original equation and the geometric readouts survive the same restart. -/
theorem OneWallCanonicalContinuation.shift
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {w : InterlacingWallIndices ι κ} {isLower : Bool} {wall : ℝ}
    (D : ScalarRegularEndpointLimits a b I wall) (hLoc : IsLocallyClosed (insert wall I))
    {ν : Measure Path} [IsProbabilityMeasure ν]
    (h : OneWallCanonicalContinuation ν a b I w isLower wall) (s : ℝ≥0)
    (hprob : IsProbabilityMeasure (ν.map (shiftCentered s))) :
    letI := hprob
    OneWallCanonicalContinuation (ν.map (shiftCentered s)) a b I w isLower wall := by
  let := hprob
  have hT : Measurable (shiftCentered (E := Pair) (G := (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) s) :=
    measurable_shiftCentered s
  refine ⟨centeredRestart_hasCanonicalOneWallReflectedSDER R w D hLoc ν s h.sder,?_,?_,?_⟩
  · apply (ae_map_iff hT.aemeasurable
      (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem
        (isOpen_oneWallLowerInterior (ι := ι) (κ := κ) I R.isOpen).isLocallyClosed)).2
    exact h.strictLower.mono fun p hp t => hp (s+t)
  · intro t ht i j
    have he : MeasurableSet {p : Path | (p t).1.1 i ≠ (p t).1.2 j} := (measurableSet_eq_fun
      (((measurable_pi_apply i).comp measurable_fst).comp (measurable_fst.comp (ContinuousMap.measurable_eval t)))
      (((measurable_pi_apply j).comp measurable_snd).comp (measurable_fst.comp (ContinuousMap.measurable_eval t)))).compl
    exact (ae_map_iff hT.aemeasurable he).2 (h.noContact (s+t) (by positivity) i j)
  · intro t ht i
    have he : MeasurableSet {p : Path | (p t).1.1 i ≠ wall} :=
      (measurableSet_eq_fun (((measurable_pi_apply i).comp measurable_fst).comp
        (measurable_fst.comp (ContinuousMap.measurable_eval t))) measurable_const).compl
    exact (ae_map_iff hT.aemeasurable he).2 (h.noWall (s+t) (by positivity) i)

omit [Fintype ι] [Fintype κ] [Preorder κ] in
/-- Restricting at a later cut equals shifting and recentering the earlier
restriction by the elapsed time. -/
theorem restrictCentered_eq_shiftCentered_of_le
    (p : C(PositiveTime,V)) {r s : PositiveTime} (hrs : r.val ≤ s.val) :
    restrictCentered s p = shiftCentered (s.val - r.val) (restrictCentered r p) := by
  apply ContinuousMap.ext
  intro t
  have ht : r.val + ((s.val-r.val)+t) = s.val+t := by
    rw [← add_assoc,add_tsub_cancel_of_le hrs]
  have ht₀ : r.val+(s.val-r.val) = s.val := add_tsub_cancel_of_le hrs
  let atR (u : ℝ≥0) : PositiveTime := ⟨r.val+u,r.property.trans_le (show r.val ≤ r.val+u from le_self_add)⟩
  let atS (u : ℝ≥0) : PositiveTime := ⟨s.val+u,s.property.trans_le (show s.val ≤ s.val+u from le_self_add)⟩
  have hx : p (atR ((s.val-r.val)+t)) = p (atS t) := congrArg p (Subtype.ext ht)
  have hy : p (atR (s.val-r.val)) = p s := congrArg p (Subtype.ext ht₀)
  simp only [restrictCentered,shiftCentered,recenter_apply,shift_apply,restrict_apply,add_zero,
    sub_sub_sub_cancel_right]
  change ((p (atS t)).1,(p (atS t)).2-(p s).2) =
    ((p (atR ((s.val-r.val)+t))).1,(p (atR ((s.val-r.val)+t))).2-(p (atR (s.val-r.val))).2)
  rw [hx,hy]

omit [Preorder κ] in
/-- Consistent centered full laws give a common positive-time law.
At any two cofinal cuts, equality of the position laws suffices to
identify the two full laws once the supplied readout theorem applies. -/
theorem exists_positiveTime_canonicalLaw_of_positionRestarts
    (a₀ : ℕ → ℝ≥0) (hAnti : Antitone a₀) (hPos : ∀ n, 0 < a₀ n) (hLim : Tendsto a₀ atTop (𝓝 0))
    (P : Measure C(PositiveTime,Pair))
    (Q : ℕ → Measure Path) [∀ n, IsProbabilityMeasure (Q n)]
    (hPositionLaw : ∀ n, (Q n).map Obs = P.map (restrict ⟨a₀ n,hPos n⟩))
    (hIdentify : ∀ m n, m ≤ n →
      ((Q n).map (shiftCentered (a₀ m-a₀ n))).map Obs = (Q m).map Obs →
      (Q n).map (shiftCentered (a₀ m-a₀ n)) = Q m) :
    ∃ N : Measure C(PositiveTime,V), IsProbabilityMeasure N ∧
      (∀ᵐ (p : C(PositiveTime,V)) ∂N, (p ⟨a₀ 0,hPos 0⟩).2 = 0) ∧
      (∀ n, N.map (restrictCentered ⟨a₀ n,hPos n⟩) = Q n) ∧
      N.map (fun p : C(PositiveTime,V) => canonicalReflectedPair.comp p) = P := by
  have hCons (m n : ℕ) (hmn : m ≤ n) :
      (Q n).map (shiftCentered (a₀ m-a₀ n)) = Q m := by
    apply hIdentify m n hmn
    rw [map_canonicalReflectedPositions_shiftCentered,hPositionLaw,hPositionLaw,
      Measure.map_map (measurable_shift _) (measurable_restrict _)]
    congr 1
    funext p
    apply ContinuousMap.ext
    intro t
    change p ⟨a₀ n + ((a₀ m-a₀ n)+t),_⟩ = p ⟨a₀ m+t,_⟩
    apply congrArg p
    apply Subtype.ext
    change a₀ n + ((a₀ m-a₀ n)+t) = a₀ m+t
    rw [← add_assoc,add_tsub_cancel_of_le (hAnti hmn)]
  obtain ⟨N,hN,hAnch,hTail⟩ := exists_measure_of_consistent_centered_tails a₀ hAnti hLim hPos Q hCons
  refine ⟨N,hN,hAnch,hTail,?_⟩
  let view (p : C(PositiveTime,V)) : C(PositiveTime,Pair) := canonicalReflectedPair.comp p
  have hv : Measurable view := ContinuousMap.measurable_iff_eval.mpr fun t =>
    canonicalReflectedPair.continuous.measurable.comp (ContinuousMap.measurable_eval t)
  let : IsProbabilityMeasure N := hN
  let : IsProbabilityMeasure (N.map view) := (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).2 hN
  apply measure_eq_of_restrict_eq a₀ hLim hPos
  intro n
  rw [← hPositionLaw n,← hTail n,Measure.map_map hObs (measurable_restrictCentered _),
    Measure.map_map (measurable_restrict _) hv]
  all_goals rfl

/-- Join the genuine one-wall restart laws with the given positive-time positions. -/
theorem exists_positiveTime_oneWallCanonicalLaw_of_positionRestarts
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (w : InterlacingWallIndices ι κ) {isLower : Bool} {wall : ℝ}
    (D : ScalarRegularEndpointLimits a b I wall) (hLoc : IsLocallyClosed (insert wall I))
    (a₀ : ℕ → ℝ≥0) (hAnti : Antitone a₀) (hPos : ∀ n, 0 < a₀ n) (hLim : Tendsto a₀ atTop (𝓝 0))
    (P : Measure C(PositiveTime,Pair))
    (Q : ℕ → Measure Path) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, OneWallCanonicalContinuation (Q n) a b I w isLower wall)
    (hPositionLaw : ∀ n, (Q n).map Obs = P.map (restrict ⟨a₀ n,hPos n⟩)) :
    ∃ N : Measure C(PositiveTime,V), IsProbabilityMeasure N ∧
      (∀ᵐ (p : C(PositiveTime,V)) ∂N, (p ⟨a₀ 0,hPos 0⟩).2 = 0) ∧
      (∀ n, N.map (restrictCentered ⟨a₀ n,hPos n⟩) = Q n) ∧
      N.map (fun p : C(PositiveTime,V) => canonicalReflectedPair.comp p) = P := by
  apply exists_positiveTime_canonicalLaw_of_positionRestarts a₀ hAnti hPos hLim P Q hPositionLaw
  intro m n _ hPosEq
  let s := a₀ m-a₀ n
  let T : Path → Path := shiftCentered s
  let Q' := (Q n).map T
  have hT : Measurable T := measurable_shiftCentered s
  let : IsProbabilityMeasure Q' := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hQD : OneWallCanonicalContinuation Q' a b I w isLower wall :=
    (hQ n).shift R D hLoc s inferInstance
  exact canonicalOneWallReflectedSDER_law_eq_of_position_law R w D Q' (Q m)
    hQD.sder (hQ m).sder hQD.strictLower (hQ m).strictLower
    hQD.noContact (hQ m).noContact hQD.noWall (hQ m).noWall hPosEq

/-- A cut of the anchored positive-time record has the one-wall
continuation property at every strictly positive time. -/
theorem oneWallCanonicalContinuation_of_anchoredTails
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (w : InterlacingWallIndices ι κ) {isLower : Bool} {wall : ℝ}
    (D : ScalarRegularEndpointLimits a b I wall) (hLoc : IsLocallyClosed (insert wall I))
    (a₀ : ℕ → ℝ≥0) (hPos : ∀ n, 0 < a₀ n) (hLim : Tendsto a₀ atTop (𝓝 0))
    (N : Measure C(PositiveTime,V)) [IsProbabilityMeasure N]
    (Q : ℕ → Measure Path) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, OneWallCanonicalContinuation (Q n) a b I w isLower wall)
    (hTails : ∀ n, N.map (restrictCentered ⟨a₀ n,hPos n⟩) = Q n)
    (s : PositiveTime) (hs : IsProbabilityMeasure (N.map (restrictCentered s))) :
    letI := hs
    OneWallCanonicalContinuation (N.map (restrictCentered s)) a b I w isLower wall := by
  obtain ⟨n,hn⟩ := exists_restart_lt a₀ hLim s
  let r : PositiveTime := ⟨a₀ n,hPos n⟩
  let v := s.val-r.val
  have hEq : N.map (restrictCentered s) = (Q n).map (shiftCentered v) := by
    rw [← hTails n,Measure.map_map (measurable_shiftCentered _) (measurable_restrictCentered _)]
    exact congrArg (fun f => N.map f) (funext fun p =>
      restrictCentered_eq_shiftCentered_of_le p (r := r) hn.le)
  have hp : IsProbabilityMeasure ((Q n).map (shiftCentered v)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_shiftCentered v).aemeasurable).2 inferInstance
  have hAny : ∀ h : IsProbabilityMeasure ((Q n).map (shiftCentered v)),
      letI := h
      OneWallCanonicalContinuation ((Q n).map (shiftCentered v)) a b I w isLower wall :=
    fun _ => (hQ n).shift R D hLoc v hp
  rw [← hEq] at hAny
  exact hAny hs

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
