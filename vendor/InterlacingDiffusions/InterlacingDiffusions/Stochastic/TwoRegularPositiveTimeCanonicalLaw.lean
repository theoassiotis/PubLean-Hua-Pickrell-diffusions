module

public import InterlacingDiffusions.Stochastic.OneWallPositiveTimeCanonicalLaw
public import InterlacingDiffusions.Stochastic.TwoRegularCanonicalPushReadout

/-! Attach the original two-wall restart laws on the positive-time carrier. -/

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
private theorem isOpen_twoRegularCanonicalLowerStrict :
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

/-- The data needed to identify full two-wall restart laws from positions. -/
structure TwoRegularCanonicalContinuation (ν : Measure Path) [IsProbabilityMeasure ν]
    (a b : ℝ → ℝ) (l u : ℝ) (w : InterlacingWallIndices ι κ) : Prop where
  sder : HasCanonicalTwoRegularReflectedSDER ν a b l u w
  strictLower : ∀ᵐ p ∂ν, ∀ t : ℝ≥0, StrictMono (p t).1.2 ∧ ∀ j, (p t).1.2 j ∈ Ioo l u
  noContact : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ), ∀ᵐ p ∂ν, (p t).1.1 i ≠ (p t).1.2 j
  noWall : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι), ∀ᵐ p ∂ν, (p t).1.1 i ≠ l ∧ (p t).1.1 i ≠ u

omit [Fintype ι] in
private theorem isOpen_twoRegularLowerInterior (I : Set ℝ) (hI : IsOpen I) :
    IsOpen {e : V | StrictMono e.1.2 ∧ ∀ j, e.1.2 j ∈ I} := by
  have hMem : IsOpen {e : V | ∀ j, e.1.2 j ∈ I} := by
    have h : {e : V | ∀ j, e.1.2 j ∈ I} = ⋂ j : κ, {e : V | e.1.2 j ∈ I} := by
      ext e
      simp only [Set.mem_ofPred, Set.mem_iInter]
    rw [h]
    exact isOpen_iInter_of_finite fun j => hI.preimage ((continuous_apply j).comp
      (continuous_snd.comp continuous_fst))
  exact isOpen_twoRegularCanonicalLowerStrict.inter hMem

/-- The original equation and the geometric readouts survive the same restart. -/
theorem TwoRegularCanonicalContinuation.shift
    {a b : ℝ → ℝ} {l u : ℝ} (E : ScalarTwoRegularExtension a b l u)
    {w : InterlacingWallIndices ι κ}
    {ν : Measure Path} [IsProbabilityMeasure ν]
    (h : TwoRegularCanonicalContinuation ν a b l u w) (s : ℝ≥0)
    (hprob : IsProbabilityMeasure (ν.map (shiftCentered s))) :
    letI := hprob
    TwoRegularCanonicalContinuation (ν.map (shiftCentered s)) a b l u w := by
  let := hprob
  have hT : Measurable (shiftCentered (E := Pair) (G := (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) s) :=
    measurable_shiftCentered s
  refine ⟨centeredRestart_hasCanonicalTwoRegularReflectedSDER E w ν s h.sder,?_,?_,?_⟩
  · apply (ae_map_iff hT.aemeasurable
      (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem
        (isOpen_twoRegularLowerInterior (ι := ι) (κ := κ) (Ioo l u) isOpen_Ioo).isLocallyClosed)).2
    exact h.strictLower.mono fun p hp t => hp (s+t)
  · intro t ht i j
    have he : MeasurableSet {p : Path | (p t).1.1 i ≠ (p t).1.2 j} := (measurableSet_eq_fun
      (((measurable_pi_apply i).comp measurable_fst).comp (measurable_fst.comp (ContinuousMap.measurable_eval t)))
      (((measurable_pi_apply j).comp measurable_snd).comp (measurable_fst.comp (ContinuousMap.measurable_eval t)))).compl
    exact (ae_map_iff hT.aemeasurable he).2 (h.noContact (s+t) (by positivity) i j)
  · intro t ht i
    have hX : Measurable (fun p : Path => (p t).1.1 i) :=
      ((measurable_pi_apply i).comp measurable_fst).comp
        (measurable_fst.comp (ContinuousMap.measurable_eval t))
    have he : MeasurableSet {p : Path | (p t).1.1 i ≠ l ∧ (p t).1.1 i ≠ u} :=
      (measurableSet_eq_fun hX measurable_const).compl.inter
        (measurableSet_eq_fun hX measurable_const).compl
    exact (ae_map_iff hT.aemeasurable he).2 (h.noWall (s+t) (by positivity) i)

/-- Join the genuine two-wall restart laws with the given positive-time positions. -/
theorem exists_positiveTime_twoRegularCanonicalLaw_of_positionRestarts
    {a b : ℝ → ℝ} {l u : ℝ} (E : ScalarTwoRegularExtension a b l u) (hlu : l < u)
    (w : InterlacingWallIndices ι κ)
    (a₀ : ℕ → ℝ≥0) (hAnti : Antitone a₀) (hPos : ∀ n, 0 < a₀ n) (hLim : Tendsto a₀ atTop (𝓝 0))
    (P : Measure C(PositiveTime,Pair))
    (Q : ℕ → Measure Path) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, TwoRegularCanonicalContinuation (Q n) a b l u w)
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
  have hQD : TwoRegularCanonicalContinuation Q' a b l u w :=
    (hQ n).shift E s inferInstance
  exact canonicalTwoRegularReflectedSDER_law_eq_of_position_law E hlu w Q' (Q m)
    hQD.sder (hQ m).sder hQD.strictLower (hQ m).strictLower
    hQD.noContact (hQ m).noContact hQD.noWall (hQ m).noWall hPosEq

/-- A cut of the anchored positive-time record has the two-wall
continuation property at every strictly positive time. -/
theorem twoRegularCanonicalContinuation_of_anchoredTails
    {a b : ℝ → ℝ} {l u : ℝ} (E : ScalarTwoRegularExtension a b l u)
    (w : InterlacingWallIndices ι κ)
    (a₀ : ℕ → ℝ≥0) (hPos : ∀ n, 0 < a₀ n) (hLim : Tendsto a₀ atTop (𝓝 0))
    (N : Measure C(PositiveTime,V)) [IsProbabilityMeasure N]
    (Q : ℕ → Measure Path) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, TwoRegularCanonicalContinuation (Q n) a b l u w)
    (hTails : ∀ n, N.map (restrictCentered ⟨a₀ n,hPos n⟩) = Q n)
    (s : PositiveTime) (hs : IsProbabilityMeasure (N.map (restrictCentered s))) :
    letI := hs
    TwoRegularCanonicalContinuation (N.map (restrictCentered s)) a b l u w := by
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
      TwoRegularCanonicalContinuation ((Q n).map (shiftCentered v)) a b l u w :=
    fun _ => (hQ n).shift E v hp
  rw [← hEq] at hAny
  exact hAny hs

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
