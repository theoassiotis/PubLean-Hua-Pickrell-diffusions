module

public import InterlacingDiffusions.Stochastic.CenteredCanonicalSDERRestart
public import InterlacingDiffusions.Stochastic.CanonicalReflectedLawReadout
public import InterlacingDiffusions.Stochastic.CanonicalSDERMixture

/-! Canonical reflected continuations with matching positive-time
position laws have compatible centered full laws. -/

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

omit [Preorder κ] in
/-- The position part of a centered restart is its ordinary elapsed shift. -/
theorem map_canonicalReflectedPositions_shiftCentered (μ : Measure Path) (s : ℝ≥0) :
    (μ.map (shiftCentered s)).map Obs = (μ.map Obs).map (shift s) := by
  rw [Measure.map_map hObs (measurable_shiftCentered s),Measure.map_map (measurable_shift s) hObs]
  congr 1

omit [Fintype ι] in
private theorem isOpen_canonicalLowerStrict :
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

/-- The full canonical restart pieces can be put on one positive-time
continuous carrier using just consistency of their actual positions.
Each input piece is a genuine original-coefficient reflected equation. -/
theorem exists_positiveTime_canonicalReflectedLaw_of_positionRestarts
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (w : InterlacingWallIndices ι κ)
    (a₀ : ℕ → ℝ≥0) (hAnti : Antitone a₀) (hPos : ∀ n, 0 < a₀ n) (hLim : Tendsto a₀ atTop (𝓝 0))
    (P : Measure C(PositiveTime,Pair))
    (Q : ℕ → Measure Path) [∀ n, IsProbabilityMeasure (Q n)]
    (hSDER : ∀ n, HasCanonicalReflectedSDER (Q n) a b I w)
    (hStrict : ∀ n, ∀ᵐ (p : Path) ∂Q n, ∀ t : ℝ≥0, StrictMono (p t).1.2)
    (hNoContact : ∀ n (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ),
      ∀ᵐ (p : Path) ∂Q n, (p t).1.1 i ≠ (p t).1.2 j)
    (hPositionLaw : ∀ n, (Q n).map Obs = P.map (restrict ⟨a₀ n,hPos n⟩)) :
    ∃ N : Measure C(PositiveTime,V), IsProbabilityMeasure N ∧
      (∀ᵐ (p : C(PositiveTime,V)) ∂N, (p ⟨a₀ 0,hPos 0⟩).2 = 0) ∧
      (∀ n, N.map (restrictCentered ⟨a₀ n,hPos n⟩) = Q n) ∧
      N.map (fun p : C(PositiveTime,V) => canonicalReflectedPair.comp p) = P := by
  have hCons (m n : ℕ) (hmn : m ≤ n) :
      (Q n).map (shiftCentered (a₀ m-a₀ n)) = Q m := by
    let s := a₀ m-a₀ n
    let T : Path → Path := shiftCentered s
    let Q' := (Q n).map T
    have hT : Measurable T := measurable_shiftCentered s
    let : IsProbabilityMeasure Q' := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
    have hSD : HasCanonicalReflectedSDER Q' a b I w :=
      centeredRestart_hasCanonicalReflectedSDER R w (Q n) s (hSDER n)
    have hOpen : IsOpen {e : V | StrictMono e.1.2} := isOpen_canonicalLowerStrict
    have hStr : ∀ᵐ (p : Path) ∂Q', ∀ t : ℝ≥0, StrictMono (p t).1.2 := by
      apply (ae_map_iff hT.aemeasurable
        (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem hOpen.isLocallyClosed)).2
      exact (hStrict n).mono fun p hp t => hp (s+t)
    have hNo (t : ℝ≥0) (ht : 0 < t) (i : ι) (j : κ) :
        ∀ᵐ (p : Path) ∂Q', (p t).1.1 i ≠ (p t).1.2 j := by
      have he : MeasurableSet {p : Path | (p t).1.1 i ≠ (p t).1.2 j} := (measurableSet_eq_fun
        (((measurable_pi_apply i).comp measurable_fst).comp
          (measurable_fst.comp (ContinuousMap.measurable_eval t)))
        (((measurable_pi_apply j).comp measurable_snd).comp
          (measurable_fst.comp (ContinuousMap.measurable_eval t)))).compl
      exact (ae_map_iff hT.aemeasurable he).2 (hNoContact n (s+t) (by positivity) i j)
    have hPosEq : Q'.map Obs = (Q m).map Obs := by
      rw [map_canonicalReflectedPositions_shiftCentered,hPositionLaw,hPositionLaw,
        Measure.map_map (measurable_shift _) (measurable_restrict _)]
      congr 1
      funext p
      apply ContinuousMap.ext
      intro t
      change p ⟨a₀ n + (s+t),_⟩ = p ⟨a₀ m+t,_⟩
      apply congrArg p
      apply Subtype.ext
      change a₀ n + (s+t) = a₀ m+t
      rw [← add_assoc,add_tsub_cancel_of_le (hAnti hmn)]
    exact canonicalReflectedSDER_law_eq_of_position_law R w Q' (Q m)
      hSD (hSDER m) hStr (hStrict m) hNo (hNoContact m) hPosEq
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

/-- An actual Borel kernel of canonical strict-start laws provides the
centered positive-time full law for its exact position mixtures. -/
theorem exists_positiveTime_canonicalReflectedLaw_of_fullPathKernel
    {A : Type*} [MeasurableSpace A] {a b : ℝ → ℝ} {I : Set ℝ}
    (R : ScalarDiffusionRegularOn a b I) (w : InterlacingWallIndices ι κ)
    (a₀ : ℕ → ℝ≥0) (hAnti : Antitone a₀) (hPos : ∀ n, 0 < a₀ n) (hLim : Tendsto a₀ atTop (𝓝 0))
    (P : Measure C(PositiveTime,Pair)) (Q : Kernel A Path) [IsMarkovKernel Q]
    (μ : ℝ≥0 → Measure A) (hμ : ∀ t > 0, IsProbabilityMeasure (μ t))
    (hSDER : ∀ x, HasCanonicalReflectedSDER (Q x) a b I w)
    (hStrict : ∀ x, ∀ᵐ (p : Path) ∂Q x, ∀ t : ℝ≥0, StrictMono (p t).1.2)
    (hNoContact : ∀ x (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ),
      ∀ᵐ (p : Path) ∂Q x, (p t).1.1 i ≠ (p t).1.2 j)
    (hTail : ∀ t : PositiveTime, P.map (restrict t) = (Q.map Obs) ∘ₘ μ t.val) :
    ∃ N : Measure C(PositiveTime,V), IsProbabilityMeasure N ∧
      (∀ᵐ (p : C(PositiveTime,V)) ∂N, (p ⟨a₀ 0,hPos 0⟩).2 = 0) ∧
      (∀ n, N.map (restrictCentered ⟨a₀ n,hPos n⟩) = Q ∘ₘ μ (a₀ n)) ∧
      N.map (fun p : C(PositiveTime,V) => canonicalReflectedPair.comp p) = P := by
  let (n : ℕ) : IsProbabilityMeasure (μ (a₀ n)) := hμ _ (hPos n)
  apply exists_positiveTime_canonicalReflectedLaw_of_positionRestarts R w a₀ hAnti hPos hLim
    P (fun n => Q ∘ₘ μ (a₀ n))
  · exact fun n => hasCanonicalReflectedSDER_mixture R w (μ (a₀ n)) Q hSDER
  · intro n
    exact Measure.ae_comp_of_ae_ae (OneWallRegularTwoLevelStage.measurableSet_continuousPath_all_time_mem
      (isOpen_canonicalLowerStrict (ι := ι) (κ := κ)).isLocallyClosed) (Eventually.of_forall hStrict)
  · intro n t ht i j
    have he : MeasurableSet {p : Path | (p t).1.1 i ≠ (p t).1.2 j} := (measurableSet_eq_fun
      (((measurable_pi_apply i).comp measurable_fst).comp
        (measurable_fst.comp (ContinuousMap.measurable_eval t)))
      (((measurable_pi_apply j).comp measurable_snd).comp
        (measurable_fst.comp (ContinuousMap.measurable_eval t)))).compl
    exact Measure.ae_comp_of_ae_ae he (Eventually.of_forall fun x => hNoContact x t ht i j)
  · intro n
    rw [hTail]
    exact Measure.map_comp _ _ hObs

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
