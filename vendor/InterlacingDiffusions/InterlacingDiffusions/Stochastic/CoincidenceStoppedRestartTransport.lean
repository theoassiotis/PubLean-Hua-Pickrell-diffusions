module

public import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartMarkov
public import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartPushReadout

/-! Given actual full continuation rows, an event in the entire joint
positive history can be retained when transporting stopped physical pushes. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 500000

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic

open ContinuousPathHorizon

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Preorder κ]

local notation "V" => ReflectedPathValues ι κ
local notation "Pair" => (ι → ℝ) × (κ → ℝ)
local notation "Path" => C(ℝ≥0,V)
local notation "PP" => C(ℝ≥0,Pair)
local notation "PushPath" => C(ℝ≥0,(ι → ℝ) × (ι → ℝ))
local notation "Obs" => canonicalReflectedPositions (ι := ι) (κ := κ)
local notation "hObs" => measurable_canonicalReflectedPositions (ι := ι) (κ := κ)
local notation "Read" => canonicalReflectedPositionPushPaths (ι := ι) (κ := κ)

omit [Fintype ι] [Fintype κ] [Preorder κ] in
private theorem ae_position_transfer
    {P Q : Measure Path} (hPos : P.map Obs = Q.map Obs) {D : Set PP} (hD : MeasurableSet D)
    (hP : ∀ᵐ p ∂P, Obs p ∈ D) : ∀ᵐ p ∂Q, Obs p ∈ D := by
  have hp := (ae_map_iff (hObs).aemeasurable hD).2 hP
  rw [hPos] at hp
  exact (ae_map_iff (hObs).aemeasurable hD).1 hp

omit [Fintype ι] in
private theorem isOpen_lower_strict_positions : IsOpen {q : Pair | StrictMono q.2} := by
  have he : {q : Pair | StrictMono q.2} = ⋂ i : κ, ⋂ j : κ, {q : Pair | i < j → q.2 i < q.2 j} := by
    ext q
    simp only [Set.mem_ofPred, Set.mem_iInter, StrictMono]
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  by_cases h : i < j
  · have hi : Continuous (fun q : Pair => q.2 i) := (continuous_apply i).comp continuous_snd
    have hj : Continuous (fun q : Pair => q.2 j) := (continuous_apply j).comp continuous_snd
    simpa only [h,true_implies] using isOpen_lt hi hj
  · simp only [h,false_implies,Set.ofPred_true,isOpen_univ]

/- A probability kernel can be applied to either weighted initial law. -/
private theorem measure_comp_le_of_initial_le
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (J : Kernel A B) {μ ν : Measure A} (h : μ ≤ ν) : J ∘ₘ μ ≤ J ∘ₘ ν := by
  apply Measure.le_iff.mpr
  intro U hU
  rw [Measure.bind_apply hU J.aemeasurable,Measure.bind_apply hU J.aemeasurable]
  exact lintegral_mono' h le_rfl

/-- Retaining an event from the positive joint history gives exactly the
position and push law of the genuine continuation rows mixed against the
retained joint starting states. The unrestricted restart is a genuine
SDER. Its restrictions need not themselves solve a Brownian equation. -/
theorem map_canonicalReflectedPositionPushPaths_restrict_of_entranceFDD
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
    {a b : ℝ → ℝ} {I : Set ℝ} (reg : ScalarDiffusionRegularOn a b I)
    (w : InterlacingWallIndices ι κ)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℝ≥0 → Ω → A) (hZ : ∀ t, StronglyMeasurable (Z t))
    (η : ℝ≥0 → Measure A) (hη : ∀ t > 0, IsProbabilityMeasure (η t))
    (M : MarkovTransitionFamily A) (hFDD : HasEntranceFiniteDimensionalLaws μ Z η M)
    (s : ℝ≥0) (hs : 0 < s) (C : Set Ω) (hC : MeasurableSet[entranceHistorySpace Z s] C)
    (F : Ω → Path) (hF : Measurable F)
    (J : Kernel A Path) [IsMarkovKernel J]
    [IsProbabilityMeasure (μ.map F)] [IsProbabilityMeasure (μ.map (Z s))]
    (obs : ℝ≥0 → PP → A) (hObsMeas : ∀ t, Measurable (obs t))
    (read : A → Pair) (hDecode : Measurable read)
    (hReconstruct : ∀ t, Z (s+t) =ᵐ[μ] obs t ∘ Obs ∘ F)
    (hReadF : ∀ t, (fun p => read (obs t (Obs (F p)))) =ᵐ[μ] fun p => (F p t).1)
    (hRows : ∀ᵐ z ∂μ.map (Z s), HasMarkovFiniteDimensionalLaws (J z)
      (fun t => obs t ∘ Obs) (Measure.dirac z) (entranceShiftTransitions M s))
    (hReadJ : ∀ᵐ z ∂μ.map (Z s), ∀ t,
      (fun p => read (obs t (Obs p))) =ᵐ[J z] fun p => (p t).1)
    (hSDER : HasCanonicalReflectedSDER (μ.map F) a b I w)
    (hSDERJ : HasCanonicalReflectedSDER (J ∘ₘ (μ.map (Z s))) a b I w)
    (hStrict : ∀ᵐ (p : Path) ∂μ.map F, ∀ t : ℝ≥0, StrictMono (p t).1.2)
    (hNoContact : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ),
      ∀ᵐ (p : Path) ∂μ.map F, (p t).1.1 i ≠ (p t).1.2 j) :
    ((μ.restrict C).map F).map Read = (J ∘ₘ ((μ.restrict C).map (Z s))).map Read := by
  let R := μ.map F
  let S := J ∘ₘ (μ.map (Z s))
  let K : Kernel A PP := J.map Obs
  let : IsMarkovKernel K := Kernel.IsMarkovKernel.map J (hObs)
  have hKRows : ∀ᵐ z ∂μ.map (Z s), HasMarkovFiniteDimensionalLaws (K z) obs
      (Measure.dirac z) (entranceShiftTransitions M s) := by
    filter_upwards [hRows] with z hz
    rw [Kernel.map_apply J (hObs)]
    exact HasMarkovFiniteDimensionalLaws.map_measurable_readout Obs (hObs) obs hObsMeas hz
  have hKRead : ∀ᵐ z ∂μ.map (Z s), ∀ t,
      (fun p => read (obs t p)) =ᵐ[K z] fun p => p t := by
    filter_upwards [hReadJ] with z hz t
    rw [Kernel.map_apply J (hObs)]
    exact (ae_map_iff (hObs).aemeasurable
      (measurableSet_eq_fun (hDecode.comp (hObsMeas t)) (ContinuousMap.measurable_eval t))).2 (hz t)
  have hPosEq (D : Set Ω) (hD : MeasurableSet[entranceHistorySpace Z s] D) :
      ((μ.restrict D).map F).map Obs = (J ∘ₘ ((μ.restrict D).map (Z s))).map Obs := by
    rw [Measure.map_map (hObs) hF,Measure.map_comp _ J (hObs)]
    exact map_continuousRestart_restrict_of_entranceFDD μ Z hZ η hη M hFDD s hs D hD
      (Obs ∘ F) ((hObs).comp hF) K obs hObsMeas read hDecode
      hReconstruct hReadF hKRows hKRead
  have hPos : R.map Obs = S.map Obs := by
    simpa only [R,S,Measure.restrict_univ] using hPosEq univ MeasurableSet.univ
  have hSDERR : HasCanonicalReflectedSDER R a b I w := hSDER
  have hSDERS : HasCanonicalReflectedSDER S a b I w := hSDERJ
  have hStrictS : ∀ᵐ (p : Path) ∂S, ∀ t : ℝ≥0, StrictMono (p t).1.2 := by
    let D : Set PP := {p | ∀ t : ℝ≥0, StrictMono (p t).2}
    have hEq : D = ⋂ n : ℕ, {p : PP | MapsTo p (Iic (n : ℝ≥0)) {q : Pair | StrictMono q.2}} := by
      ext p
      simp only [D,mem_ofPred_eq,mem_iInter,MapsTo,mem_Iic]
      exact ⟨fun h _ t _ => h t,fun h t => h ⌈t⌉₊ (Nat.le_ceil t)⟩
    have hD : MeasurableSet D := by
      rw [hEq]
      exact MeasurableSet.iInter fun n => (ContinuousMap.isOpen_setOfPred_mapsTo
        (isCompact_horizon n)
        (isOpen_lower_strict_positions (ι := ι) (κ := κ))).measurableSet
    have hRraw : ∀ᵐ p ∂R, Obs p ∈ D := by
      filter_upwards [hStrict] with p hp
      intro t
      exact hp t
    have hSraw := ae_position_transfer (ι := ι) (κ := κ) (P := R) (Q := S) (D := D) hPos hD hRraw
    filter_upwards [hSraw] with p hp t
    exact hp t
  have hNoContactS (t : ℝ≥0) (ht : 0 < t) (i : ι) (j : κ) :
      ∀ᵐ (p : Path) ∂S, (p t).1.1 i ≠ (p t).1.2 j := by
    let D : Set PP := {p | (p t).1 i ≠ (p t).2 j}
    have hD : MeasurableSet D := (measurableSet_eq_fun
      (((measurable_pi_apply i).comp measurable_fst).comp (ContinuousMap.measurable_eval t))
      (((measurable_pi_apply j).comp measurable_snd).comp (ContinuousMap.measurable_eval t))).compl
    have hRraw : ∀ᵐ p ∂R, Obs p ∈ D := by
      filter_upwards [hNoContact t ht i j] with p hp
      exact hp
    have hSraw := ae_position_transfer (ι := ι) (κ := κ) (P := R) (Q := S) (D := D) hPos hD hRraw
    filter_upwards [hSraw] with p hp
    exact hp
  have hDomL : (μ.restrict C).map F ≤ R := Measure.map_mono Measure.restrict_le_self hF
  have hDomR : J ∘ₘ ((μ.restrict C).map (Z s)) ≤ S :=
    measure_comp_le_of_initial_le J (Measure.map_mono Measure.restrict_le_self (hZ s).measurable)
  obtain ⟨G,hG,hGRead,hGReadS⟩ := exists_common_measurable_canonicalReflectedPushPaths_readout
    reg.drift w R S hSDERR hSDERS hStrict hStrictS hNoContact hNoContactS hPos
  exact map_canonicalReflectedPositionPushPaths_eq_of_position_eq R S _ _ hDomL hDomR
    G hG hGRead hGReadS (hPosEq C hC)

end InterlacingDiffusions.Stochastic
