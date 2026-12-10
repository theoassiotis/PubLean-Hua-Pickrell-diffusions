module

public import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartTransport

/-! History-restricted transport of the actual joint position and
individual regulator paths. -/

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

open ContinuousPathHorizon PositiveTimePathLaw

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Preorder κ]

local notation "V" => ReflectedPathValues ι κ
local notation "Pair" => (ι → ℝ) × (κ → ℝ)
local notation "Path" => C(ℝ≥0,V)
local notation "PP" => C(ℝ≥0,Pair)
local notation "PushPath" => C(ℝ≥0,(ι → ℝ) × (ι → ℝ))
local notation "Obs" => canonicalReflectedPositions (ι := ι) (κ := κ)
local notation "hObs" => measurable_canonicalReflectedPositions (ι := ι) (κ := κ)
local notation "Read" => canonicalReflectedPositionPushPaths (ι := ι) (κ := κ)

omit [Preorder κ] in
/-- A positive history event selects the exact distribution of the
restart state. The continuing positions and both separately centered
physical regulators then have the law of the corresponding mixture. -/
theorem map_canonicalPositionPushPaths_restrict_of_entranceFDD
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A]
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
    (hCommon : (μ.map F).map Obs = (J ∘ₘ (μ.map (Z s))).map Obs →
      ∃ G : PP → PushPath, Measurable G ∧
        G ∘ Obs =ᵐ[μ.map F] canonicalReflectedPushPaths ∧
        G ∘ Obs =ᵐ[J ∘ₘ (μ.map (Z s))] canonicalReflectedPushPaths) :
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
  have hDomL : (μ.restrict C).map F ≤ R := Measure.map_mono Measure.restrict_le_self hF
  have hDomR : J ∘ₘ ((μ.restrict C).map (Z s)) ≤ S := by
    apply Measure.le_iff.mpr
    intro U hU
    rw [Measure.bind_apply hU J.aemeasurable,Measure.bind_apply hU J.aemeasurable]
    exact lintegral_mono' (Measure.map_mono Measure.restrict_le_self (hZ s).measurable) le_rfl
  obtain ⟨G,hG,hGRead,hGReadS⟩ := hCommon hPos
  exact map_canonicalReflectedPositionPushPaths_eq_of_position_eq R S _ _ hDomL hDomR
    G hG hGRead hGReadS (hPosEq C hC)

end InterlacingDiffusions.Stochastic
