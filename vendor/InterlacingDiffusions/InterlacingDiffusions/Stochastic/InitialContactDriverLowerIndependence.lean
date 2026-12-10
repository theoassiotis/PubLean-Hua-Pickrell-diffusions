module

public import InterlacingDiffusions.Stochastic.InitialContactCanonicalDrivers
public import InterlacingDiffusions.Stochastic.PositiveTimeNoiseLaw
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Independence of the whole original Brownian vector and the lower
row passes from the positive-time restarts to the common-start law. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Filter MeasureTheory ProbabilityTheory Function TopologicalSpace
open scoped NNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

section IndependenceLimit

variable {Ω E G : Type*} [MeasurableSpace Ω]
  [TopologicalSpace E] [PseudoMetrizableSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [TopologicalSpace G] [PseudoMetrizableSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

/-- Independence is closed under simultaneous almost-sure limits. -/
theorem indepFun_of_ae_tendsto
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℕ → Ω → E) (G₁ : ℕ → Ω → G) (F₀ : Ω → E) (G₀ : Ω → G)
    (hFm : ∀ n, AEMeasurable (F n) P) (hGm : ∀ n, AEMeasurable (G₁ n) P)
    (hF₀ : AEMeasurable F₀ P) (hG₀ : AEMeasurable G₀ P)
    (hInd : ∀ n, IndepFun (F n) (G₁ n) P)
    (hF : ∀ᵐ p ∂P, Tendsto (fun n => F n p) atTop (𝓝 (F₀ p)))
    (hG : ∀ᵐ p ∂P, Tendsto (fun n => G₁ n p) atTop (𝓝 (G₀ p))) :
    IndepFun F₀ G₀ P := by
  let X (n : ℕ) (p : Ω) := (F n p,G₁ n p)
  let X₀ (p : Ω) := (F₀ p,G₀ p)
  have hXm (n : ℕ) : AEMeasurable (X n) P := (hFm n).prodMk (hGm n)
  have hX₀ : AEMeasurable X₀ P := hF₀.prodMk hG₀
  have hPair : ∀ᵐ p ∂P, Tendsto (fun n => X n p) atTop (𝓝 (X₀ p)) :=
    (hF.and hG).mono fun _ hp => hp.1.prodMk_nhds hp.2
  have hL := (tendstoInDistribution_of_ae_tendsto hXm hX₀ hPair).tendsto
  have hLF := (tendstoInDistribution_of_ae_tendsto hFm hF₀ hF).tendsto
  have hLG := (tendstoInDistribution_of_ae_tendsto hGm hG₀ hG).tendsto
  have hR := (ProbabilityMeasure.continuous_prod.continuousAt).tendsto.comp (hLF.prodMk_nhds hLG)
  have hSeq (n : ℕ) :
      (⟨P.map (X n),(Measure.isProbabilityMeasure_map_iff (hXm n)).2 inferInstance⟩ :
        ProbabilityMeasure (E × G)) =
      ProbabilityMeasure.prod
        ⟨P.map (F n),(Measure.isProbabilityMeasure_map_iff (hFm n)).2 inferInstance⟩
        ⟨P.map (G₁ n),(Measure.isProbabilityMeasure_map_iff (hGm n)).2 inferInstance⟩ := by
    apply Subtype.ext
    exact (hInd n).map_prod_eq_prod_map_map (hFm n) (hGm n)
  have hEq := tendsto_nhds_unique hL (hR.congr (fun n => (hSeq n).symm))
  exact (indepFun_iff_map_prod_eq_prod_map_map hF₀ hG₀).2 (congrArg Subtype.val hEq)

end IndependenceLimit

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "V" => ReflectedPathValues ι κ
local notation "Path" => C(ℝ≥0,V)
local notation "BPath" => C(ℝ≥0,ι → ℝ)
local notation "YPath" => C(ℝ≥0,κ → ℝ)

/-- The attached original driver vector is independent of the entire
lower row whenever that law holds on the literal centered restarts. -/
theorem canonicalReflectedDriver_indep_lowerPath_of_centered_restarts
    (P : Measure Path) [IsProbabilityMeasure P]
    (hZero : ∀ᵐ p ∂P, (p 0).2.2.2 = 0)
    (δ : ℕ → ℝ≥0) (hLim : Tendsto δ atTop (𝓝 0))
    (hRest : ∀ n, IndepFun (fun p : Path => canonicalReflectedDriverVector.comp p)
      (fun p : Path => canonicalReflectedLowerRow.comp p) (P.map (shiftCentered (δ n)))) :
    IndepFun (fun p : Path => canonicalReflectedDriverVector.comp p)
      (fun p : Path => canonicalReflectedLowerRow.comp p) P := by
  let B (p : Path) : BPath := canonicalReflectedDriverVector.comp p
  let Y (p : Path) : YPath := canonicalReflectedLowerRow.comp p
  let T (n : ℕ) (p : Path) := shiftCentered (δ n) p
  have hB : Measurable B := ContinuousMap.measurable_iff_eval.mpr fun t =>
    canonicalReflectedDriverVector.continuous.measurable.comp (ContinuousMap.measurable_eval t)
  have hY : Measurable Y := ContinuousMap.measurable_iff_eval.mpr fun t =>
    canonicalReflectedLowerRow.continuous.measurable.comp (ContinuousMap.measurable_eval t)
  have hT (n : ℕ) : Measurable (T n) := measurable_shiftCentered _
  apply indepFun_of_ae_tendsto P (fun n => B ∘ T n) (fun n => Y ∘ T n) B Y
    (fun n => (hB.comp (hT n)).aemeasurable) (fun n => (hY.comp (hT n)).aemeasurable)
    hB.aemeasurable hY.aemeasurable
  · intro n
    have hmap := (hRest n).map_prod_eq_prod_map_map hB.aemeasurable hY.aemeasurable
    rw [Measure.map_map (hB.prodMk hY) (hT n),Measure.map_map hB (hT n),Measure.map_map hY (hT n)] at hmap
    exact (indepFun_iff_map_prod_eq_prod_map_map
      (hB.comp (hT n)).aemeasurable (hY.comp (hT n)).aemeasurable).2 hmap
  · filter_upwards [hZero] with p hp
    let b (s : ℝ≥0) := elapsedAdditive s (B p)
    have hbc : Continuous b := ContinuousMap.continuous_of_continuous_uncurry _ <| by
      change Continuous (fun x : ℝ≥0 × ℝ≥0 => elapsedAdditive x.1 (B p) x.2)
      simp only [elapsedAdditive_apply]
      exact ((B p).continuous.comp (continuous_fst.add continuous_snd)).sub
        ((B p).continuous.comp continuous_fst)
    have hzero : b 0 = B p := by
      ext t i
      simp only [b,elapsedAdditive_apply,zero_add,show B p 0 = 0 from hp,sub_zero]
    rw [← hzero]
    exact (hbc.continuousAt (x := 0)).tendsto.comp hLim
  · filter_upwards with p
    let y (s : ℝ≥0) := shift s (Y p)
    have hyc : Continuous y := ContinuousMap.continuous_of_continuous_uncurry _ <| by
      change Continuous (fun x : ℝ≥0 × ℝ≥0 => Y p (x.1+x.2))
      exact (Y p).continuous.comp (continuous_fst.add continuous_snd)
    have hzero : y 0 = Y p := by ext t; simp [y,shift]
    rw [← hzero]
    exact (hyc.continuousAt (x := 0)).tendsto.comp hLim

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
