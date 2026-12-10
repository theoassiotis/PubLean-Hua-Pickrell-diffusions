module

public import InterlacingDiffusions.Stochastic.GreaterYSourceSemigroup
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYNormalizedKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartVector

/-! The opposite unequal actual joint block and its lower-coordinate
Doob transform satisfy Chapman–Kolmogorov on the physical observation carrier. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c v : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

variable {n : ℕ}
local notation "ι" => Fin (n+1) ⊕ Fin (n+2)
local notation "Lower" => interiorStrictChamber I (n+2)
local notation "kd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "Q" => actualGreaterYFellerBlockKernel (n := n+1) F G R hNull hc hk
local notation "Ky" => actualFellerKMKernel (n := n+2) G R.dual hNull hc kd
local notation "Qh" => actualGreaterYJointDoobKernel (n := n) F G R hNull hc hk

/-- The actual opposite unequal source block composes in time. The
completed independent Brownian basis is constructed inside the proof. -/
theorem actualGreaterYFellerBlockKernel_add_of_regular
    (hv : v ∈ I) (hL : scalarFellerLowerN a b I c k v = ⊤) (hU : scalarFellerUpperN a b I c k v = ⊤)
    (L K : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (s t : ℝ≥0) : Q (s+t) = Q t ∘ₖ Q s := by
  let P' := constructedBrownianDriverMeasure ι
  let B' := constructedBrownianDriver ι
  let ℱ' := constructedBrownianDriverFiltration ι
  let : IsProbabilityMeasure P' := constructedBrownianDriverMeasure_probability ι
  obtain ⟨hB',hBa',hind',hCross,hJoint,hNull'⟩ := constructedBrownianDrivers_contract ι
  have hPaths := constructedBrownianDrivers_iIndepFun_paths ι
  have hInd (i : Fin (n+1)) (j : Fin (n+2)) :
      IndepFun (fun ω t => B' (.inl i) t ω) (fun ω t => B' (.inr j) t ω) P' :=
    hPaths.indepFun (show (Sum.inl i : ι) ≠ Sum.inr j from Sum.inl_ne_inr)
  exact TwoLevelCompactStage.actualGreaterYFellerBlockKernel_add_of_both_primalN
    (P := P') F G R hNull hc hk B' hB' ℱ' hBa' hind' hv hL hU
    hNull' hInd hCross hJoint L K hb hρ hNoise s t

/-- The actual joint Doob transform is a Markov semigroup under the
all-time lower killed Karlin–McGregor eigenrelation. -/
theorem actualGreaterYJointDoobKernel_semigroup
    (hv : v ∈ I) (hL : scalarFellerLowerN a b I c k v = ⊤) (hU : scalarFellerUpperN a b I c k v = ⊤)
    (L K : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y) :
    Qh rate h 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (Qh rate h t)) ∧
      ∀ s t, Qh rate h (s+t) = Qh rate h t ∘ₖ Qh rate h s := by
  let _ (t : ℝ≥0) : IsSFiniteKernel (Q t) :=
    actualGreaterYFellerBlockKernel_isSFinite (n := n) F G R hNull hc hk t
  exact hTransform_semigroup Q (fellerDoobEigenvalue rate)
    (hh.comp measurable_liveYProjection) (fun z => hPos (liveYProjection z))
    (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
    (fellerDoobEigenvalue_add rate)
    (actualGreaterYFellerBlockKernel_zero F G R hNull hc hk)
    (actualGreaterYFellerBlockKernel_add_of_regular F G R hNull hc hk hv hL hU L K hb hρ hNoise)
    (fun t => eigen_comp_projection measurable_liveYProjection (Q t) (Ky t)
      (actualGreaterYFellerBlockKernel_project_y F G R hNull hc hk hv hL hU t) hh (hEigen t))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
