module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.HalfLineBrownianFibre
import Mathlib.Tactic

/-! The BES(3) semigroup in the exact sense used in the proof of
Proposition 3.5: killed half-line Brownian motion transformed by h(x)=x. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {E : ScalarInteriorExhaustion (Ioi 0) 1} {W : ScalarOneWallExhaustion (Ioi 0) true 0}
  (X : LifetimeScalarKernelFamily halfLineBrownianA halfLineBrownianB E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily halfLineBrownianA halfLineBrownianB W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily halfLineBrownianA
    (fun z => deriv halfLineBrownianA z-halfLineBrownianB z) E hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)

local notation "R" => halfLineBrownianR
local notation "D" => halfLineBrownianD
local notation "hc₁" => (by norm_num : (1 : ℝ) ∈ Ioi 0)
local notation "hk₁" => (by norm_num : (0 : ℝ) < 1)
local notation "hk₂" => (by norm_num : (0 : ℝ) < 2)
local notation "q" => (⟨1,hc₁⟩ : Ioi (0 : ℝ))
local notation "v" => (⟨2,by norm_num⟩ : Ioi (0 : ℝ))
local notation "huv" => (by norm_num : (q : ℝ) < (v : ℝ))
local notation "hN" => (fun _ hx _ hy hxy => halfLineBrownian_noise hx hy hxy)
local notation "hd" => (fun x (_hx : x ∈ Ioi (0 : ℝ)) => (congrFun halfLineBrownian_dualDrift x).symm)

/-- Literal one-particle lifetime killing of the Brownian coefficients. -/
def halfLineBrownianKilledKernel (t : ℝ≥0) : Kernel HalfLineBrownianState HalfLineBrownianState :=
  actualFellerKMKernel (n := 1) X R hNull hc₁ hk₁ t

/-- The printed BES(3) semigroup, with the actual killed kernel and h(x)=x. -/
def besselThreeKernel (t : ℝ≥0) : Kernel HalfLineBrownianState HalfLineBrownianState :=
  let _ : IsFiniteKernel (halfLineBrownianKilledKernel X hNull t) :=
    actualFellerKMKernel_isFinite X R hNull hc₁ hk₁ t
  hTransform (halfLineBrownianKilledKernel X hNull t) 1 halfLineBrownianH

/-- The actual reflecting Brownian transition, read on its fixed-time interior. -/
def halfLineBrownianReflectedKernel (t : ℝ≥0) : Kernel HalfLineBrownianState HalfLineBrownianState :=
  regularInteriorUpperKernel halfLineBrownianR.isOpen
    (Y.actualOneWallUpperKernel (m := 1) G R D hNull hc₁ hk₂ 0 halfLineBrownian_lipschitz
      scalarLinearYWModulus hN q v t)

/-- Reflection is conservative, so the unit lower weight is genuinely harmonic. -/
theorem halfLineBrownian_unitEigen (t : ℝ≥0) (x : HalfLineBrownianState) :
    ∫⁻ _y, (1 : ℝ≥0∞) ∂regularInteriorUpperKernel halfLineBrownianR.isOpen
      (Y.actualOneWallUpperKernel (m := 1) G R D hNull hc₁ hk₂ 0 halfLineBrownian_lipschitz
        scalarLinearYWModulus hN q v t) x = 1 := by
  simpa only [lintegral_const,one_mul] using
    Y.halfLineBrownian_rankOne_interior_mass_one G R D hNull hc₁ hk₂ 0 halfLineBrownian_lipschitz
      scalarLinearYWModulus hN q v q huv halfLineBrownian_upperSigma_two t x

theorem halfLineBrownian_unitEigen_for_coupling :
    ∀ t x, ∫⁻ _y, (1 : ℝ≥0∞) ∂regularInteriorUpperKernel halfLineBrownianR.isOpen
      (Y.actualOneWallUpperKernel (m := 1) G R D hNull hc₁
        (one_div_pos.mpr (mul_pos (halfLineBrownianR.positive 1 hc₁) hk₁)) 0 halfLineBrownian_lipschitz
        scalarLinearYWModulus hN q v t) x = fellerDoobEigenvalue 0 t * 1 := by
  intro t x
  have h := halfLineBrownian_unitEigen Y G hNull t x
  norm_num [halfLineBrownianA,fellerDoobEigenvalue] at *
  exact h

private theorem halfLineBrownian_unitTransform {A : Type*} [MeasurableSpace A]
    (K : Kernel A A) [IsSFiniteKernel K] : hTransform K 1 (fun _ => 1) = K := by
  simp only [hTransform,weightedKernel,inv_one,mul_one,div_one]
  ext1 x
  rw [Kernel.withDensity_apply _ measurable_const,withDensity_const,one_smul]

/-- The lower source Doob transform by one is exactly reflection. -/
theorem halfLineBrownianReflectedKernel_eq_source (t : ℝ≥0) :
    actualAbsorbingLeftEqualLowerDoobKernel (n := 0) Y G R R D hd hNull hc₁ hk₁
      0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q q v huv halfLineBrownian_upperSigma
      0 (fun _ => 1) t = halfLineBrownianReflectedKernel Y G hNull t := by
  simp only [actualAbsorbingLeftEqualLowerDoobKernel,fellerDoobEigenvalue,zero_mul,
    Real.exp_zero,ENNReal.ofReal_one,halfLineBrownian_unitTransform,halfLineBrownianReflectedKernel]
  norm_num [halfLineBrownianA]

include Y G in
/-- The harmonicity of x for the actual killed Brownian kernel is derived
from the reflected unit eigenrelation and the actual fibre integral. -/
theorem halfLineBrownian_killed_coordinate_harmonic (t : ℝ≥0) (x : HalfLineBrownianState) :
    ∫⁻ y, halfLineBrownianH y ∂halfLineBrownianKilledKernel X hNull t x = halfLineBrownianH x := by
  have h := actualAbsorbingLeftEqualNormalizer_eigen (n := 0) X Y G R R D D hd hNull hc₁ hk₁
    0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q q v huv halfLineBrownian_upperSigma
    0 halfLineBrownian_lipschitz 0 (fun _ => 1) measurable_const
    (halfLineBrownian_unitEigen_for_coupling Y G hNull) t x
  simpa only [halfLineBrownian_normalizer,fellerDoobEigenvalue,zero_mul,Real.exp_zero,
    ENNReal.ofReal_one,one_mul,halfLineBrownianKilledKernel] using h

/-- The generic source transform is this literal killed-Brownian h-transform. -/
theorem besselThreeKernel_eq_source (t : ℝ≥0) :
    besselThreeKernel X hNull t = actualAbsorbingLeftEqualUpperDoobKernel (n := 0)
      X R hNull hc₁ hk₁ 0 (fun _ => 1) t := by
  have hH : actualAbsorbingLeftEqualNormalizer (n := 0) (c := 1) (k := 1) R (fun _ => 1) =
      halfLineBrownianH := funext halfLineBrownian_normalizer
  simp only [besselThreeKernel,halfLineBrownianKilledKernel,actualAbsorbingLeftEqualUpperDoobKernel,
    fellerDoobEigenvalue,zero_mul,Real.exp_zero,ENNReal.ofReal_one,hH]

include Y G in
/-- A genuine Markov semigroup, rather than an assumed killed harmonicity input. -/
theorem besselThreeKernel_semigroup :
    besselThreeKernel X hNull 0 = Kernel.id ∧
    (∀ t, IsMarkovKernel (besselThreeKernel X hNull t)) ∧
    ∀ s t, besselThreeKernel X hNull (s+t) = besselThreeKernel X hNull t ∘ₖ besselThreeKernel X hNull s := by
  simpa only [← besselThreeKernel_eq_source X hNull] using
    actualAbsorbingLeftEqualUpperDoob_semigroup (n := 0) X Y G R R D D hd hNull hc₁ hk₁
      0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q q v huv halfLineBrownian_upperSigma
      0 halfLineBrownian_lipschitz 0 (fun _ => 1) measurable_const
      (halfLineBrownian_unitEigen_for_coupling Y G hNull) halfLineBrownian_normalizer_pos_finite

end InterlacingDiffusions.Stochastic.ScalarStartLaw
