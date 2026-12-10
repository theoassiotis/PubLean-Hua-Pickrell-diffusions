module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.HalfLineBrownianPairFibre
import Mathlib.Tactic

/-! Actual lower BES(3) and upper reflecting-Brownian pair semigroups
for the positive-first-coordinate branch of Proposition 3.6. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open RandomInitialSourceBrownianBasis
attribute [local instance] gaussianSequenceMeasure_probability completion_probability

local notation "X" => halfLineBrownianCanonicalKilled
local notation "Y" => halfLineBrownianCanonicalFamilies.primal
local notation "G" => halfLineBrownianCanonicalFamilies.dual
local notation "hNull" =>
  scalar_null_initial gaussianSequenceMeasure constructedBrownian constructedBrownian_isBrownianReal
local notation "R" => halfLineBrownianR
local notation "D" => halfLineBrownianD
local notation "hc₁" => (by norm_num : (1 : ℝ) ∈ Ioi 0)
local notation "hk₁" => (by norm_num : (0 : ℝ) < 1)
local notation "q" => (⟨1,hc₁⟩ : Ioi (0 : ℝ))
local notation "v" => (⟨2,by norm_num⟩ : Ioi (0 : ℝ))
local notation "hN" => (fun _ hx _ hy hxy => halfLineBrownian_noise hx hy hxy)
local notation "Λ" => actualAbsorbingLeftEqualNormalizedLink (n := 0) (c := 1) (k := 1) R (fun _ => 1)
local notation "Q" => actualAbsorbingLeftEqualJointDoobKernel (n := 0) X Y G R R D hNull hc₁ hk₁
  0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q v 0 (fun _ => 1)

local notation "hk₂" => (by norm_num : (0 : ℝ) < 2)
local notation "huv" => (by norm_num : (q : ℝ) < (v : ℝ))
local notation "hHb" => (((measurable_pi_apply 0).comp measurable_subtype_coe).ennreal_ofReal :
  Measurable halfLineBrownianH)

private theorem halfLineBrownianPair_castKernel
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
    {a d b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (hd : d = b) (F : LifetimeScalarKernelFamily a d E hB ℱ hBa hind)
    (Rd : ScalarDiffusionRegularOn a d I) (Rb : ScalarDiffusionRegularOn a b I)
    (hNull₀ : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N) (hc : c ∈ I)
    {k l : ℝ} (hk : 0 < k) (hl : 0 < l) (t : ℝ≥0) :
    actualFellerKMKernel (n := 1) F Rd hNull₀ hc hk t =
      actualFellerKMKernel (n := 1) ((congrArg (fun β => LifetimeScalarKernelFamily a β E hB ℱ hBa hind) hd).mp F) Rb hNull₀ hc hl t := by
  subst d
  simp only [eq_mp_eq_cast,cast_eq]
  rw [actualFellerKMKernel_rankOne F Rd hNull₀ hc hk t,
    actualFellerKMKernel_rankOne F Rb hNull₀ hc hl t]

/-- The dual row in the source coupling is the same actual killed Brownian row. -/
theorem halfLineBrownianPair_dualKernel_eq (t : ℝ≥0) :
    actualFellerKMKernel (n := 1) G halfLineBrownianR.dual hNull hc₁
      (one_div_pos.mpr (mul_pos (halfLineBrownianR.positive 1 hc₁) hk₁)) t =
      halfLineBrownianKilledKernel X hNull t := by
  exact halfLineBrownianPair_castKernel halfLineBrownian_dualDrift G halfLineBrownianR.dual R hNull hc₁
    (one_div_pos.mpr (mul_pos (halfLineBrownianR.positive 1 hc₁) hk₁)) hk₁ t

/-- The source's lower eigenfunction is genuinely harmonic for the actual killed row. -/
theorem halfLineBrownianPair_lowerEigen (t : ℝ≥0) (y : HalfLineBrownianState) :
    ∫⁻ z, halfLineBrownianH z ∂actualFellerKMKernel (n := 1) G halfLineBrownianR.dual hNull hc₁
      (one_div_pos.mpr (mul_pos (halfLineBrownianR.positive 1 hc₁) hk₁)) t y =
      fellerDoobEigenvalue 0 t * halfLineBrownianH y := by
  have h := halfLineBrownian_killed_coordinate_harmonic X Y G hNull t y
  rw [halfLineBrownianPair_dualKernel_eq]
  simpa [fellerDoobEigenvalue] using h

private theorem halfLineBrownianPair_transform_congr {A : Type*} [MeasurableSpace A]
    (K L : Kernel A A) [IsSFiniteKernel K] [IsSFiniteKernel L]
    (hKL : K = L) (h : A → ℝ≥0∞) : hTransform K 1 h = hTransform L 1 h := by
  subst L
  rfl

/-- The lower transformed kernel is the previously checked BES(3) kernel. -/
theorem halfLineBrownianPair_lowerDoob_eq_bessel (t : ℝ≥0) :
    actualFellerKMDoobKernel (n := 1) G halfLineBrownianR.dual hNull hc₁
      (one_div_pos.mpr (mul_pos (halfLineBrownianR.positive 1 hc₁) hk₁))
      t (fellerDoobEigenvalue 0 t) halfLineBrownianH = besselThree t := by
  let _ : IsFiniteKernel (actualFellerKMKernel (n := 1) G halfLineBrownianR.dual hNull hc₁
      (one_div_pos.mpr (mul_pos (halfLineBrownianR.positive 1 hc₁) hk₁)) t) :=
    actualFellerKMKernel_isFinite G halfLineBrownianR.dual hNull hc₁
      (one_div_pos.mpr (mul_pos (halfLineBrownianR.positive 1 hc₁) hk₁)) t
  let _ : IsFiniteKernel (halfLineBrownianKilledKernel X hNull t) :=
    actualFellerKMKernel_isFinite X R hNull hc₁ hk₁ t
  simp only [actualFellerKMDoobKernel,besselThree,besselThreeKernel,fellerDoobEigenvalue,
    zero_mul,Real.exp_zero,ENNReal.ofReal_one]
  exact halfLineBrownianPair_transform_congr _ _ (halfLineBrownianPair_dualKernel_eq t) halfLineBrownianH

/-- Actual two-particle reflecting Brownian motion killed at collision,
read on its positive fixed-time interior carrier. -/
def halfLineBrownianPairKilledKernel (t : ℝ≥0) : Kernel HalfLineBrownianPairState HalfLineBrownianPairState :=
  regularInteriorUpperKernel halfLineBrownianR.isOpen
    ((Y).actualOneWallUpperKernel (m := 2) G R D hNull hc₁ hk₁
      0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q v t)

instance halfLineBrownianPairKilledKernel_isFinite (t : ℝ≥0) :
    IsFiniteKernel (halfLineBrownianPairKilledKernel t) := by
  let _ := (Y).actualOneWallUnequalUpperKernel_isFinite (n := 0) G R D hNull hc₁ hk₁
    0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q q v huv halfLineBrownian_upperSigma t
  exact regularInteriorUpperKernel_isFinite halfLineBrownianR.isOpen _

/-- The two reflecting Brownian motions conditioned not to intersect,
with exactly the source h=(x₂²-x₁²)/2 and actual reflecting KM rows. -/
def halfLineBrownianPairKernel (t : ℝ≥0) : Kernel HalfLineBrownianPairState HalfLineBrownianPairState :=
  (Y).actualOneWallUnequalUpperDoobKernel (n := 0) G R D hNull hc₁ hk₁
    0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q q v huv halfLineBrownian_upperSigma
    t 0 halfLineBrownianH

/-- The upper semigroup is exactly the reflecting collision-killed
h-transform by one half of the difference of squares. -/
theorem halfLineBrownianPairKernel_eq_hTransform (t : ℝ≥0) :
    halfLineBrownianPairKernel t = hTransform (halfLineBrownianPairKilledKernel t) 1 halfLineBrownianPairH := by
  have hH : actualOneWallUnequalNormalizer (wall := 0) (a := halfLineBrownianA) (b := halfLineBrownianB)
      (c := 1) (k := 1) (n := 0) halfLineBrownianR.isOpen halfLineBrownianH = halfLineBrownianPairH :=
    funext halfLineBrownianPair_normalizer
  simp only [halfLineBrownianPairKernel,OneWallLifetimeKernelFamily.actualOneWallUnequalUpperDoobKernel,
    actualOneWallUnequalInteriorUpperDoobKernel,halfLineBrownianPairKilledKernel,
    fellerDoobEigenvalue,zero_mul,Real.exp_zero,ENNReal.ofReal_one,hH]

/-- The displayed pair transitions form a genuine Markov semigroup. -/
theorem halfLineBrownianPairKernel_semigroup :
    halfLineBrownianPairKernel 0 = Kernel.id ∧
    (∀ t, IsMarkovKernel (halfLineBrownianPairKernel t)) ∧
    ∀ s t, halfLineBrownianPairKernel (s+t) = halfLineBrownianPairKernel t ∘ₖ halfLineBrownianPairKernel s := by
  exact (Y).actualOneWallUnequalUpperDoobKernel_semigroup (n := 0) G R D hNull hc₁ hk₁
    0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q q v huv halfLineBrownian_upperSigma
    0 halfLineBrownianH hHb halfLineBrownianPair_lowerEigen halfLineBrownianPair_normalizer_pos_finite

end InterlacingDiffusions.Stochastic.ScalarStartLaw
