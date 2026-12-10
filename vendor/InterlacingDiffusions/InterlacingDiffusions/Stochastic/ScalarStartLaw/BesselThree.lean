module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BesselThreeCoupling
import Mathlib.Tactic

/-! Proposition 3.5 on actual constructed Brownian spaces, including
its normalized uniform initial fibre and the actual h(x)=x semigroup. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open RandomInitialSourceBrownianBasis ContinuousPathHorizon
attribute [local instance] gaussianSequenceMeasure_probability completion_probability

def halfLineBrownianCanonicalFamilies :=
  canonicalOneWallKernelFamilies halfLineBrownianR halfLineBrownianD
    (by norm_num : (1 : ℝ) ∈ Ioi 0) (by simp : (0 : ℝ) ∈ closure (Ioi 0))
    (isLower := true) (fun _ hx => hx) 0 halfLineBrownian_lipschitz
    scalarLinearYWModulus (fun _ hx _ hy hxy => halfLineBrownian_noise hx hy hxy)

/-- Actual killed half-line Brownian scalar family, using equality of the
constant original and dual drifts. -/
def halfLineBrownianCanonicalKilled :
    LifetimeScalarKernelFamily halfLineBrownianA halfLineBrownianB
      halfLineBrownianCanonicalFamilies.interior
      (scalar_isBrownian gaussianSequenceMeasure constructedBrownian constructedBrownian_isBrownianReal)
      (scalarFiltration gaussianSequenceMeasure constructedBrownian constructedBrownian_isBrownianReal)
      (scalar_adapted gaussianSequenceMeasure constructedBrownian constructedBrownian_isBrownianReal)
      (scalar_indep_past gaussianSequenceMeasure constructedBrownian constructedBrownian_isBrownianReal) := by
  simpa only [halfLineBrownian_dualDrift] using halfLineBrownianCanonicalFamilies.dual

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

/-- The canonical BES(3) transition is the actual killed Brownian h-transform. -/
def besselThree (t : ℝ≥0) : Kernel HalfLineBrownianState HalfLineBrownianState :=
  besselThreeKernel X hNull t

def halfLineReflectedBrownian (t : ℝ≥0) : Kernel HalfLineBrownianState HalfLineBrownianState :=
  halfLineBrownianReflectedKernel Y G hNull t

/-- The canonical BES(3) family has identity at zero, probability rows,
and the actual Chapman–Kolmogorov composition law. -/
theorem besselThree_semigroup :
    besselThree 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (besselThree t)) ∧
    ∀ s t, besselThree (s+t) = besselThree t ∘ₖ besselThree s :=
  besselThreeKernel_semigroup X Y G hNull

/-- A positive real number in the one-particle chamber. -/
def halfLineBrownianPoint (x : ℝ) (hx : 0 < x) : HalfLineBrownianState :=
  ⟨fun _ => x, (by
    intro i j hij
    have he : i = j := by omega
    exact (not_lt_of_ge he.ge hij).elim),fun _ => hx⟩

/-- Proposition 3.5, with the printed BES(3) meaning (killed Brownian
h-transform by x) and the normalized uniform [0,x] initial law. -/
theorem proposition35 (x : ℝ) (hx : 0 < x) :
    ∃ (ν : Measure HalfLineBrownianPath) (hν : IsProbabilityMeasure ν) (z₀ : HalfLineBrownianLive),
      letI := hν
      HasCanonicalOneWallReflectedSDER ν halfLineBrownianA halfLineBrownianB (Ioi 0)
        (InterlacingWallIndices.equal 1) true 0 ∧
      IndepFun (fun f : HalfLineBrownianPath => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0,
        (f t).1 ∈ interlacingLiveSet {z | equalInterlaces z.1 z.2}
          (insert 0 (Ioi 0)) (insert 0 (Ioi 0)) ∧ (f t).1.1 ∈ HalfLineBrownianState) ∧
      HasCanonicalEqualInteriorCouplingLaws ν z₀ (halfLineBrownianPoint x hx) Λ Q
        besselThree halfLineReflectedBrownian ∧
      ν.map (fun f => ((f 0).1.1 0,(f 0).1.2 0)) =
        ((ENNReal.ofReal x)⁻¹ • (volume : Measure ℝ).restrict (Icc 0 x)).map (Prod.mk x) := by
  obtain ⟨ν,hν,z₀,hSDER,hFresh,hPhysical,hLaws⟩ :=
    exists_besselThree_reflectedCoupling X Y G hNull (halfLineBrownianPoint x hx)
  let _ : IsProbabilityMeasure ν := hν
  refine ⟨ν,hν,z₀,hSDER,hFresh,hPhysical,hLaws,?_⟩
  simpa only [halfLineBrownianH,halfLineBrownianPoint] using halfLineBrownian_initialPair hLaws

end InterlacingDiffusions.Stochastic.ScalarStartLaw
