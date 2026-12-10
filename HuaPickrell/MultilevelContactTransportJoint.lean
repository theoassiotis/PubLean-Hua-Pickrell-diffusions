module

public import HuaPickrell.MultilevelSourceData
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularJointStateRestartKernel

/-! The actual joint Doob transitions of two adjacent Hua–Pickrell rows. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace HuaPickrell.Multilevel

local notation "whole" => (univ : Set ℝ)

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Time → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration Time m}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ r t, r ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B r ω) inferInstance) (ℱ r) P}
  {E : ScalarInteriorExhaustion whole 0}

/-- The joint semigroup before taking either of the two row marginals. -/
def hpJointTransitions (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (s : ℂ) (n : ℕ)
    (F : LifetimeScalarKernelFamily a (drift s (n+2)) E hB ℱ hBa hind)
    (G : LifetimeScalarKernelFamily a (fun x => deriv a x - drift s (n+2) x) E hB ℱ hBa hind) :
    MarkovTransitionFamily (UnequalInitialLive whole (n+1)) :=
  let r := rowRegularity s n
  let C := rowCoefficients s n
  actualNonregularJointDoobTransitionFamily F G (hp_fibre_regular s (n+2)) hNull r.c_mem r.k_pos
    (eigenvalue s (n+2)) (physicalLowerWeight s (n+1)) r.v_mem
    (r.lower_inaccessible rfl) (r.upper_inaccessible rfl) C.L C.K C.drift_lipschitz
    C.modulus C.noise_le (measurable_physicalLowerWeight s (n+1))
    (hpNonregularSourceData hNull s n E F G).lower_weight_pos_fin
    (hpNonregularSourceData hNull s n E F G).lower_eigen

end HuaPickrell.Multilevel
