module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularCanonicalFamilies
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUnequalSemigroup

/-! Source-facing unequal two-regular-wall kernel, using the constructed
Brownian bases for both the scalar coefficient chart and the actual SDER. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ScalarTwoRegularSiegmundFamily

attribute [local instance] constructedScalarMeasure_probability

variable {a b : ℝ → ℝ} {l u c : ℝ} {n : ℕ}
  (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u)) (hc : c ∈ Ioo l u)

local notation "C" => canonicalTwoRegularFamilies R hlu Dₗ Dᵤ hc
local notation "F" => TwoRegularCanonicalFamilies.primal C
local notation "G" => TwoRegularCanonicalFamilies.dual C
local notation "Chart" => TwoRegularCanonicalFamilies.extension C
local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)

/-- The actual two-wall kernel under the source diffusion hypotheses,
with the finite independent Brownian basis constructed internally. -/
def canonicalTwoRegularUnequalKernel (t : ℝ≥0) : Kernel Live Live :=
  (F).actualTwoRegularUnequalSemigroupKernel hlu constructedScalarFiltration_null_initial L hb R G hc t

local notation "K" => canonicalTwoRegularUnequalKernel (n := n) R hlu Dₗ Dᵤ L hb hc

@[simp] theorem canonicalTwoRegularUnequalKernel_zero : K 0 = Kernel.id :=
  (F).actualTwoRegularUnequalSemigroupKernel_zero hlu constructedScalarFiltration_null_initial L hb R G hc

theorem canonicalTwoRegularUnequalKernel_add (s t : ℝ≥0) : K (s+t) = K t ∘ₖ K s :=
  TwoRegularJointStage.actualTwoRegularUnequalSemigroupKernel_add (n := n)
    F hlu constructedScalarFiltration_null_initial L hb R Dₗ Dᵤ G hc s t

theorem canonicalTwoRegularUnequalKernel_isFinite (t : ℝ≥0) : IsFiniteKernel (K t) :=
  (F).actualTwoRegularUnequalSemigroupKernel_isFinite hlu constructedScalarFiltration_null_initial L hb R G hc t

/-- The canonical transition at positive time has the literal unequal
block density of Proposition 5.6 in the ambient coordinates. -/
theorem map_canonicalTwoRegularUnequalKernel_pos {t : ℝ≥0} (ht : 0 < t) (z : Live) :
    let p := (F).reflectedLebesgueDensity hlu constructedScalarFiltration_null_initial L hb R t
    let pY := actualLifetimeRegularDensity G (dualInteriorRegular (E := Chart))
      constructedScalarFiltration_null_initial hc
      (one_div_pos.mpr (mul_pos ((Chart).regular.positive c (mem_univ c)) one_pos)) t
    Measure.map (Subtype.val : Live → ((Fin (n+2) → ℝ) × (Fin (n+1) → ℝ))) (K t z) =
      (terminalInterlacingVolume {w | unequalInterlaces w.1 w.2} (Ioo l u)).withDensity
        (fun w => ENNReal.ofReal (BlockFormula.unequalDensity p ((F).reflectedClosedRealCDF hlu t)
          pY (scalarScaleDensity a b c 1) z.val.1 w.1 z.val.2 w.2)) := by
  intro p pY
  have h := (F).map_actualTwoRegularUnequalBlockKernel_apply hlu constructedScalarFiltration_null_initial
    L hb R G hc ⟨t,ht⟩ z
  unfold canonicalTwoRegularUnequalKernel
  rw [(F).actualTwoRegularUnequalSemigroupKernel_pos hlu constructedScalarFiltration_null_initial
    L hb R G hc t ht]
  exact h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
