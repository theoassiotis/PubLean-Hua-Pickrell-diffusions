module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularAbsorbingRightAClosedJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularAbsorbingRightBClosedJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularAbsorbingRightContactFlux
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointClosedBlock
public import InterlacingDiffusions.Analysis.C12JointScalarJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightBlockRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularAbsorbingRightBlockContact

/-! Actual four-block chart at the absorbing primal right wall for the opposite unequal-size configuration. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open OneWallLifetimeKernelFamily

section Entries
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerLowerN a b I c k q₀.val = ⊤)

local notation "mhat" => scalarScaleDensity a b c k
local notation "kd" => 1/(a c*k)
local notation "hkd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "p" => actualLifetimeRegularDensity X R hNull hc hk
local notation "pd" => Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc hkd

local notation "C₀" => absorbingRightBlockC Y G R R' D' hNull hc hk L hbd hρ hNoise u v

include X D hd q₀ huv hEnd in
/-- The stable closed C entry is the actual terminal derivative of the
normalized reflected D density at every physical start. -/
theorem absorbingRightBlockC_hasDerivAt_normalized_D
    {t x : ℝ} (ht : 0 < t) (hx : x ∈ insert wall I) (z : I) :
    HasDerivAt (fun w => pd t.toNNReal u v x w / mhat w) (C₀ t x z.val) z.val := by
  obtain ⟨F,_,hCD,_⟩ := exists_regularAbsorbingRight_CEntry_closed_jets_of_normalized_D
    X Y G R R' D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd D
  have h := hCD z t ht x hx
  exact h.congr_deriv h.deriv.symm

include X D hd q₀ huv hEnd in
/-- The literal determinant cancels at either adjacent upper contact,
including an incident contact at the absorbing right wall. -/
theorem absorbingRightBlock_contact_neumann
    {nx ny : ℕ} (rank : Matrix (Fin nx) (Fin ny) ℝ) (xp : Fin nx → I) (yp : Fin ny → I)
    (x : Fin nx → ℝ) (y : Fin ny → ℝ) (i : Fin nx) (j : Fin ny)
    (hxy : x i = y j) (hy : y j ∈ insert wall I) {t : ℝ≥0} (ht : 0 < t) :
    let K (x : Fin nx → ℝ) : Matrix (Fin nx ⊕ Fin ny) (Fin nx ⊕ Fin ny) ℝ :=
      Matrix.fromBlocks (fun i k => p t (x i) (xp k).val)
        (fun i k => mhat (yp k).val * (X.absorbedRealCDF t (x i) (yp k).val-rank i k))
        (fun j k => C₀ t (y j) (xp k).val) (fun j k => pd t u v (y j) (yp k).val)
    HasDerivWithinAt (fun r => (K (Function.update x i r)).det) 0 (Iic wall) (x i) := by
  apply regularAbsorbingRight_block_contact_neumann X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
    q₀ u v huv hEnd (fun z t x => C₀ t x z.val)
  · exact fun z t ht x hx => absorbingRightBlockC_eq_primal_derivative X Y G R R' D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd ht hx z
  · intro z t ht
    exact absorbingRightBlockC_hasDerivAt_normalized_D X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
      q₀ u v huv hEnd ht (mem_insert wall I) z
  · exact hxy
  · exact hy
  · exact ht

end Entries
end InterlacingDiffusions.Stochastic.ScalarStartLaw
