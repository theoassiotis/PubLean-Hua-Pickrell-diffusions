module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularCanonicalFamilies
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftContinuousCoupling

/-! Construction of the scalar reference families for the continuous
absorbing-left normalized coupling. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open RandomInitialSourceBrownianBasis

attribute [local instance] gaussianSequenceMeasure_probability completion_probability

local notation "P" => gaussianSequenceMeasure
local notation "B" => constructedBrownian
local notation "scalarBM" => constructedBrownian_isBrownianReal
local notation "hC" => scalar_isBrownian P B scalarBM
local notation "ℱ" => scalarFiltration P B scalarBM
local notation "hBaᵣ" => (fun t => ((scalar_adapted P B scalarBM) t).neg)
local notation "hindᵣ" => indep_brownianIncrement_neg ℱ (scalar_indep_past P B scalarBM)
local notation "hNull" => scalar_null_initial P B scalarBM

variable {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {L : ℝ≥0}
  (S : GreaterYOneRegularCanonicalFamilies a b I c true wall L)

local notation "Iᵣ" => (fun z : ℝ => -z) ⁻¹' I
local notation "aᵣ" => fun z : ℝ => a (-z)
local notation "bᵣ" => fun z : ℝ => -b (-z)
local notation "dᵣ" => fun z : ℝ => -S.dualDrift (-z)

/-- The actual mirrored scalar kernels on the reflected exhaustions of
the already constructed original scalar families. -/
structure GreaterYOneRegularLeftReflectedFamilies where
  primal : LifetimeScalarKernelFamily aᵣ bᵣ S.interior.reflectSpace (hC).neg ℱ hBaᵣ hindᵣ
  reflectedDual : OneWallLifetimeKernelFamily aᵣ dᵣ S.oneWall.reflectSpace (hC).neg ℱ hBaᵣ hindᵣ
  reversedDual : LifetimeScalarKernelFamily aᵣ (fun z => deriv aᵣ z-dᵣ z)
    S.interior.reflectSpace (hC).neg ℱ hBaᵣ hindᵣ

variable (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) (hWall : wall ∈ closure I)
  (hSide : ∀ z ∈ I, wall < z) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "hcᵣ" => (reflectedScalarStart (⟨c,hc⟩ : I)).property

include R hc hWall hSide hρ hNoise in
theorem exists_greaterYOneRegularLeftReflectedFamilies : Nonempty (GreaterYOneRegularLeftReflectedFamilies S) := by
  have hSideᵣ (z : ℝ) (hz : z ∈ Iᵣ) : if false then -wall < z else z < -wall := by
    change z < -wall
    simpa only [neg_neg] using neg_lt_neg (hSide (-z) hz)
  have hWallᵣ : -wall ∈ closure Iᵣ := by
    have hm : MapsTo (fun z : ℝ => -z) I Iᵣ := fun z hz => by simpa only [mem_preimage,neg_neg] using hz
    exact hm.closure continuous_neg hWall
  obtain ⟨X⟩ := exists_lifetimeScalarKernelFamily_of_regular (hC).neg ℱ hBaᵣ hindᵣ
    (fun N _ => hNull N) R.reflectSpace hcᵣ S.interior.reflectSpace
  obtain ⟨Y⟩ := exists_oneWallLifetimeKernelFamily_of_bcPlus (E := S.oneWall.reflectSpace)
    (hB := (hC).neg) (hBa := hBaᵣ) (hind := hindᵣ) hNull S.dualRegular.reflectSpace
    (ScalarRegularEndpointLimits.reflectSpace S.dualRegular S.dualLimits) L
    (lipschitzOnWith_reflectSpace S.dualLipschitz) hρ (scalarNoiseBound_reflectSpace hNoise) hWallᵣ hSideᵣ
  obtain ⟨G⟩ := exists_lifetimeScalarKernelFamily_of_regular (hC).neg ℱ hBaᵣ hindᵣ
    (fun N _ => hNull N) S.dualRegular.reflectSpace.dual hcᵣ S.interior.reflectSpace
  exact ⟨⟨X,Y,G⟩⟩

/-- Choose the actual mirrored scalar reference families. -/
def greaterYOneRegularLeftReflectedFamilies : GreaterYOneRegularLeftReflectedFamilies S :=
  (exists_greaterYOneRegularLeftReflectedFamilies S R hc hWall hSide hρ hNoise).some

variable (D : ScalarRegularEndpointLimits a b I wall) (hDual : LipschitzOnWith L (fun z => deriv a z-b z) I)
  {k : ℝ} (hk : 0 < k) (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerUpperN a b I c k q₀.val = ⊤)
  (Lb : ℝ≥0) (hPrimal : LipschitzOnWith Lb b I) {n : ℕ}

local notation "original" => greaterYOneRegularCanonicalFamilies (isLower := true) R D hc hWall hSide L hDual hρ hNoise
local notation "reflected" => greaterYOneRegularLeftReflectedFamilies original R hc hWall hSide hρ hNoise

include huv hEnd hPrimal in
/-- The absorbing-left Theorem 2.19 branch with the scalar reference
families and independent Brownian drivers constructed from the source data. -/
theorem actualGreaterYOneRegularLeftConstructedCoupling
    (x : interiorStrictChamber I (n+1)) (rate : ℝ) (h : interiorStrictChamber I (n+2) → ℝ≥0∞) :
    type_of% (actualGreaterYOneRegularLeftContinuousCoupling
      (original).primal (original).reflectedDual (original).reversedDual
      (reflected).primal (reflected).reflectedDual (reflected).reversedDual
      R (original).dualRegular D (original).dualLimits (original).agreement hNull
      hc hk L (original).dualLipschitz hρ hNoise q₀ u v huv (reflectedScalarStart v) (reflectedScalarStart u)
      (neg_lt_neg huv) hEnd Lb hPrimal x rate h) :=
  actualGreaterYOneRegularLeftContinuousCoupling
    (original).primal (original).reflectedDual (original).reversedDual
    (reflected).primal (reflected).reflectedDual (reflected).reversedDual
    R (original).dualRegular D (original).dualLimits (original).agreement hNull
    hc hk L (original).dualLipschitz hρ hNoise q₀ u v huv (reflectedScalarStart v) (reflectedScalarStart u)
    (neg_lt_neg huv) hEnd Lb hPrimal x rate h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
