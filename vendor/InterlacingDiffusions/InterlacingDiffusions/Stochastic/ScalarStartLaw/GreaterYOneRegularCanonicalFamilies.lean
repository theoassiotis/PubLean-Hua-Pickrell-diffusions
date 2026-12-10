module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedCanonicalFamilies
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightContinuousCoupling

/-! The scalar reference kernels for an original absorbing wall and its
reflected Siegmund dual on the common constructed Brownian space. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open RandomInitialSourceBrownianBasis

attribute [local instance] gaussianSequenceMeasure_probability completion_probability

local notation "P" => gaussianSequenceMeasure
local notation "B" => constructedBrownian
local notation "scalarBM" => constructedBrownian_isBrownianReal
local notation "hC" => scalar_isBrownian P B scalarBM
local notation "ℱ" => scalarFiltration P B scalarBM
local notation "canonAdapted" => scalar_adapted P B scalarBM
local notation "canonIndep" => scalar_indep_past P B scalarBM
local notation "hNull" => scalar_null_initial P B scalarBM

/-- Scalar families for the literal p, full cumulative, and reflected
dual density at a single regular absorbing endpoint of the primal. -/
structure GreaterYOneRegularCanonicalFamilies (a b : ℝ → ℝ) (I : Set ℝ) (c : ℝ)
    (isLower : Bool) (wall : ℝ) (L : ℝ≥0) where
  dualDrift : ℝ → ℝ
  agreement : EqOn dualDrift (fun z => deriv a z-b z) I
  dualRegular : ScalarDiffusionRegularOn a dualDrift I
  dualLimits : ScalarRegularEndpointLimits a dualDrift I wall
  dualLipschitz : LipschitzOnWith L dualDrift I
  interior : ScalarInteriorExhaustion I c
  oneWall : ScalarOneWallExhaustion I isLower wall
  primal : LifetimeScalarKernelFamily a b interior hC ℱ canonAdapted canonIndep
  reflectedDual : OneWallLifetimeKernelFamily a dualDrift oneWall hC ℱ canonAdapted canonIndep
  reversedDual : LifetimeScalarKernelFamily a (fun z => deriv a z-dualDrift z) interior hC ℱ canonAdapted canonIndep

variable {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {isLower : Bool}
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hc : c ∈ I) (hWall : wall ∈ closure I)
  (hSide : ∀ z ∈ I, if isLower then wall < z else z < wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L (fun z => deriv a z-b z) I)
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

include R D hc hWall hSide hb hρ hNoise in
theorem exists_greaterYOneRegularCanonicalFamilies :
    Nonempty (GreaterYOneRegularCanonicalFamilies a b I c isLower wall L) := by
  obtain ⟨d,hd,Rd,Dd⟩ := D.exists_dual_extension R
  obtain ⟨E⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected hc
  let W := ScalarOneWallExhaustion.ofInterior E R.ordConnected hWall hSide
  have hbd : LipschitzOnWith L d I := lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => by
    rw [hd hx,hd hy]
    exact hb.dist_le_mul x hx y hy
  obtain ⟨X⟩ := exists_lifetimeScalarKernelFamily_of_regular hC ℱ canonAdapted canonIndep (fun N _ => hNull N) R hc E
  obtain ⟨Y⟩ := exists_oneWallLifetimeKernelFamily_of_bcPlus (E := W)
    (hB := hC) (hBa := canonAdapted) (hind := canonIndep) hNull Rd Dd L hbd hρ hNoise hWall hSide
  obtain ⟨G⟩ := exists_lifetimeScalarKernelFamily_of_regular hC ℱ canonAdapted canonIndep (fun N _ => hNull N) Rd.dual hc E
  exact ⟨⟨d,hd,Rd,Dd,hbd,E,W,X,Y,G⟩⟩

/-- Choose the actual scalar families constructed from the original endpoint data. -/
def greaterYOneRegularCanonicalFamilies : GreaterYOneRegularCanonicalFamilies a b I c isLower wall L :=
  (exists_greaterYOneRegularCanonicalFamilies R D hc hWall hSide L hb hρ hNoise).some

variable (hRight : ∀ z ∈ I, z < wall) {k : ℝ} (hk : 0 < k)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerLowerN a b I c k q₀.val = ⊤)
  (Lb : ℝ≥0) (hPrimal : LipschitzOnWith Lb b I)
  {n : ℕ}

local notation "S" => greaterYOneRegularCanonicalFamilies (isLower := false)
  R D hc hWall hRight L hb hρ hNoise

include huv hEnd hPrimal in
/-- The absorbing-right Theorem 2.19 branch with constructed scalar
reference families and constructed independent Brownian drivers. -/
theorem actualGreaterYOneRegularRightConstructedCoupling
    (x : interiorStrictChamber I (n+1)) (rate : ℝ) (h : interiorStrictChamber I (n+2) → ℝ≥0∞) :
    type_of% (actualGreaterYOneRegularRightContinuousCoupling (S).primal (S).reflectedDual (S).reversedDual
      R (S).dualRegular D (S).dualLimits (S).agreement hNull hc hk L (S).dualLipschitz hρ hNoise q₀ u v huv
      hEnd Lb hPrimal x rate h) :=
  actualGreaterYOneRegularRightContinuousCoupling (S).primal (S).reflectedDual (S).reversedDual
    R (S).dualRegular D (S).dualLimits (S).agreement hNull hc hk L (S).dualLipschitz hρ hNoise q₀ u v huv
    hEnd Lb hPrimal x rate h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
