module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularCDRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointClosedCD

/-! The literal finite two-wall block with absorbed primal and reflected
Siegmund dual in the opposite unequal orientation. Both terminal rows
are observed in the physical interior. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Matrix Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
  (hlu : l < u) (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c k : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u) (hk : 0 < k)

local notation "I" => Ioo l u
local notation "mid" => ((l+u)/2)
local notation "m" => scalarSpeedDensity E.diffusion E.drift mid 1
local notation "aRow" => closedActualDualDensity G hNull hc hk
local notation "bRow" => (fun (y : I) (t x : ℝ) => F.reverseAbsorbedRealCDF t.toNNReal (projIcc l u hlu.le x) y)
local notation "cRow" => F.reverseAbsorbedCEntry hlu hNull L hb R
local notation "dRow" => F.reflectedLebesgueDensity hlu hNull L hb R

variable {nx ny : ℕ}
local notation "ι" => Fin nx ⊕ Fin ny

/-- The physical block uses the actual full absorbed CDF, the literal
killed primal density and the actual reflected dual densities. -/
def reverseAbsorbedBlockMatrix (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (t : ℝ) (w : ι → ℝ) (z : ι → I) : Matrix ι ι ℝ :=
  Matrix.of fun i j =>
    match i,j with
    | .inl i,.inl j => aRow t (w (.inl i)) (z (.inl j)).val
    | .inl i,.inr j => m (z (.inr j)).val * (bRow (z (.inr j)) t (w (.inl i)) - rank i j)
    | .inr i,.inl j => cRow t (w (.inr i)) (z (.inl j)).val
    | .inr i,.inr j => dRow t.toNNReal (w (.inr i)) (z (.inr j)).val


local notation "M" => F.reverseAbsorbedBlockMatrix hlu hNull L hb R G hc hk

/-- Ambient terminal density, with both terminal coordinates in the
physical interior. The starts can be on the closed physical carrier. -/
def reverseAbsorbedBlockDensity (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (t : ℝ) (w z : ι → ℝ) : ℝ :=
  if hz : ∀ i, z i ∈ I then (M rank t w (fun i => ⟨z i,hz i⟩)).det else 0

/-- Test the signed determinant on a measure supported in the terminal
interior. This definition also allows a zero extension on ambient sets. -/
def reverseAbsorbedProductBlockTest (μ : Measure (ι → ℝ))
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (f : (ι → ℝ) → ℝ) (t : ℝ) (w : ι → ℝ) : ℝ :=
  ∫ z, f z * F.reverseAbsorbedBlockDensity hlu hNull L hb R G hc hk rank t w z ∂μ

/-- At a lower collision two actual lower determinant rows coincide. -/
theorem reverseAbsorbedBlockDensity_eq_zero_of_lower_collision
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ℝ) (w z : ι → ℝ)
    {i j : Fin ny} (hij : i ≠ j) (hw : w (.inr i) = w (.inr j)) :
    F.reverseAbsorbedBlockDensity hlu hNull L hb R G hc hk rank t w z = 0 := by
  unfold reverseAbsorbedBlockDensity
  split_ifs
  · apply Matrix.det_zero_of_row_eq (i := Sum.inr i) (j := Sum.inr j) (fun h => hij (Sum.inr.inj h))
    funext q
    cases q <;> simp only [reverseAbsorbedBlockMatrix,Matrix.of_apply,hw]
  · rfl

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
