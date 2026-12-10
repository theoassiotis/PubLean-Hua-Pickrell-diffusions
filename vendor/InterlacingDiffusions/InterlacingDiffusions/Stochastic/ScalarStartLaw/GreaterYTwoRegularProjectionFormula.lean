module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularProjectionData
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularBlockFormula

/-! Exact compatibility of the finite physical block and the scalar
forms used by the two projection integrals. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 700000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u) {k : ℝ} (hk : 0 < k)

local notation "I" => Ioo l u
local notation "m" => scalarSpeedDensity E.diffusion E.drift ((l+u)/2) 1
local notation "p" => closedActualDualDensity G hNull hc hk
local notation "phat" => F.reflectedLebesgueDensity hlu hNull Lb hb R
local notation "C" => F.reverseAbsorbedCEntry hlu hNull Lb hb R
local notation "cdf" => F.reverseAbsorbedProjectionCDF hlu

/-- On the actual interior terminal carrier the raw physical determinant
is exactly the displayed four-block determinant used in finite integration. -/
theorem reverseAbsorbedBlockDensity_eq_fromBlocks {nx ny : ℕ}
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ℝ)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ)
    (hxp : ∀ i, xp i ∈ I) (hyp : ∀ j, yp j ∈ I) :
    F.reverseAbsorbedBlockDensity hlu hNull Lb hb R G hc hk rank t (Sum.elim x y) (Sum.elim xp yp) =
      (Matrix.fromBlocks (BlockFormula.A (p t) x xp)
        (fun i j => m (yp j)*(cdf t (x i) (yp j)-rank i j))
        (fun i j => C t (y i) (xp j)) (BlockFormula.D (phat t.toNNReal) y yp)).det := by
  have hm : ∀ i : Fin nx ⊕ Fin ny, Sum.elim xp yp i ∈ I := by
    intro i
    cases i with
    | inl i => exact hxp i
    | inr j => exact hyp j
  rw [reverseAbsorbedBlockDensity,dite_eq_left hm]
  congr 1
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => rfl
    | inr j =>
      change m (yp j)*(F.reverseAbsorbedRealCDF t.toNNReal (projIcc l u hlu.le (x i)) ⟨yp j,hyp j⟩-rank i j) =
        m (yp j)*(cdf t (x i) (yp j)-rank i j)
      rw [F.reverseAbsorbedProjectionCDF_eq hlu (hyp j)]
  | inr i => cases j <;> rfl

/-- Away from the measure-zero physical lower endpoints, the physical
C row is the literal normalized derivative of the closed primal density. -/
theorem reverseAbsorbedBlockDensity_eq_diffusionBlockDensity {nx ny : ℕ}
    (rank : Matrix (Fin nx) (Fin ny) ℝ) {t : ℝ} (ht : 0 < t)
    (x xp : Fin nx → ℝ) (y yp : Fin ny → ℝ)
    (hxp : ∀ i, xp i ∈ I) (hy : ∀ i, y i ∈ I) (hyp : ∀ j, yp j ∈ I) :
    F.reverseAbsorbedBlockDensity hlu hNull Lb hb R G hc hk rank t (Sum.elim x y) (Sum.elim xp yp) =
      diffusionBlockDensity rank (p t) (cdf t) (phat t.toNNReal) m x xp y yp := by
  rw [F.reverseAbsorbedBlockDensity_eq_fromBlocks hlu hNull Lb hb R G hc hk rank t x xp y yp hxp hyp]
  unfold diffusionBlockDensity diffusionBlockMatrix
  congr 1
  congr 1
  ext i j
  change C t (y i) (xp j) = -(m (y i))⁻¹ * deriv (fun r => p t r (xp j)) (y i)
  rw [(F.reverseAbsorbedProjection_density_hasDerivAt hlu hNull Lb hb R G hc hk ht
    ⟨y i,hy i⟩ ⟨xp j,hxp j⟩).deriv]
  have hm : m (y i) ≠ 0 := (E.regular.speedDensity_pos (c := ((l+u)/2)) one_pos (mem_univ _)).ne'
  field_simp [hm]

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
