module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularAbsorbingRightBContact
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularAbsorbingRightCClosedJets

/-! Both incident contact cancellations for the actual one-wall scalar
block. The lower C continuation is the normalized derivative of the
actual D row, including its reflecting-wall start. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 500000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily

private theorem hasDerivWithinAt_det_updateRow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (i : ι) (R : ℝ → ι → ℝ) (R' : ι → ℝ) (a : ℝ) (S : Set ℝ)
    (hR : ∀ j, HasDerivWithinAt (fun r => R r j) (R' j) S a) :
    HasDerivWithinAt (fun r => (M.updateRow i (R r)).det) (M.updateRow i R').det S a := by
  let L : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => (M.updateRow i u).det
      map_add' := fun u v => Matrix.det_updateRow_add M i u v
      map_smul' := fun c u => Matrix.det_updateRow_smul M i c u }
  let LC : (ι → ℝ) →L[ℝ] ℝ := ⟨L,L.continuous_of_finiteDimensional⟩
  exact LC.hasFDerivAt.comp_hasDerivWithinAt a (hasDerivWithinAt_pi.mpr hR)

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
  (hN : scalarFellerLowerN a b I c k q₀.val = ⊤)

local notation "mhat" => scalarScaleDensity a b c k

local notation "kd" => 1/(a c*k)
local notation "hkd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "phat" => Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc hkd


include R D G Y R' D' hd hNull hc hk hbd hρ hNoise q₀ u v huv hN in
/-- The scalar contact derivative vanishes for every upper/lower pair,
hence for both incident lower neighbors in Wⁿ⁺¹,ⁿ. Physical wall contacts
use genuine inward derivatives; interior contacts use actual derivatives. -/
theorem regularAbsorbingRight_block_contact_neumann
    (C : I → ℝ → ℝ → ℝ)
    (hC : ∀ z t, 0 < t → EqOn (C z t)
      (fun y => diffusionTerminalC (actualLifetimeRegularDensity X R hNull hc hk t.toNNReal)
        mhat y z.val) I)
    (hCD : ∀ z t, 0 < t → HasDerivAt (fun w => phat t.toNNReal u v wall w / mhat w) (C z t wall) z.val)
    {nx ny : ℕ} (rank : Matrix (Fin nx) (Fin ny) ℝ) (xp : Fin nx → I) (yp : Fin ny → I)
    (x : Fin nx → ℝ) (y : Fin ny → ℝ) (i : Fin nx) (j : Fin ny)
    (hxy : x i = y j) (hy : y j ∈ insert wall I) {t : ℝ≥0} (ht : 0 < t) :
    let K (x : Fin nx → ℝ) : Matrix (Fin nx ⊕ Fin ny) (Fin nx ⊕ Fin ny) ℝ :=
      Matrix.fromBlocks
        (fun i k => actualLifetimeRegularDensity X R hNull hc hk t (x i) (xp k).val)
        (fun i k => mhat (yp k).val * (X.absorbedRealCDF t (x i) (yp k).val-rank i k))
        (fun j k => C (xp k) t (y j))
        (fun j k => phat t u v (y j) (yp k).val)
    HasDerivWithinAt (fun r => (K (Function.update x i r)).det) 0 (Iic wall) (x i) := by
  let P := actualLifetimeRegularDensity X R hNull hc hk t
  let K (x : Fin nx → ℝ) : Matrix (Fin nx ⊕ Fin ny) (Fin nx ⊕ Fin ny) ℝ :=
    Matrix.fromBlocks (fun i k => P (x i) (xp k).val)
      (fun i k => mhat (yp k).val * (X.absorbedRealCDF t (x i) (yp k).val-rank i k))
      (fun j k => C (xp k) t (y j)) (fun j k => phat t u v (y j) (yp k).val)
  have hA (z : I) : HasDerivWithinAt (fun r => P r z.val)
      (-(mhat (y j))*C z t (y j)) (Iic wall) (y j) := by
    by_cases hjI : y j ∈ I
    · have he : -(mhat (y j))*C z t (y j) = deriv (fun r => P r z.val) (y j) := by
        rw [hC z t (NNReal.coe_pos.mpr ht) hjI]
        simp only [Real.toNNReal_coe,diffusionTerminalC,P]
        field_simp [(scalarScaleDensity_pos a b c hk (y j)).ne']
      rw [he]
      exact (actualLifetimeRegularDensity_differentiableAt_start X R hNull hc hk ht hjI z).hasDerivAt.hasDerivWithinAt
    · have hjWall : y j = wall := hy.resolve_right hjI
      rw [hjWall]
      obtain ⟨q,hq,hIn⟩ := regularAbsorbingRight_AEntry_inwardDerivative_eq_C X Y G R R' D D' hd hNull hc hk
        L hbd hρ hNoise q₀ u v huv hN ht z
      have he : q = C z t wall := hq.unique (by simpa only [Real.toNNReal_coe] using hCD z t (NNReal.coe_pos.mpr ht))
      simpa only [he,P] using hIn
  have hB (k : Fin ny) : HasDerivWithinAt
      (fun r => mhat (yp k).val * (X.absorbedRealCDF t r (yp k).val-rank i k))
      (-(mhat (y j))*phat t u v (y j) (yp k).val) (Iic wall) (y j) := by
    by_cases hjI : y j ∈ I
    · have hEndD := regularAbsorbingRight_dual_opposite_nonregular R R' hd hc hk q₀ hN
      have hSym := averagedDensity_speed_symmetry Y G R' D' hNull hc hkd L hbd hρ hNoise q₀ u v huv hEndD
        ht (yp k) ⟨y j,hjI⟩
      have hScale := regularAbsorbingRight_dual_speedDensity_eq_scaleDensity R hd hc hk
      rw [hScale (yp k).property,hScale hjI] at hSym
      have h := ((regularAbsorbingRight_absorbedRealCDF_start_hasDerivAt X Y G R R' D' hd hNull hc hk
        L hbd hρ hNoise q₀ u v huv hN ht ⟨y j,hjI⟩ (yp k)).sub_const (rank i k)).const_mul (mhat (yp k).val)
      apply h.hasDerivWithinAt.congr_deriv
      change mhat (yp k).val * -phat t u v (yp k).val (y j) = -(mhat (y j))*phat t u v (y j) (yp k).val
      nlinarith only [hSym]
    · have hjWall : y j = wall := hy.resolve_right hjI
      rw [hjWall]
      exact regularAbsorbingRight_actualB_inwardDerivative_eq_D X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
        q₀ u v huv hN ht (yp k) 0 (rank i k)
  let M := K x
  let V (r : ℝ) : Fin nx ⊕ Fin ny → ℝ := Sum.elim
    (fun k => P r (xp k).val)
    (fun k => mhat (yp k).val * (X.absorbedRealCDF t r (yp k).val-rank i k))
  have hMat (r : ℝ) : K (Function.update x i r) = M.updateRow (.inl i) (V r) := by
    ext a c
    cases a with
    | inl a =>
      by_cases ha : a = i
      · subst a; cases c <;> simp [M,K,V,Matrix.fromBlocks]
      · cases c <;> simp [M,K,V,Matrix.fromBlocks,ha]
    | inr a => cases c <;> simp [M,K,Matrix.fromBlocks]
  have hRow (k : Fin nx ⊕ Fin ny) : HasDerivWithinAt (fun r => V r k)
      ((-mhat (y j)) • M (.inr j) k) (Iic wall) (x i) := by
    cases k with
    | inl k => simpa [M,K,V,Matrix.fromBlocks,smul_eq_mul,hxy] using hA (xp k)
    | inr k => simpa [M,K,V,Matrix.fromBlocks,smul_eq_mul,hxy] using hB k
  have hDet := hasDerivWithinAt_det_updateRow M (.inl i) V ((-mhat (y j)) • M (.inr j)) (x i) (Iic wall) hRow
  have hZero : (M.updateRow (.inl i) ((-mhat (y j)) • M (.inr j))).det = 0 := by
    rw [Matrix.det_updateRow_smul,Matrix.det_updateRow_eq_zero (by simp)]
    simp
  rw [hZero] at hDet
  exact hDet.congr (fun r _ => congrArg Matrix.det (hMat r)) (congrArg Matrix.det (hMat (x i)))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
