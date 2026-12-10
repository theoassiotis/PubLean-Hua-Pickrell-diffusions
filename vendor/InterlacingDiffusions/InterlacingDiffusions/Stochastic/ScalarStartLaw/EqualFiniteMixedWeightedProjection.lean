module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedBlockRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEqualWeightedIntertwiningSource
public import InterlacingDiffusions.Analysis.C12RowDeterminant
public import Mathlib.Topology.Algebra.Group.Matrix

/-! Signed weighted and normalized fibre projections for the actual finite mixed equal block. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 2200000

open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory Interval
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {A : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P) (hB := hB) (ℱ := ℱ) (hBa := hBa)
    (hind := hind) A)
  {E₁ : ScalarOneWallExhaustion (Ioo l u) false u} {E₂ : ScalarOneWallExhaustion (Ioo l u) true l}
  (X : OneWallLifetimeKernelFamily a b E₁ hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a A.dualDrift E₂ hB ℱ hBa hind)
  (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (Y₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind (A.swap Dₗ Dᵤ hlu))
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (RY : ScalarDiffusionRegularOn a A.dualDrift (Ioo l u))
  (DY : ScalarRegularEndpointLimits a A.dualDrift (Ioo l u) l)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (LY : ℝ≥0) (hbY : LipschitzOnWith LY A.dualDrift (Ioo l u))
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

variable (X₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)

local notation "mid" => (l+u)/2
local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "Pos" => Ioi (0 : ℝ)
local notation "pX" => X.actualFiniteMixedDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "pY" => Y.actualFiniteMixedDensity Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "C" => X.actualFiniteMixedCEntry X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "Q" => finiteMixedBlockCDF X Dᵤ hNull R L hb hρ hNoise
local notation "κ" => X.realTimeKernel hNull R Dᵤ L hb hρ hNoise
local notation "ss" => scalarScaleDensity a b mid 1

variable {n : ℕ}
local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "rank" => (fun i j : Fin (n+1) => if i.val < j.val then (1 : ℝ) else 0)
local notation "M" => finiteMixedBlockMatrix X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ rank
local notation "P₀" => fun (t x z : ℝ) => pX t.toNNReal x z

private def equalFibreLeft (wall : ℝ) (x : Fin (n+1) → ℝ) : Fin (n+1) → ℝ :=
  Fin.cons wall (fun i => x i.castSucc)

private theorem ae_equalInitialFibre_eq_closedBox
    (x : Fin (n+1) → ℝ) (hx : ∀ i, x i ∈ I) :
    equalInitialFibre I x =ᵐ[(volume : Measure (Fin (n+1) → ℝ))]
      Icc (equalFibreLeft l x) x := by
  have hNullWall : ∀ᵐ y ∂(volume : Measure (Fin (n+1) → ℝ)), y 0 ≠ l := by
    rw [volume_pi]
    exact Measure.ae_eval_ne (fun _ : Fin (n+1) => (volume : Measure ℝ)) 0 l
  filter_upwards [hNullWall] with y hw
  apply propext
  constructor
  · intro h
    refine ⟨?_,h.1.1⟩
    intro i
    refine Fin.cases (show l ≤ y 0 from (h.2 0).1.le) (fun j => ?_) i
    exact h.1.2 j.castSucc j.succ rfl
  · intro h
    have hInt : equalInterlaces x y := by
      refine ⟨h.2,?_⟩
      intro i j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · intro hij
        have hi : i = j.castSucc := Fin.ext (by
          simpa only [Fin.val_succ,Fin.val_castSucc,Nat.add_right_cancel_iff] using hij)
        rw [hi]
        exact h.1 j.succ
    refine ⟨hInt,fun i => ?_⟩
    have hy : l ≤ y 0 := h.1 0
    have hi : l < y i :=
      (lt_of_le_of_ne hy hw.symm).trans_le ((monotone_equalInterlaces_Y hInt) (Fin.zero_le i))
    exact ⟨hi,(h.2 i).trans_lt (hx i).2⟩

include F in
/-- Exact signed initial-fibre projection of the finite mixed equal-size
block. The actual A and CDF primitives at the closed absorbing left limit are 0 and 1.
No positivity or terminal order is needed for this analytic identity. -/
theorem integral_finiteMixed_weighted_equalBlockDensity
    {t : ℝ≥0} (ht : 0 < t) (x xp yp : Fin (n+1) → ℝ)
    (hx : ∀ i, x i ∈ I) (hxp : ∀ i, xp i ∈ I) (hyp : ∀ i, yp i ∈ I)
    (hOrder : Monotone x) :
    let q (y : Fin (n+1) → ℝ) := (M (t:ℝ) (Sum.elim x y) (Sum.elim xp yp)).det
    let density (y : Fin (n+1) → ℝ) := (∏ i, ss (y i)) * q y
    IntegrableOn density (equalInitialFibre I x) volume ∧
      (∫ y in equalInitialFibre I x, density y) =
        (∏ j, ss (yp j)) * determinantKernel (pX t) x xp := by
  classical
  intro q density
  let lo := equalFibreLeft l x
  let vₜ : ι → I := Sum.elim (fun i => ⟨xp i,hxp i⟩) (fun i => ⟨yp i,hyp i⟩)
  have hv (i : ι) : (vₜ i).val = Sum.elim xp yp i := by cases i <;> rfl
  have hL (i : Fin (n+1)) : lo i ≤ x i := by
    refine Fin.cases (hx 0).1.le (fun j => hOrder j.castSucc_lt_succ.le) i
  have hWallL (i : Fin (n+1)) : l ≤ lo i := by
    refine Fin.cases le_rfl (fun j => (hx j.castSucc).1.le) i
  have hIntvl (i : Fin (n+1)) : Icc (lo i) (x i) ⊆ Icc l u :=
    Icc_subset_Icc (hWallL i) (hx i).2.le
  have hYIntvl (i : Fin (n+1)) : Icc (lo i) (x i) ⊆ Ico l u := fun s hs =>
    ⟨(hWallL i).trans hs.1,hs.2.trans_lt (hx i).2⟩
  have hVol : (volume : Measure (Fin (n+1) → ℝ)).restrict (equalInitialFibre I x) =
      Measure.pi (fun i => volume.restrict (Icc (lo i) (x i))) := by
    rw [Measure.restrict_congr_set (ae_equalInitialFibre_eq_closedBox x hx),
      ← Set.pi_univ_Icc,volume_pi,Measure.restrict_pi_pi]
  let A := BlockFormula.A (pX t) x xp
  let U : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j => Q (t:ℝ) (x i) (yp j)
  let w (j : Fin (n+1)) := ss (yp j)
  let upper : Matrix (Fin (n+1)) ι ℝ := Matrix.fromCols A (fun i j => w j * (U i j-rank i j))
  let f (i : Fin (n+1)) (j : ι) (s : ℝ) := ss s *
    finiteMixedBlockRows X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ rank vₜ (.inr i) (t:ℝ) s j
  have hTimed : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  obtain ⟨O,_,hO,K,hK,Jets,_,hSlope,_,_⟩ := F.exists_finiteMixedBlock_joint_row_jets
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ rank
  have hSpace (i : Fin (n+1)) (j : ι) (s : ℝ) (hs : s ∈ Icc (lo i) (x i)) :
      ((Jets (.inl 0) j).jets vₜ).space (t:ℝ) s 1 = -f i j s := by
    rw [hSlope vₜ 0 i j _ s hTimed (hYIntvl i hs),
      hK vₜ (.inr i) j _ s hTimed (hYIntvl i hs)]
    simp only [f,neg_mul]
  have hCont (i : Fin (n+1)) (j : ι) : ContinuousOn (f i j) (Icc (lo i) (x i)) := by
    let J' := (Jets (.inl 0) j).jets vₜ
    have hS : ContinuousOn (fun s : ℝ => J'.space (t:ℝ) s) (Icc (lo i) (x i)) :=
      J'.continuous_space.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun s hs => ⟨hTimed,hO (.inl 0) (hIntvl i hs)⟩)
    have hEval : ContinuousOn (fun s => J'.space (t:ℝ) s 1) (Icc (lo i) (x i)) :=
      hS.clm_apply continuous_const.continuousOn
    apply hEval.neg.congr
    intro s hs
    change f i j s = -(((Jets (.inl 0) j).jets vₜ).space (t:ℝ) s 1)
    rw [hSpace i j s hs,neg_neg]
  have hInt (i : Fin (n+1)) (j : ι) : Integrable (f i j) (volume.restrict (Icc (lo i) (x i))) :=
    (hCont i j).integrableOn_Icc
  have hEntry (i : Fin (n+1)) (j : ι) :
      (∫ s in Icc (lo i) (x i), f i j s) =
        Sum.elim (fun j => pX t (lo i) (xp j) - pX t (x i) (xp j))
          (fun j => w j * (Q (t:ℝ) (lo i) (yp j)-Q (t:ℝ) (x i) (yp j))) j := by
    let J' := (Jets (.inl 0) j).jets vₜ
    have hC : ContinuousOn (fun s : ℝ => K vₜ (.inl 0) (t:ℝ) s j) (Icc (lo i) (x i)) :=
      J'.continuous_value.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun s hs => ⟨hTimed,hO (.inl 0) (hIntvl i hs)⟩)
    have hD (s : ℝ) (hs : s ∈ Ioo (lo i) (x i)) :
        HasDerivAt (fun s : ℝ => K vₜ (.inl 0) (t:ℝ) s j) (-f i j s) s := by
      have hs' := Ioo_subset_Icc_self hs
      exact (J'.scalar_hasDerivAt_space ⟨hTimed,hO (.inl 0) (hIntvl i hs')⟩).congr_deriv (hSpace i j s hs')
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hL i) hC hD
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (hL i)).mpr (hInt i j).neg)
    rw [intervalIntegral.integral_of_le (hL i),← integral_Icc_eq_integral_Ioc,integral_neg,
      hK vₜ (.inl 0) j _ _ hTimed (hIntvl i ⟨hL i,le_rfl⟩),
      hK vₜ (.inl 0) j _ _ hTimed (hIntvl i ⟨le_rfl,hL i⟩)] at hFTC
    cases j with
    | inl j =>
      change -(∫ s in Icc (lo i) (x i), f i (.inl j) s) =
        P₀ (t:ℝ) (x i) (vₜ (.inl j)).val - P₀ (t:ℝ) (lo i) (vₜ (.inl j)).val at hFTC
      simp only [hv,Sum.elim_inl,Real.toNNReal_coe] at hFTC
      change _ = pX t (lo i) (xp j) - pX t (x i) (xp j)
      linarith only [hFTC]
    | inr j =>
      change -(∫ s in Icc (lo i) (x i), f i (.inr j) s) =
        ss (vₜ (.inr j)).val * (Q (t:ℝ) (x i) (vₜ (.inr j)).val-rank 0 j) -
          ss (vₜ (.inr j)).val * (Q (t:ℝ) (lo i) (vₜ (.inr j)).val-rank 0 j) at hFTC
      rw [hv] at hFTC
      change _ = w j * (Q (t:ℝ) (lo i) (yp j)-Q (t:ℝ) (x i) (yp j))
      change -(∫ s in Icc (lo i) (x i), f i (.inr j) s) =
        w j * (Q (t:ℝ) (x i) (yp j)-rank 0 j) -
          w j * (Q (t:ℝ) (lo i) (yp j)-rank 0 j) at hFTC
      linarith only [hFTC]
  have hDet (y : Fin (n+1) → ℝ) :
      density y = (Matrix.fromRows upper (Matrix.of (fun i j => f i j (y i)))).det := by
    let w' : ι → ℝ := Sum.elim (fun _ => 1) (fun i => ss (y i))
    have hScale := Matrix.det_mul_column w' (M (t:ℝ) (Sum.elim x y) (Sum.elim xp yp))
    have hw' : (∏ j, w' j) = ∏ i, ss (y i) := by simp [w',Fintype.prod_sum_type]
    rw [hw'] at hScale
    change (∏ i, ss (y i)) * (M (t:ℝ) (Sum.elim x y) (Sum.elim xp yp)).det = _
    rw [← hScale]
    apply congrArg Matrix.det
    ext i j
    cases i <;> cases j <;> simp [w',upper,Matrix.fromRows,Matrix.fromCols,finiteMixedBlockMatrix,closedProductBlockMatrix,
      A,U,w,finiteMixedBlockRows,f,hv] <;> rfl
  have hPwall (j : Fin (n+1)) : pX t l (xp j) = 0 := by
    obtain ⟨v,_,hV,_,hAbs,_⟩ := X.actualFiniteMixedRelativeDensity_exists_neumann
      X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise hTimed (xp j)
    have hz := (hV (show l ∈ J from ⟨le_rfl,hlu.le⟩)).trans hAbs
    change X.actualFiniteMixedRelativeDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
      (t:ℝ).toNNReal l (xp j) = 0 at hz
    rw [Real.toNNReal_coe] at hz
    rw [OneWallLifetimeKernelFamily.actualFiniteMixedDensity,hz,mul_zero]
  have hQwall (j : Fin (n+1)) : Q t l (yp j) = 1 := by
    simp only [finiteMixedBlockCDF,dite_eq_left (hyp j),Real.toNNReal_coe]
    exact X.actualFiniteMixedFullCDF_absorbing rfl hlu hNull R Dᵤ L hb hρ hNoise t ⟨yp j,hyp j⟩
  have hIntegrated :
      Matrix.fromRows upper (Matrix.of (fun i j => ∫ s in Icc (lo i) (x i), f i j s)) =
        Matrix.fromBlocks A (fun i j => w j * (U i j-rank i j))
          (equalInitialProjectionC A) (equalInitialProjectionD U w) := by
    ext i j
    cases i with
    | inl i => cases j <;> rfl
    | inr i =>
      change (∫ s in Icc (lo i) (x i), f i j s) = _
      rw [hEntry]
      cases j with
      | inl j =>
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [lo,equalFibreLeft,A,BlockFormula.A,equalInitialProjectionC,hPwall]
          rfl
        · rfl
      | inr j =>
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [lo,equalFibreLeft,U,equalInitialProjectionD,hQwall]
          rfl
        · rfl
  have hdEq : density = fun y => (Matrix.fromRows upper (Matrix.of (fun i j => f i j (y i)))).det :=
    funext hDet
  constructor
  · change Integrable density ((volume : Measure (Fin (n+1) → ℝ)).restrict (equalInitialFibre I x))
    rw [hVol,hdEq]
    exact integrable_det_fromRows_pi _ _ _ hInt
  · rw [hVol,hdEq,integral_det_fromRows_pi _ _ _ hInt,hIntegrated]
    exact det_diffusionBlock_equal_initial_rows A U w

include F in
/-- The actual normalized equal-size weighted fibre identity. The two
source speed-weighted normalizers are explicitly integrable and positive. -/
theorem integral_finiteMixed_normalized_weighted_equalBlockDensity
    {t : ℝ≥0} (ht : 0 < t) (eigenRate : ℝ) (hhat : (Fin (n+1) → ℝ) → ℝ)
    (x xp yp : Fin (n+1) → ℝ)
    (hx : ∀ i, x i ∈ I) (hxp : ∀ i, xp i ∈ I) (hyp : ∀ i, yp i ∈ I)
    (hOrder : Monotone x)
    (hPos : ∀ y ∈ interiorStrictChamber I (n+1), 0 < hhat y)
    (hHx : IntegrableOn (fun y : Fin (n+1) → ℝ => (∏ i, ss (y i)) * hhat y)
      (equalInitialFibre I x) volume ∧ 0 < equalDiffusionProjectionNormalizer I ss hhat x)
    (hHxp : IntegrableOn (fun y : Fin (n+1) → ℝ => (∏ i, ss (y i)) * hhat y)
      (equalInitialFibre I xp) volume ∧ 0 < equalDiffusionProjectionNormalizer I ss hhat xp) :
    let r := Real.exp (-eigenRate * (t : ℝ))
    let H := equalDiffusionProjectionNormalizer I ss hhat
    let q (y : Fin (n+1) → ℝ) := (M (t:ℝ) (Sum.elim x y) (Sum.elim xp yp)).det
    let dw (y : Fin (n+1) → ℝ) := (((∏ i, ss (y i)) * hhat y) / H x) *
      ((r * hhat yp / hhat y) * q y)
    IntegrableOn dw (equalInitialFibre I x) volume ∧
      (∫ y in equalInitialFibre I x, dw y) =
        ((r * H xp / H x) * determinantKernel (pX t) x xp) *
          (((∏ j, ss (yp j)) * hhat yp) / H xp) := by
  intro r H q dw
  obtain ⟨hBase,hIntegral⟩ := integral_finiteMixed_weighted_equalBlockDensity
    F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ ht x xp yp hx hxp hyp hOrder
  have hEq : dw =ᵐ[volume.restrict (equalInitialFibre I x)]
      (fun y => (r * hhat yp / H x) * ((∏ i, ss (y i)) * q y)) := by
    filter_upwards [ae_mem_equalInitialFibre_interiorStrictChamber R.isOpen.measurableSet x]
      with y hy
    dsimp only [dw]
    field_simp [(hPos y hy).ne',show H x ≠ 0 from hHx.2.ne']
  refine ⟨(hBase.const_mul (r * hhat yp / H x)).congr hEq.symm,?_⟩
  rw [integral_congr_ae hEq,integral_const_mul]
  have hI : (∫ y in equalInitialFibre I x, (∏ i, ss (y i)) * q y) =
      (∏ j, ss (yp j)) * determinantKernel (pX t) x xp := hIntegral
  rw [hI]
  field_simp [show H x ≠ 0 from hHx.2.ne',show H xp ≠ 0 from hHxp.2.ne']

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
