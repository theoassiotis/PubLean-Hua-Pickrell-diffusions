module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftBlockRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEqualWeightedIntertwiningSource
public import InterlacingDiffusions.Analysis.C12RowDeterminant

/-! Integrate the actual absorbing-left equal-size block on its speed-weighted
initial fibre. The closed source primitives remove the left exhaustion. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2500000

open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I true wall}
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
  (hEnd : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
    scalarFellerUpperN a b I c k q₀.val = ⊤)

local notation "mhat" => scalarScaleDensity a b c k
local notation "p" => actualLifetimeRegularDensity X R hNull hc hk
local notation "pd" => Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "C₀" => absorbingLeftBlockC Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "F₀" => absorbingLeftBlockCDF (wall := wall) X
local notation "P₀" => (fun (t x z : ℝ) => p t.toNNReal x z)
local notation "D₀" => (fun (t x z : ℝ) => pd t.toNNReal u v x z)

variable {n : ℕ}
local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "rank" => (fun i j : Fin (n+1) => if i.val < j.val then (1 : ℝ) else 0)
local notation "M" => closedProductBlockMatrix rank P₀ F₀ C₀ D₀ mhat

private def equalFibreLeft (wall : ℝ) (x : Fin (n+1) → ℝ) : Fin (n+1) → ℝ :=
  Fin.cons wall (fun i => x i.castSucc)

private theorem ae_equalInitialFibre_eq_closedBox
    (hSide : ∀ z ∈ I, wall < z) (x : Fin (n+1) → ℝ) (m : ℕ)
    (hx : ∀ i, x i ≤ W.cutoff m) :
    equalInitialFibre I x =ᵐ[(volume : Measure (Fin (n+1) → ℝ))]
      Icc (equalFibreLeft wall x) x := by
  have hNullWall : ∀ᵐ y ∂(volume : Measure (Fin (n+1) → ℝ)), y 0 ≠ wall := by
    rw [volume_pi]
    exact Measure.ae_eval_ne (fun _ : Fin (n+1) => (volume : Measure ℝ)) 0 wall
  filter_upwards [hNullWall] with y hw
  apply propext
  constructor
  · intro h
    refine ⟨?_,h.1.1⟩
    intro i
    refine Fin.cases (show wall ≤ y 0 from (hSide _ (h.2 0)).le) (fun j => ?_) i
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
    refine ⟨hInt,fun i => W.inside m ?_⟩
    have hy : wall ≤ y 0 := h.1 0
    have hi : wall < y i :=
      (lt_of_le_of_ne hy hw.symm).trans_le ((monotone_equalInterlaces_Y hInt) (Fin.zero_le i))
    exact ⟨hi,(h.2 i).trans (hx i)⟩

include D hd q₀ huv hEnd in
/-- Exact signed initial-fibre projection of the absorbing-left equal-size
block. The actual A and CDF primitives at the closed left limit are 0 and 1.
No positivity or terminal order is needed for this analytic identity. -/
theorem integral_absorbingLeft_weighted_equalBlockDensity
    {t : ℝ≥0} (ht : 0 < t) (x xp yp : Fin (n+1) → ℝ)
    (hx : ∀ i, x i ∈ I) (hxp : ∀ i, xp i ∈ I) (hyp : ∀ i, yp i ∈ I)
    (hOrder : Monotone x) :
    let q (y : Fin (n+1) → ℝ) := (M (t:ℝ) (Sum.elim x y) (Sum.elim xp yp)).det
    let density (y : Fin (n+1) → ℝ) := (∏ i, mhat (y i)) * q y
    IntegrableOn density (equalInitialFibre I x) volume ∧
      (∫ y in equalInitialFibre I x, density y) =
        (∏ j, mhat (yp j)) * determinantKernel (p t) x xp := by
  classical
  intro q density
  let l := equalFibreLeft wall x
  let vₜ : ι → I := Sum.elim (fun i => ⟨xp i,hxp i⟩) (fun i => ⟨yp i,hyp i⟩)
  have hv (i : ι) : (vₜ i).val = Sum.elim xp yp i := by cases i <;> rfl
  have hSide (z : ℝ) (hz : z ∈ I) : wall < z :=
    W.strict_side_of_mem R.ordConnected D.endpoint_outside hz
  choose m hm using fun i => W.covers (x i) (hx i)
  let k := Finset.univ.sup m
  have hX (i : Fin (n+1)) : x i ≤ W.cutoff k :=
    (show x i < W.cutoff (m i) from hm i).le.trans
      (W.ordered (m i) k (Finset.le_sup (Finset.mem_univ i)))
  have hL (i : Fin (n+1)) : l i ≤ x i := by
    refine Fin.cases (hSide _ (hx 0)).le (fun j => hOrder j.castSucc_lt_succ.le) i
  have hWallL (i : Fin (n+1)) : wall ≤ l i := by
    refine Fin.cases le_rfl (fun j => (hSide _ (hx j.castSucc)).le) i
  have hIntvl (i : Fin (n+1)) : Icc (l i) (x i) ⊆ Icc wall (W.cutoff k) :=
    Icc_subset_Icc (hWallL i) (hX i)
  have hVol : (volume : Measure (Fin (n+1) → ℝ)).restrict (equalInitialFibre I x) =
      Measure.pi (fun i => volume.restrict (Icc (l i) (x i))) := by
    rw [Measure.restrict_congr_set (ae_equalInitialFibre_eq_closedBox (W := W) hSide x k hX),
      ← Set.pi_univ_Icc,volume_pi,Measure.restrict_pi_pi]
  let A := BlockFormula.A (p t) x xp
  let U : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j => F₀ (t:ℝ) (x i) (yp j)
  let w (j : Fin (n+1)) := mhat (yp j)
  let upper : Matrix (Fin (n+1)) ι ℝ := Matrix.fromCols A (fun i j => w j * (U i j-rank i j))
  let f (i : Fin (n+1)) (j : ι) (s : ℝ) := mhat s *
    absorbingLeftBlockRows X Y G R R' D' hNull hc hk L hbd hρ hNoise u v rank vₜ (.inr i) (t:ℝ) s j
  have hTimed : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  obtain ⟨O,_,hO,K,hK,J,_,hSlope,_⟩ := exists_absorbingLeftBlock_joint_row_jets
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd rank k
  have hSpace (i : Fin (n+1)) (j : ι) (s : ℝ) (hs : s ∈ Icc (l i) (x i)) :
      ((J (.inl 0) j).jets vₜ).space (t:ℝ) s 1 = -f i j s := by
    rw [hSlope vₜ 0 i j _ s hTimed (hIntvl i hs),
      hK vₜ (.inr i) j _ s hTimed (hIntvl i hs)]
    simp only [f,neg_mul]
  have hCont (i : Fin (n+1)) (j : ι) : ContinuousOn (f i j) (Icc (l i) (x i)) := by
    let J' := (J (.inl 0) j).jets vₜ
    have hS : ContinuousOn (fun s : ℝ => J'.space (t:ℝ) s) (Icc (l i) (x i)) :=
      J'.continuous_space.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun s hs => ⟨hTimed,hO (hIntvl i hs)⟩)
    have hEval : ContinuousOn (fun s => J'.space (t:ℝ) s 1) (Icc (l i) (x i)) :=
      hS.clm_apply continuous_const.continuousOn
    apply hEval.neg.congr
    intro s hs
    change f i j s = -(((J (.inl 0) j).jets vₜ).space (t:ℝ) s 1)
    rw [hSpace i j s hs,neg_neg]
  have hInt (i : Fin (n+1)) (j : ι) : Integrable (f i j) (volume.restrict (Icc (l i) (x i))) :=
    (hCont i j).integrableOn_Icc
  have hEntry (i : Fin (n+1)) (j : ι) :
      (∫ s in Icc (l i) (x i), f i j s) =
        Sum.elim (fun j => p t (l i) (xp j) - p t (x i) (xp j))
          (fun j => w j * (F₀ (t:ℝ) (l i) (yp j)-F₀ (t:ℝ) (x i) (yp j))) j := by
    let J' := (J (.inl 0) j).jets vₜ
    have hC : ContinuousOn (fun s : ℝ => K vₜ (.inl 0) (t:ℝ) s j) (Icc (l i) (x i)) :=
      J'.continuous_value.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun s hs => ⟨hTimed,hO (hIntvl i hs)⟩)
    have hD (s : ℝ) (hs : s ∈ Ioo (l i) (x i)) :
        HasDerivAt (fun s : ℝ => K vₜ (.inl 0) (t:ℝ) s j) (-f i j s) s := by
      have hs' := Ioo_subset_Icc_self hs
      exact (J'.scalar_hasDerivAt_space ⟨hTimed,hO (hIntvl i hs')⟩).congr_deriv (hSpace i j s hs')
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hL i) hC hD
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (hL i)).mpr (hInt i j).neg)
    rw [intervalIntegral.integral_of_le (hL i),← integral_Icc_eq_integral_Ioc,integral_neg,
      hK vₜ (.inl 0) j _ _ hTimed (hIntvl i ⟨hL i,le_rfl⟩),
      hK vₜ (.inl 0) j _ _ hTimed (hIntvl i ⟨le_rfl,hL i⟩)] at hFTC
    cases j with
    | inl j =>
      change -(∫ s in Icc (l i) (x i), f i (.inl j) s) =
        P₀ (t:ℝ) (x i) (vₜ (.inl j)).val - P₀ (t:ℝ) (l i) (vₜ (.inl j)).val at hFTC
      simp only [hv,Sum.elim_inl,Real.toNNReal_coe] at hFTC
      change _ = p t (l i) (xp j) - p t (x i) (xp j)
      linarith only [hFTC]
    | inr j =>
      change -(∫ s in Icc (l i) (x i), f i (.inr j) s) =
        mhat (vₜ (.inr j)).val * (F₀ (t:ℝ) (x i) (vₜ (.inr j)).val-rank 0 j) -
          mhat (vₜ (.inr j)).val * (F₀ (t:ℝ) (l i) (vₜ (.inr j)).val-rank 0 j) at hFTC
      rw [hv] at hFTC
      change _ = w j * (F₀ (t:ℝ) (l i) (yp j)-F₀ (t:ℝ) (x i) (yp j))
      change -(∫ s in Icc (l i) (x i), f i (.inr j) s) =
        w j * (F₀ (t:ℝ) (x i) (yp j)-rank 0 j) -
          w j * (F₀ (t:ℝ) (l i) (yp j)-rank 0 j) at hFTC
      linarith only [hFTC]
  have hDet (y : Fin (n+1) → ℝ) :
      density y = (Matrix.fromRows upper (Matrix.of (fun i j => f i j (y i)))).det := by
    let w' : ι → ℝ := Sum.elim (fun _ => 1) (fun i => mhat (y i))
    have hScale := Matrix.det_mul_column w' (M (t:ℝ) (Sum.elim x y) (Sum.elim xp yp))
    have hw' : (∏ j, w' j) = ∏ i, mhat (y i) := by simp [w',Fintype.prod_sum_type]
    rw [hw'] at hScale
    change (∏ i, mhat (y i)) * (M (t:ℝ) (Sum.elim x y) (Sum.elim xp yp)).det = _
    rw [← hScale]
    apply congrArg Matrix.det
    ext i j
    cases i <;> cases j <;> simp [w',upper,Matrix.fromRows,Matrix.fromCols,closedProductBlockMatrix,
      A,U,w,BlockFormula.A,absorbingLeftBlockRows,f,hv]
  have hPwall (j : Fin (n+1)) : p t wall (xp j) = 0 := by
    obtain ⟨Pj,hPj,_,_,hPj0⟩ := exists_regularAbsorbingLeft_AEntry_closed_backward_jets
      X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd k
    let z : I := ⟨xp j,hxp j⟩
    have h := hPj z (t:ℝ) hTimed (show wall ∈ Icc (W.lower k) (W.upper k) from
      ⟨le_rfl,(W.wall_gap k).le⟩)
    rw [(hPj0 z _ hTimed).1] at h
    simpa only [actualLifetimeRegularDensityReal,Real.toNNReal_coe] using h.symm
  have hIntegrated :
      Matrix.fromRows upper (Matrix.of (fun i j => ∫ s in Icc (l i) (x i), f i j s)) =
        Matrix.fromBlocks A (fun i j => w j * (U i j-rank i j))
          (equalInitialProjectionC A) (equalInitialProjectionD U w) := by
    ext i j
    cases i with
    | inl i => cases j <;> rfl
    | inr i =>
      change (∫ s in Icc (l i) (x i), f i j s) = _
      rw [hEntry]
      cases j with
      | inl j =>
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [l,equalFibreLeft,A,BlockFormula.A,equalInitialProjectionC,hPwall]
        · rfl
      | inr j =>
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [l,equalFibreLeft,U,equalInitialProjectionD,absorbingLeftBlockCDF]
        · rfl
  have hdEq : density = fun y => (Matrix.fromRows upper (Matrix.of (fun i j => f i j (y i)))).det :=
    funext hDet
  constructor
  · change Integrable density ((volume : Measure (Fin (n+1) → ℝ)).restrict (equalInitialFibre I x))
    rw [hVol,hdEq]
    exact integrable_det_fromRows_pi _ _ _ hInt
  · rw [hVol,hdEq,integral_det_fromRows_pi _ _ _ hInt,hIntegrated]
    exact det_diffusionBlock_equal_initial_rows A U w

include D hd q₀ huv hEnd in
/-- The actual normalized equal-size weighted fibre identity. The two
source speed-weighted normalizers are explicitly integrable and positive. -/
theorem integral_absorbingLeft_normalized_weighted_equalBlockDensity
    {t : ℝ≥0} (ht : 0 < t) (eigenRate : ℝ) (hhat : (Fin (n+1) → ℝ) → ℝ)
    (x xp yp : Fin (n+1) → ℝ)
    (hx : ∀ i, x i ∈ I) (hxp : ∀ i, xp i ∈ I) (hyp : ∀ i, yp i ∈ I)
    (hOrder : Monotone x)
    (hPos : ∀ y ∈ interiorStrictChamber I (n+1), 0 < hhat y)
    (hHx : IntegrableOn (fun y : Fin (n+1) → ℝ => (∏ i, mhat (y i)) * hhat y)
      (equalInitialFibre I x) volume ∧ 0 < equalDiffusionProjectionNormalizer I mhat hhat x)
    (hHxp : IntegrableOn (fun y : Fin (n+1) → ℝ => (∏ i, mhat (y i)) * hhat y)
      (equalInitialFibre I xp) volume ∧ 0 < equalDiffusionProjectionNormalizer I mhat hhat xp) :
    let r := Real.exp (-eigenRate * (t : ℝ))
    let H := equalDiffusionProjectionNormalizer I mhat hhat
    let q (y : Fin (n+1) → ℝ) := (M (t:ℝ) (Sum.elim x y) (Sum.elim xp yp)).det
    let dw (y : Fin (n+1) → ℝ) := (((∏ i, mhat (y i)) * hhat y) / H x) *
      ((r * hhat yp / hhat y) * q y)
    IntegrableOn dw (equalInitialFibre I x) volume ∧
      (∫ y in equalInitialFibre I x, dw y) =
        ((r * H xp / H x) * determinantKernel (p t) x xp) *
          (((∏ j, mhat (yp j)) * hhat yp) / H xp) := by
  intro r H q dw
  obtain ⟨hBase,hIntegral⟩ := integral_absorbingLeft_weighted_equalBlockDensity
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd ht x xp yp hx hxp hyp hOrder
  have hEq : dw =ᵐ[volume.restrict (equalInitialFibre I x)]
      (fun y => (r * hhat yp / H x) * ((∏ i, mhat (y i)) * q y)) := by
    filter_upwards [ae_mem_equalInitialFibre_interiorStrictChamber R.isOpen.measurableSet x]
      with y hy
    dsimp only [dw]
    field_simp [(hPos y hy).ne',show H x ≠ 0 from hHx.2.ne']
  refine ⟨(hBase.const_mul (r * hhat yp / H x)).congr hEq.symm,?_⟩
  rw [integral_congr_ae hEq,integral_const_mul]
  have hI : (∫ y in equalInitialFibre I x, (∏ i, mhat (y i)) * q y) =
      (∏ j, mhat (yp j)) * determinantKernel (p t) x xp := hIntegral
  rw [hI]
  field_simp [show H x ≠ 0 from hHx.2.ne',show H xp ≠ 0 from hHxp.2.ne']

end InterlacingDiffusions.Stochastic.ScalarStartLaw
