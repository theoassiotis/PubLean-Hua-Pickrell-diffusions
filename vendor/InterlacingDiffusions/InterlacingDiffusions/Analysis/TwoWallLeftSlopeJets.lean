module

public import InterlacingDiffusions.Analysis.TwoRegularCDFEvenFamily

/-! Extend a scalar joint jet across a left boundary with a possibly
nonzero slope and a right reflecting boundary. Subtract a quadratic
whose left slope is one and whose right slope is zero, apply the
checked two-wall even continuation, then restore the correction. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Function Filter
open scoped Topology

namespace InterlacingDiffusions.Analysis

/-- The spatial correction changes the left slope by one unit and the
right slope by zero. -/
def leftSlopeProfile (l u x : ℝ) : ℝ :=
  ((u-l)^2-(u-x)^2)/(2*(u-l))

private theorem leftSlopeProfile_hasDerivAt {l u : ℝ} (hlu : l < u) (x : ℝ) :
    HasDerivAt (leftSlopeProfile l u) ((u-x)/(u-l)) x := by
  have h := (((hasDerivAt_id x).const_sub u).pow 2).const_sub ((u-l)^2)
  have h' := h.div_const (2*(u-l))
  change HasDerivAt (leftSlopeProfile l u) _ x at h'
  convert h' using 1
  simp only [Nat.reduceSub,Nat.cast_ofNat,pow_one,mul_neg,mul_one,neg_neg,id_eq]
  field_simp [(sub_pos.mpr hlu).ne']

private theorem leftSlopeProfile_first_hasDerivAt (l u x : ℝ) :
    HasDerivAt (fun z : ℝ => (u-z)/(u-l)) (-1/(u-l)) x :=
  ((hasDerivAt_id x).const_sub u).div_const (u-l)

/-- Open continuation that preserves the original scalar function
through the physical closed interval and the left slope there. -/
def twoWallLeftSlopeContinuation (l u : ℝ) (F : ℝ → ℝ → ℝ) (β : ℝ → ℝ) (t x : ℝ) : ℝ :=
  twoWallNeumannEven l u (fun s z => F s z - β s * leftSlopeProfile l u z) t x +
    β t * leftSlopeProfile l u x

theorem twoWallLeftSlopeContinuation_eq_of_mem {l u : ℝ}
    (F : ℝ → ℝ → ℝ) (β : ℝ → ℝ) {t x : ℝ} (hx : x ∈ Icc l u) :
    twoWallLeftSlopeContinuation l u F β t x = F t x := by
  unfold twoWallLeftSlopeContinuation
  rw [twoWallNeumannEven_eq_of_mem _ hx,sub_add_cancel]

private def slopeCorrectionJointJets {Y : Type*} [TopologicalSpace Y]
    {U : Set (ℝ × ℝ)} (β βt : Y → ℝ → ℝ) (q qx qxx : ℝ → ℝ)
    (hβ : ContinuousOn (fun z : (ℝ × ℝ) × Y => β z.2 z.1.1) (U ×ˢ univ))
    (hβt : ContinuousOn (fun z : (ℝ × ℝ) × Y => βt z.2 z.1.1) (U ×ˢ univ))
    (hq : Continuous q) (hqx : Continuous qx) (hqxx : Continuous qxx)
    (hdt : ∀ y t x, (t,x) ∈ U → HasDerivAt (β y) (βt y t) t)
    (hdx : ∀ x, HasDerivAt q (qx x) x) (hdxx : ∀ x, HasDerivAt qx (qxx x) x) :
    C12JointFamilyOn U (fun y t x => β y t * q x) := by
  let L : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingletonCLE
  let LL : (ℝ →L[ℝ] ℝ) ≃L[ℝ] (ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) := ContinuousLinearMap.toSpanSingletonCLE
  have hVal : ContinuousOn (fun z : (ℝ × ℝ) × Y => β z.2 z.1.1 * q z.1.2) (U ×ˢ univ) :=
    hβ.mul (hq.comp continuous_fst.snd).continuousOn
  have hT : ContinuousOn (fun z : (ℝ × ℝ) × Y => βt z.2 z.1.1 * q z.1.2) (U ×ˢ univ) :=
    hβt.mul (hq.comp continuous_fst.snd).continuousOn
  have hX : ContinuousOn (fun z : (ℝ × ℝ) × Y => L (β z.2 z.1.1 * qx z.1.2)) (U ×ˢ univ) :=
    L.continuous.comp_continuousOn (hβ.mul (hqx.comp continuous_fst.snd).continuousOn)
  have hXX : ContinuousOn (fun z : (ℝ × ℝ) × Y => LL (L (β z.2 z.1.1 * qxx z.1.2))) (U ×ˢ univ) :=
    (LL.continuous.comp L.continuous).comp_continuousOn (hβ.mul (hqxx.comp continuous_fst.snd).continuousOn)
  have slice (y : Y) {E : Type} [TopologicalSpace E] (f : (ℝ × ℝ) × Y → E)
      (hf : ContinuousOn f (U ×ˢ univ)) : ContinuousOn (fun z => f (z,y)) U :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h,mem_univ y⟩)
  refine ⟨fun y => {
    time := fun t x => βt y t * q x
    space := fun t x => L (β y t * qx x)
    hessian := fun t x => LL (L (β y t * qxx x))
    continuous_value := slice y (fun z => β z.2 z.1.1 * q z.1.2) hVal
    continuous_time := slice y (fun z => βt z.2 z.1.1 * q z.1.2) hT
    continuous_space := slice y (fun z => L (β z.2 z.1.1 * qx z.1.2)) hX
    continuous_hessian := slice y (fun z => LL (L (β z.2 z.1.1 * qxx z.1.2))) hXX
    hasDerivAt_time := fun t x ht => (hdt y t x ht).mul_const (q x)
    hasFDerivAt_space := fun t x _ => ((hdx x).const_mul (β y t)).hasFDerivAt
    hasFDerivAt_hessian := fun t x _ =>
      (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
        ((hdxx x).const_mul (β y t))).hasFDerivAt },hVal,hT,hX,hXX⟩

/-- The open continuation of a scalar joint jet with a right Neumann
condition has genuine derivatives on a neighbourhood of both walls.
Here only the actual left slope needs a time derivative. -/
theorem exists_twoWallLeftSlopeContinuation_jointJets
    {Y : Type*} [TopologicalSpace Y] {T : Set ℝ} (hT₀ : IsOpen T) {l u : ℝ} (hlu : l < u)
    (F Ft Fx Fxx : Y → ℝ → ℝ → ℝ) (βt : Y → ℝ → ℝ)
    (hF : ContinuousOn (fun z : (ℝ × ℝ) × Y => F z.2 z.1.1 z.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hFt : ContinuousOn (fun z : (ℝ × ℝ) × Y => Ft z.2 z.1.1 z.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hFx : ContinuousOn (fun z : (ℝ × ℝ) × Y => Fx z.2 z.1.1 z.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hFxx : ContinuousOn (fun z : (ℝ × ℝ) × Y => Fxx z.2 z.1.1 z.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hβt : ContinuousOn (fun z : ℝ × Y => βt z.2 z.1) (T ×ˢ univ))
    (ht : ∀ y t, t ∈ T → ∀ x ∈ Icc l u, HasDerivAt (F y · x) (Ft y t x) t)
    (hx : ∀ y t, t ∈ T → ∀ x ∈ Icc l u, HasDerivWithinAt (F y t) (Fx y t x) (Icc l u) x)
    (hxx : ∀ y t, t ∈ T → ∀ x ∈ Icc l u, HasDerivWithinAt (Fx y t) (Fxx y t x) (Icc l u) x)
    (hSlope : ∀ y t, t ∈ T → HasDerivAt (fun s => Fx y s l) (βt y t) t)
    (hUpper : ∀ y t, t ∈ T → Fx y t u = 0) :
    Nonempty (C12JointFamilyOn (T ×ˢ Ioo (2*l-u) (2*u-l))
      (fun y t x => twoWallLeftSlopeContinuation l u (F y) (fun s => Fx y s l) t x)) := by
  let J := Icc l u
  let U := T ×ˢ Ioo (2*l-u) (2*u-l)
  let Q := (T ×ˢ J) ×ˢ (univ : Set Y)
  let β (y : Y) (t : ℝ) := Fx y t l
  let q := leftSlopeProfile l u
  let qx (x : ℝ) := (u-x)/(u-l)
  let qxx (_ : ℝ) := -1/(u-l)
  let G (y : Y) (t x : ℝ) := F y t x - β y t * q x
  let Gt (y : Y) (t x : ℝ) := Ft y t x - βt y t * q x
  let Gx (y : Y) (t x : ℝ) := Fx y t x - β y t * qx x
  let Gxx (y : Y) (t x : ℝ) := Fxx y t x - β y t * qxx x
  have hdx (x : ℝ) : HasDerivAt q (qx x) x := leftSlopeProfile_hasDerivAt hlu x
  have hdxx (x : ℝ) : HasDerivAt qx (qxx x) x := leftSlopeProfile_first_hasDerivAt l u x
  have hq : Continuous q := continuous_iff_continuousAt.mpr (fun x => (hdx x).continuousAt)
  have hqx : Continuous qx := continuous_iff_continuousAt.mpr (fun x => (hdxx x).continuousAt)
  have hqxx : Continuous qxx := continuous_const
  have hJU : T ×ˢ J ⊆ U := fun _ hz => ⟨hz.1,by constructor <;> linarith [hz.2.1,hz.2.2]⟩
  let e (z : (ℝ × ℝ) × Y) := ((z.1.1,l),z.2)
  have he : Continuous e := (continuous_fst.fst.prodMk continuous_const).prodMk continuous_snd
  have hm : MapsTo e (U ×ˢ univ) Q := fun _ h => ⟨⟨h.1.1,le_rfl,hlu.le⟩,h.2⟩
  have hB : ContinuousOn (fun z : (ℝ × ℝ) × Y => β z.2 z.1.1) (U ×ˢ univ) :=
    hFx.comp he.continuousOn hm
  let e' (z : (ℝ × ℝ) × Y) := (z.1.1,z.2)
  have he' : Continuous e' := continuous_fst.fst.prodMk continuous_snd
  have hm' : MapsTo e' (U ×ˢ univ) (T ×ˢ univ) := fun _ h => ⟨h.1.1,h.2⟩
  have hBT : ContinuousOn (fun z : (ℝ × ℝ) × Y => βt z.2 z.1.1) (U ×ˢ univ) :=
    hβt.comp he'.continuousOn hm'
  have hSub : Q ⊆ U ×ˢ univ := prod_mono hJU Subset.rfl
  have hG : ContinuousOn (fun z : (ℝ × ℝ) × Y => G z.2 z.1.1 z.1.2) Q :=
    hF.sub ((hB.mono hSub).mul (hq.comp continuous_fst.snd).continuousOn)
  have hGT : ContinuousOn (fun z : (ℝ × ℝ) × Y => Gt z.2 z.1.1 z.1.2) Q :=
    hFt.sub ((hBT.mono hSub).mul (hq.comp continuous_fst.snd).continuousOn)
  have hGX : ContinuousOn (fun z : (ℝ × ℝ) × Y => Gx z.2 z.1.1 z.1.2) Q :=
    hFx.sub ((hB.mono hSub).mul (hqx.comp continuous_fst.snd).continuousOn)
  have hGXX : ContinuousOn (fun z : (ℝ × ℝ) × Y => Gxx z.2 z.1.1 z.1.2) Q :=
    hFxx.sub ((hB.mono hSub).mul (hqxx.comp continuous_fst.snd).continuousOn)
  have hDt (y : Y) (t : ℝ) (ht₀ : t ∈ T) (x : ℝ) (hx₀ : x ∈ J) :
      HasDerivAt (G y · x) (Gt y t x) t :=
    (ht y t ht₀ x hx₀).sub ((hSlope y t ht₀).mul_const (q x))
  have hDx (y : Y) (t : ℝ) (ht₀ : t ∈ T) (x : ℝ) (hx₀ : x ∈ J) :
      HasDerivWithinAt (G y t) (Gx y t x) J x :=
    (hx y t ht₀ x hx₀).sub ((hdx x).const_mul (β y t)).hasDerivWithinAt
  have hDxx (y : Y) (t : ℝ) (ht₀ : t ∈ T) (x : ℝ) (hx₀ : x ∈ J) :
      HasDerivWithinAt (Gx y t) (Gxx y t x) J x :=
    (hxx y t ht₀ x hx₀).sub ((hdxx x).const_mul (β y t)).hasDerivWithinAt
  have hL (y : Y) (t : ℝ) (_ : t ∈ T) : Gx y t l = 0 := by
    simp only [Gx,qx,β,div_self (sub_pos.mpr hlu).ne',mul_one,sub_self]
  have hR (y : Y) (t : ℝ) (ht₀ : t ∈ T) : Gx y t u = 0 := by
    simp only [Gx,qx,sub_self,zero_div,mul_zero,hUpper y t ht₀]
  let JG := twoWallNeumannEvenJointFamily hT₀ hlu G Gt Gx Gxx hG hGT hGX hGXX hDt hDx hDxx hL hR
  let JQ := slopeCorrectionJointJets β βt q qx qxx hB hBT hq hqx hqxx
    (fun y t _ htU => hSlope y t htU.1) hdx hdxx
  exact ⟨JG.add JQ⟩

/-- Any genuine extension agreeing on the physical interval recovers
its ordinary time and one-sided spatial jets there. -/
theorem C12JetsOn.scalar_closed_readout_of_eq
    {T O : Set ℝ} {l u : ℝ} (hlu : l < u) (hJO : Icc l u ⊆ O)
    {F E Ft Fx Fxx : ℝ → ℝ → ℝ} (JE : C12JetsOn (T ×ˢ O) E)
    (hEq : ∀ t ∈ T, EqOn (E t) (F t) (Icc l u)) (hT : IsOpen T)
    (ht : ∀ t∈T, ∀ x∈Icc l u, HasDerivAt (F · x) (Ft t x) t)
    (hx : ∀ t∈T, ∀ x∈Icc l u, HasDerivWithinAt (F t) (Fx t x) (Icc l u) x)
    (hxx : ∀ t∈T, ∀ x∈Icc l u, HasDerivWithinAt (Fx t) (Fxx t x) (Icc l u) x)
    {t x : ℝ} (ht₀ : t ∈ T) (hx₀ : x ∈ Icc l u) :
    JE.time t x = Ft t x ∧ JE.space t x 1 = Fx t x ∧ JE.hessian t x 1 1 = Fxx t x := by
  have hm : (t,x) ∈ T ×ˢ O := ⟨ht₀,hJO hx₀⟩
  have hD : HasDerivAt (F · x) (JE.time t x) t := by
    apply (JE.hasDerivAt_time t x hm).congr_of_eventuallyEq
    filter_upwards [hT.mem_nhds ht₀] with s hs
    exact (hEq s hs hx₀).symm
  have hX (x : ℝ) (hx₁ : x ∈ Icc l u) : JE.space t x 1 = Fx t x := by
    have hd₀ : HasDerivWithinAt (E t) (JE.space t x 1) (Icc l u) x :=
      (JE.scalar_hasDerivAt_space (show (t,x) ∈ T ×ˢ O from ⟨ht₀,hJO hx₁⟩)).hasDerivWithinAt
    have hd := hd₀.congr_of_mem (hEq t ht₀).symm hx₁
    have hUK := uniqueDiffOn_Icc hlu x hx₁
    exact (hd.derivWithin hUK).symm.trans ((hx t ht₀ x hx₁).derivWithin hUK)
  have hh := (JE.hasFDerivAt_hessian t x hm).hasDerivAt.clm_apply (hasDerivAt_const x (1 : ℝ))
  have hDX : HasDerivWithinAt (fun z => JE.space t z 1) (JE.hessian t x 1 1) (Icc l u) x := by
    simpa only [map_zero,add_zero] using hh.hasDerivWithinAt (s := Icc l u)
  have hDD := hDX.congr_of_mem (fun z hz => (hX z hz).symm) hx₀
  have hUK := uniqueDiffOn_Icc hlu x hx₀
  exact ⟨hD.unique (ht t ht₀ x hx₀),hX x hx₀,(hDD.derivWithin hUK).symm.trans
    ((hxx t ht₀ x hx₀).derivWithin hUK)⟩

end InterlacingDiffusions.Analysis
