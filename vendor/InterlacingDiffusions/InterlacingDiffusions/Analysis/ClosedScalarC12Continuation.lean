module

public import InterlacingDiffusions.Analysis.TwoRegularCDFEvenFamily
import Mathlib.Tactic

/-! A three-point reflection continuation of actual closed scalar C(1,2)
jets. It uses no time derivative of the boundary spatial jets. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology

namespace InterlacingDiffusions.Analysis

/-- A fixed linear combination of three reflected arguments on the left. -/
def lowerScalarCombination (l a b c : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if l ≤ x then f x else a*f (2*l-x)+b*f (3*l-2*x)+c*f (4*l-3*x)

theorem lowerScalarCombination_eq_of_mem {l a b c x : ℝ} (f : ℝ → ℝ)
    (hx : l ≤ x) : lowerScalarCombination l a b c f x = f x := ite_eq_left hx

/-- Matching the zeroth and first coefficient moments glues genuine
one-sided derivatives at the wall. -/
theorem lowerScalarCombination_hasDerivAt {l u a b c : ℝ} (hlu : l < u)
    (hs : a+b+c=1) (hd : -a-2*b-3*c=1) (f g : ℝ → ℝ)
    (hfg : ∀ x ∈ Icc l u, HasDerivWithinAt f (g x) (Icc l u) x)
    {x : ℝ} (hx : x ∈ Ioo ((4*l-u)/3) u) :
    HasDerivAt (lowerScalarCombination l a b c f)
      (lowerScalarCombination l (-a) (-2*b) (-3*c) g x) x := by
  have hval : ∀ r, a*r+b*r+c*r=r := by intro r; linear_combination r*hs
  have hder : ∀ r, (-a)*r+(-2*b)*r+(-3*c)*r=r := by intro r; linear_combination r*hd
  rcases lt_trichotomy x l with h | he | h
  · have hmem (k : ℝ) (hk : k ∈ Icc 1 3) : l+k*(l-x) ∈ Ioo l u := by
      constructor
      · nlinarith [hk.1]
      · nlinarith [hk.1,hk.2,hx.1]
    have hD (k : ℝ) (hk : k ∈ Icc 1 3) :
        HasDerivAt (fun r => f (l+k*(l-r))) (g (l+k*(l-x)) * (-k)) x := by
      exact ((hfg _ (Ioo_subset_Icc_self (hmem k hk))).hasDerivAt
        (Icc_mem_nhds (hmem k hk).1 (hmem k hk).2)).comp x
        (by simpa only [id_eq,mul_neg,mul_one] using
          (((hasDerivAt_id x).const_sub l).const_mul k).const_add l)
    have h1 := hD 1 (by norm_num)
    have h2 := hD 2 (by norm_num)
    have h3 := hD 3 (by norm_num)
    have hsum := ((h1.const_mul a).add (h2.const_mul b)).add (h3.const_mul c)
    have hE : (fun r => a*f (l+1*(l-r))+b*f (l+2*(l-r))+c*f (l+3*(l-r)))
        =ᶠ[𝓝 x] lowerScalarCombination l a b c f := by
      filter_upwards [Iio_mem_nhds h] with r hr
      simp only [lowerScalarCombination,ite_eq_right (not_le.mpr hr)]
      simp only [show l+1*(l-r)=2*l-r by ring,
        show l+2*(l-r)=3*l-2*r by ring,show l+3*(l-r)=4*l-3*r by ring]
    apply (hsum.congr_of_eventuallyEq hE.symm).congr_deriv
    rw [lowerScalarCombination,ite_eq_right h.not_ge]
    simp only [show l+1*(l-x)=2*l-x by ring,
      show l+2*(l-x)=3*l-2*x by ring,show l+3*(l-x)=4*l-3*x by ring]
    ring
  · subst x
    let L := Icc ((4*l-u)/3) l
    have hl : l ∈ Icc l u := ⟨le_rfl,hlu.le⟩
    have hlL : l ∈ L := ⟨by change (4*l-u)/3 ≤ l; linarith,le_rfl⟩
    have hm (k : ℝ) (hk : k ∈ Icc 1 3) : MapsTo (fun r => l+k*(l-r)) L (Icc l u) := by
      intro r hr
      dsimp [L] at hr
      constructor <;> nlinarith [hk.1,hk.2,hr.1,hr.2]
    have hD (k : ℝ) (hk : k ∈ Icc 1 3) :
        HasDerivWithinAt (fun r => f (l+k*(l-r))) (g l * (-k)) L l := by
      have h := (hfg _ (hm k hk hlL)).comp l
        ((((hasDerivAt_id l).const_sub l).const_mul k).const_add l).hasDerivWithinAt (hm k hk)
      simpa only [sub_self,mul_zero,add_zero,Function.comp_def,id_eq,mul_neg,mul_one] using h
    have hsum := (((hD 1 (by norm_num)).const_mul a).add
      ((hD 2 (by norm_num)).const_mul b)).add ((hD 3 (by norm_num)).const_mul c)
    have hL : HasDerivWithinAt (lowerScalarCombination l a b c f) (g l) L l := by
      have hh : a*(g l * -1)+b*(g l * -2)+c*(g l * -3)=g l := by linear_combination (g l)*hd
      rw [hh] at hsum
      apply hsum.congr_of_mem _ hlL
      intro r hr
      by_cases h : l ≤ r
      · have he : r=l := le_antisymm hr.2 h
        subst r
        simpa only [Pi.add_apply,sub_self,mul_zero,add_zero,lowerScalarCombination,le_refl,ite_eq_left] using (hval (f l)).symm
      · simp only [lowerScalarCombination,ite_eq_right h,Pi.add_apply]
        simp only [show l+1*(l-r)=2*l-r by ring,
        show l+2*(l-r)=3*l-2*r by ring,show l+3*(l-r)=4*l-3*r by ring]
    have hR : HasDerivWithinAt (lowerScalarCombination l a b c f) (g l) (Icc l u) l :=
      (hfg l hl).congr_of_mem (fun r hr => lowerScalarCombination_eq_of_mem f hr.1) hl
    have hN : L ∪ Icc l u ∈ 𝓝 l := by
      apply mem_of_superset (Icc_mem_nhds (show (4*l-u)/3 < l by linarith) hlu)
      intro r hr
      exact (le_or_gt r l).elim (fun h => Or.inl ⟨hr.1,h⟩) (fun h => Or.inr ⟨h.le,hr.2⟩)
    rw [lowerScalarCombination_eq_of_mem g le_rfl]
    exact (hL.union hR).hasDerivAt hN
  · have hm : x ∈ Icc l u := ⟨h.le,hx.2.le⟩
    have he : f =ᶠ[𝓝 x] lowerScalarCombination l a b c f := by
      filter_upwards [Ioi_mem_nhds h] with r hr
      exact (lowerScalarCombination_eq_of_mem f hr.le).symm
    rw [lowerScalarCombination_eq_of_mem g h.le]
    exact ((hfg x hm).hasDerivAt (Icc_mem_nhds h hx.2)).congr_of_eventuallyEq he.symm

/-- Continuity of a reflected combination is exactly the zeroth moment
condition, uniformly in time and all terminal parameters. -/
theorem lowerScalarCombination_joint_continuousOn
    {A : Type*} [TopologicalSpace A] {T : Set ℝ} {l u a b c : ℝ}
    (hs : a+b+c=1) (F : A → ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun q : (ℝ × ℝ) × A => F q.2 q.1.1 q.1.2)
      ((T ×ˢ Icc l u) ×ˢ univ)) :
    ContinuousOn (fun q : (ℝ × ℝ) × A =>
      lowerScalarCombination l a b c (F q.2 q.1.1) q.1.2)
      ((T ×ˢ Ioo ((4*l-u)/3) u) ×ˢ univ) := by
  unfold lowerScalarCombination
  apply ContinuousOn.if
  · intro q hq
    have hf := continuous_fst.snd.frontier_preimage_subset (Ici l) hq.2
    have he : q.1.2=l := by rw [frontier_Ici] at hf; exact hf
    rw [he,show 2*l-l=l by ring,show 3*l-2*l=l by ring,show 4*l-3*l=l by ring]
    linear_combination -(F q.2 q.1.1 l)*hs
  · apply hF.mono
    intro q hq
    have hc : IsClosed {p : (ℝ × ℝ) × A | l ≤ p.1.2} :=
      isClosed_le continuous_const continuous_fst.snd
    have hm : l ≤ q.1.2 := by
      have h := hq.2
      rw [hc.closure_eq] at h
      exact h
    exact ⟨⟨hq.1.1.1,hm,hq.1.1.2.2.le⟩,mem_univ _⟩
  · have hm : closure {p : (ℝ × ℝ) × A | ¬ l ≤ p.1.2} ⊆ {p | p.1.2 ≤ l} :=
      closure_minimal (fun _ h => (lt_of_not_ge h).le)
        (isClosed_le continuous_fst.snd continuous_const)
    have hC (k : ℝ) (hk : k ∈ Icc 1 3) :
        ContinuousOn (fun q : (ℝ × ℝ) × A => F q.2 q.1.1 (l+k*(l-q.1.2)))
          (((T ×ˢ Ioo ((4*l-u)/3) u) ×ˢ univ) ∩
            closure {p : (ℝ × ℝ) × A | ¬ l ≤ p.1.2}) := by
      apply hF.comp
        ((continuous_fst.fst.prodMk
          (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_fst.snd)))).prodMk
            continuous_snd).continuousOn
      intro q hq
      have hle : q.1.2 ≤ l := hm hq.2
      change (q.1.1 ∈ T ∧ l+k*(l-q.1.2) ∈ Icc l u) ∧ q.2 ∈ univ
      exact ⟨⟨hq.1.1.1,by constructor <;> nlinarith [hk.1,hk.2,hq.1.1.2.1]⟩,mem_univ _⟩
    have h1 := hC 1 (by norm_num)
    have h2 := hC 2 (by norm_num)
    have h3 := hC 3 (by norm_num)
    apply (((h1.const_mul a).add (h2.const_mul b)).add (h3.const_mul c)).congr
    intro q _
    change a*F q.2 q.1.1 (2*l-q.1.2)+b*F q.2 q.1.1 (3*l-2*q.1.2)+c*F q.2 q.1.1 (4*l-3*q.1.2) =
      a*F q.2 q.1.1 (l+1*(l-q.1.2))+b*F q.2 q.1.1 (l+2*(l-q.1.2))+c*F q.2 q.1.1 (l+3*(l-q.1.2))
    rw [show l+1*(l-q.1.2)=2*l-q.1.2 by ring,
      show l+2*(l-q.1.2)=3*l-2*q.1.2 by ring,show l+3*(l-q.1.2)=4*l-3*q.1.2 by ring]

/-- C(1,2) continuation through the lower wall, with no boundary condition. -/
def lowerScalarC12Continuation (l : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  lowerScalarCombination l 6 (-8) 3 f

/-- Its actual first spatial derivative. -/
def lowerScalarC12First (l : ℝ) (g : ℝ → ℝ) : ℝ → ℝ :=
  lowerScalarCombination l (-6) 16 (-9) g

/-- Its actual second spatial derivative. -/
def lowerScalarC12Second (l : ℝ) (g : ℝ → ℝ) : ℝ → ℝ :=
  lowerScalarCombination l 6 (-32) 27 g

/-- The continuation equals the physical scalar function on its closed carrier. -/
theorem lowerScalarC12Continuation_eq_of_le {l x : ℝ} (f : ℝ → ℝ) (hx : l ≤ x) :
    lowerScalarC12Continuation l f x = f x := lowerScalarCombination_eq_of_mem f hx

/-- Genuine joint-terminal C(1,2) continuation through an arbitrary lower
wall. All source inputs are actual jets on the physical closed interval. -/
def lowerScalarC12JointFamily
    {A : Type*} [TopologicalSpace A] {T : Set ℝ} {l u : ℝ} (hlu : l < u)
    (F Ft Fx Fxx : A → ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun q : (ℝ × ℝ) × A => F q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hFt : ContinuousOn (fun q : (ℝ × ℝ) × A => Ft q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hFx : ContinuousOn (fun q : (ℝ × ℝ) × A => Fx q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hFxx : ContinuousOn (fun q : (ℝ × ℝ) × A => Fxx q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (ht : ∀ z t, t ∈ T → ∀ x ∈ Icc l u, HasDerivAt (fun s => F z s x) (Ft z t x) t)
    (hx : ∀ z t, t ∈ T → ∀ x ∈ Icc l u, HasDerivWithinAt (F z t) (Fx z t x) (Icc l u) x)
    (hxx : ∀ z t, t ∈ T → ∀ x ∈ Icc l u, HasDerivWithinAt (Fx z t) (Fxx z t x) (Icc l u) x) :
    C12JointFamilyOn (T ×ˢ Ioo ((4*l-u)/3) u)
      (fun z t => lowerScalarC12Continuation l (F z t)) := by
  let L : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingletonCLE
  let LL : (ℝ →L[ℝ] ℝ) ≃L[ℝ] (ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toSpanSingletonCLE
  have hV := lowerScalarCombination_joint_continuousOn (by norm_num : (6:ℝ)+(-8)+3=1) F hF
  have hT := lowerScalarCombination_joint_continuousOn (by norm_num : (6:ℝ)+(-8)+3=1) Ft hFt
  have hX := lowerScalarCombination_joint_continuousOn (by norm_num : (-6:ℝ)+16+(-9)=1) Fx hFx
  have hXX := lowerScalarCombination_joint_continuousOn (by norm_num : (6:ℝ)+(-32)+27=1) Fxx hFxx
  have hs (z : A) (G : A → ℝ → ℝ → ℝ)
      (hG : ContinuousOn (fun q : (ℝ × ℝ) × A => G q.2 q.1.1 q.1.2)
        ((T ×ˢ Ioo ((4*l-u)/3) u) ×ˢ univ)) :
      ContinuousOn (uncurry (G z)) (T ×ˢ Ioo ((4*l-u)/3) u) :=
    hG.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h,mem_univ _⟩)
  let J (z : A) : C12JetsOn (T ×ˢ Ioo ((4*l-u)/3) u)
      (fun t => lowerScalarC12Continuation l (F z t)) := {
    time := fun t => lowerScalarC12Continuation l (Ft z t)
    space := fun t x => L (lowerScalarC12First l (Fx z t) x)
    hessian := fun t x => LL (L (lowerScalarC12Second l (Fxx z t) x))
    continuous_value := hs z (fun z t => lowerScalarC12Continuation l (F z t)) hV
    continuous_time := hs z (fun z t => lowerScalarC12Continuation l (Ft z t)) hT
    continuous_space := L.continuous.comp_continuousOn (hs z (fun z t => lowerScalarC12First l (Fx z t)) hX)
    continuous_hessian := LL.continuous.comp_continuousOn
      (L.continuous.comp_continuousOn (hs z (fun z t => lowerScalarC12Second l (Fxx z t)) hXX))
    hasDerivAt_time := by
      intro t x hm
      by_cases he : l ≤ x
      · simpa only [lowerScalarC12Continuation,lowerScalarCombination,ite_eq_left he] using
          ht z t hm.1 x ⟨he,hm.2.2.le⟩
      · have hle := le_of_not_ge he
        have h1 : 2*l-x ∈ Icc l u := ⟨by linarith,by linarith [hm.2.1]⟩
        have h2 : 3*l-2*x ∈ Icc l u := ⟨by linarith,by linarith [hm.2.1]⟩
        have h3 : 4*l-3*x ∈ Icc l u := ⟨by linarith,by linarith [hm.2.1]⟩
        convert (((ht z t hm.1 _ h1).const_mul 6).add
            ((ht z t hm.1 _ h2).const_mul (-8))).add ((ht z t hm.1 _ h3).const_mul 3) using 1 <;>
          simp only [lowerScalarC12Continuation,lowerScalarCombination,ite_eq_right he]
        funext s
        rfl
    hasFDerivAt_space := by
      intro t x hm
      have hd := lowerScalarCombination_hasDerivAt hlu (by norm_num : (6:ℝ)+(-8)+3=1)
        (by norm_num : -(6:ℝ)-2*(-8)-3*3=1) (F z t) (Fx z t) (hx z t hm.1) hm.2
      have hd' : HasDerivAt (lowerScalarC12Continuation l (F z t))
          (lowerScalarC12First l (Fx z t) x) x := by
        simpa only [lowerScalarC12Continuation,lowerScalarC12First,neg_mul,
          neg_neg,show (-2:ℝ)*(-8)=16 by norm_num,show (-3:ℝ)*3=(-9) by norm_num] using hd
      exact hd'.hasFDerivAt
    hasFDerivAt_hessian := by
      intro t x hm
      have hd := lowerScalarCombination_hasDerivAt hlu (by norm_num : (-6:ℝ)+16+(-9)=1)
        (by norm_num : -(-6:ℝ)-2*16-3*(-9)=1) (Fx z t) (Fxx z t) (hxx z t hm.1) hm.2
      have hd' : HasDerivAt (lowerScalarC12First l (Fx z t))
          (lowerScalarC12Second l (Fxx z t) x) x := by
        norm_num only [lowerScalarC12First,lowerScalarC12Second,neg_neg] at hd ⊢
        exact hd
      exact ((L.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt x hd').hasFDerivAt }
  exact ⟨J,hV,hT,L.continuous.comp_continuousOn hX,
    LL.continuous.comp_continuousOn (L.continuous.comp_continuousOn hXX)⟩

/-- Mirror the same finite reflection combination through the upper wall. -/
def upperScalarC12Continuation (u : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  lowerScalarC12Continuation (-u) (fun r => f (-r)) (-x)

theorem upperScalarC12Continuation_eq_of_le {u x : ℝ} (f : ℝ → ℝ) (hx : x ≤ u) :
    upperScalarC12Continuation u f x = f x := by
  unfold upperScalarC12Continuation
  rw [lowerScalarC12Continuation_eq_of_le _ (neg_le_neg hx),neg_neg]

/-- Upper-wall continuation with actual jointly continuous closed jets. -/
def upperScalarC12JointFamily
    {A : Type*} [TopologicalSpace A] {T : Set ℝ} {l u : ℝ} (hlu : l < u)
    (F Ft Fx Fxx : A → ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun q : (ℝ × ℝ) × A => F q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hFt : ContinuousOn (fun q : (ℝ × ℝ) × A => Ft q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hFx : ContinuousOn (fun q : (ℝ × ℝ) × A => Fx q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hFxx : ContinuousOn (fun q : (ℝ × ℝ) × A => Fxx q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (ht : ∀ z t, t ∈ T → ∀ x ∈ Icc l u, HasDerivAt (fun s => F z s x) (Ft z t x) t)
    (hx : ∀ z t, t ∈ T → ∀ x ∈ Icc l u, HasDerivWithinAt (F z t) (Fx z t x) (Icc l u) x)
    (hxx : ∀ z t, t ∈ T → ∀ x ∈ Icc l u, HasDerivWithinAt (Fx z t) (Fxx z t x) (Icc l u) x) :
    C12JointFamilyOn (T ×ˢ Ioo l ((4*u-l)/3))
      (fun z t => upperScalarC12Continuation u (F z t)) := by
  let Fe (z : A) (t x : ℝ) := F z t (-x)
  let Fte (z : A) (t x : ℝ) := Ft z t (-x)
  let Fxe (z : A) (t x : ℝ) := -(Fx z t (-x))
  let Fxxe (z : A) (t x : ℝ) := Fxx z t (-x)
  let reflect (q : (ℝ × ℝ) × A) : (ℝ × ℝ) × A := ((q.1.1,-q.1.2),q.2)
  have hr : Continuous reflect := (continuous_fst.fst.prodMk continuous_fst.snd.neg).prodMk continuous_snd
  have hm : MapsTo (fun x : ℝ => -x) (Icc (-u) (-l)) (Icc l u) :=
    fun _ hx => ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hMap : MapsTo reflect ((T ×ˢ Icc (-u) (-l)) ×ˢ (univ : Set A)) ((T ×ˢ Icc l u) ×ˢ univ) :=
    fun _ h => ⟨⟨h.1.1,hm h.1.2⟩,mem_univ _⟩
  have hD (z : A) (t : ℝ) (htT : t ∈ T) (x : ℝ) (hxI : x ∈ Icc (-u) (-l)) :
      HasDerivWithinAt (Fe z t) (Fxe z t x) (Icc (-u) (-l)) x := by
    have h := (hx z t htT _ (hm hxI)).comp x (hasDerivWithinAt_id x _).neg hm
    simpa only [Fe,Fxe,Function.comp_def,id_eq,mul_neg,mul_one] using h
  have hDD (z : A) (t : ℝ) (htT : t ∈ T) (x : ℝ) (hxI : x ∈ Icc (-u) (-l)) :
      HasDerivWithinAt (Fxe z t) (Fxxe z t x) (Icc (-u) (-l)) x := by
    have he : HasDerivWithinAt (fun r => Fx z t (-r)) (-(Fxxe z t x)) (Icc (-u) (-l)) x := by
      have h := (hxx z t htT _ (hm hxI)).comp x (hasDerivWithinAt_id x _).neg hm
      simpa only [Fxxe,Function.comp_def,id_eq,mul_neg,mul_one] using h
    simpa only [Fxe,zero_sub,neg_neg] using he.const_sub 0
  let J := lowerScalarC12JointFamily (neg_lt_neg hlu) Fe Fte Fxe Fxxe
    (hF.comp hr.continuousOn hMap) (hFt.comp hr.continuousOn hMap)
    (hFx.comp hr.continuousOn hMap).neg (hFxx.comp hr.continuousOn hMap)
    (fun z t htT x hxI => ht z t htT _ (hm hxI)) hD hDD
  let N : ℝ →L[ℝ] ℝ := -(ContinuousLinearMap.id ℝ ℝ)
  apply (J.comp_space_linear N).mono
  intro q hq
  change q.1 ∈ T ∧ (4*(-u)-(-l))/3 < -q.2 ∧ -q.2 < -l
  exact ⟨hq.1,by linarith [hq.2.2],by linarith [hq.2.1]⟩

/-- A single continuation through both walls. -/
def twoWallScalarC12Continuation (l u : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ u then lowerScalarC12Continuation l f x else upperScalarC12Continuation u f x

theorem twoWallScalarC12Continuation_eq_of_mem {l u x : ℝ} (f : ℝ → ℝ) (hx : x ∈ Icc l u) :
    twoWallScalarC12Continuation l u f x = f x := by
  rw [twoWallScalarC12Continuation,ite_eq_left hx.2,lowerScalarC12Continuation_eq_of_le _ hx.1]

/-- Arbitrary closed scalar C(1,2) jets admit a genuine joint continuation
on an open neighbourhood of the entire physical closed interval. -/
def twoWallScalarC12JointFamily
    {A : Type*} [TopologicalSpace A] {T : Set ℝ} (hT : IsOpen T) {l u : ℝ} (hlu : l < u)
    (F Ft Fx Fxx : A → ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun q : (ℝ × ℝ) × A => F q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hFt : ContinuousOn (fun q : (ℝ × ℝ) × A => Ft q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hFx : ContinuousOn (fun q : (ℝ × ℝ) × A => Fx q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (hFxx : ContinuousOn (fun q : (ℝ × ℝ) × A => Fxx q.2 q.1.1 q.1.2) ((T ×ˢ Icc l u) ×ˢ univ))
    (ht : ∀ z t, t ∈ T → ∀ x ∈ Icc l u, HasDerivAt (fun s => F z s x) (Ft z t x) t)
    (hx : ∀ z t, t ∈ T → ∀ x ∈ Icc l u, HasDerivWithinAt (F z t) (Fx z t x) (Icc l u) x)
    (hxx : ∀ z t, t ∈ T → ∀ x ∈ Icc l u, HasDerivWithinAt (Fx z t) (Fxx z t x) (Icc l u) x) :
    C12JointFamilyOn (T ×ˢ Ioo ((4*l-u)/3) ((4*u-l)/3))
      (fun z t => twoWallScalarC12Continuation l u (F z t)) := by
  let JL := lowerScalarC12JointFamily hlu F Ft Fx Fxx hF hFt hFx hFxx ht hx hxx
  let JU := upperScalarC12JointFamily hlu F Ft Fx Fxx hF hFt hFx hFxx ht hx hxx
  have hL : IsOpen (T ×ˢ Ioo ((4*l-u)/3) u) := hT.prod isOpen_Ioo
  have hU : IsOpen (T ×ˢ Ioo l ((4*u-l)/3)) := hT.prod isOpen_Ioo
  have hLocL (z : A) : EqOn (uncurry (fun t => lowerScalarC12Continuation l (F z t)))
      (uncurry (fun t => twoWallScalarC12Continuation l u (F z t))) (T ×ˢ Ioo ((4*l-u)/3) u) := by
    intro p hp
    exact (ite_eq_left hp.2.2.le).symm
  have hLocU (z : A) : EqOn (uncurry (fun t => upperScalarC12Continuation u (F z t)))
      (uncurry (fun t => twoWallScalarC12Continuation l u (F z t))) (T ×ˢ Ioo l ((4*u-l)/3)) := by
    rintro ⟨t,x⟩ hp
    change upperScalarC12Continuation u (F z t) x = twoWallScalarC12Continuation l u (F z t) x
    rcases le_or_gt x u with hx' | hx'
    · rw [upperScalarC12Continuation_eq_of_le _ hx',
        twoWallScalarC12Continuation_eq_of_mem _ ⟨hp.2.1.le,hx'⟩]
    · exact (ite_eq_right hx'.not_ge).symm
  refine ((JL.congr hL hLocL).union (JU.congr hU hLocU) hL hU).mono ?_
  intro p hp
  rcases lt_or_ge p.2 u with h | h
  · exact Or.inl ⟨hp.1,hp.2.1,h⟩
  · exact Or.inr ⟨hp.1,hlu.trans_le h,hp.2.2⟩

/-- Read out all genuine derivatives of any continuation agreeing with
the physical function on the closed interval. This includes wall values. -/
theorem closedScalarC12Jet_readout_of_mem {T : Set ℝ} {l u : ℝ} (hlu : l < u)
    {V : Set ℝ} (hV : Icc l u ⊆ V) {F G Ft Fx Fxx : ℝ → ℝ → ℝ}
    (J : C12JetsOn (T ×ˢ V) G)
    (heq : ∀ t, EqOn (G t) (F t) (Icc l u))
    (ht : ∀ t∈T, ∀ x∈Icc l u, HasDerivAt (fun s => F s x) (Ft t x) t)
    (hx : ∀ t∈T, ∀ x∈Icc l u, HasDerivWithinAt (F t) (Fx t x) (Icc l u) x)
    (hxx : ∀ t∈T, ∀ x∈Icc l u, HasDerivWithinAt (Fx t) (Fxx t x) (Icc l u) x)
    {t x : ℝ} (htT : t ∈ T) (hxJ : x ∈ Icc l u) :
    J.time t x = Ft t x ∧ J.space t x 1 = Fx t x ∧ J.hessian t x 1 1 = Fxx t x := by
  have hm : (t,x) ∈ T ×ˢ V := ⟨htT,hV hxJ⟩
  have hTime : HasDerivAt (fun s => F s x) (J.time t x) t := by
    apply (J.hasDerivAt_time t x hm).congr_of_eventuallyEq
    exact Eventually.of_forall fun s => (heq s hxJ).symm
  have hSpace {y : ℝ} (hy : y ∈ Icc l u) : J.space t y 1 = Fx t y := by
    have hd : HasDerivWithinAt (G t) (J.space t y 1) (Icc l u) y :=
      (J.scalar_hasDerivAt_space ⟨htT,hV hy⟩).hasDerivWithinAt
    have hd' : HasDerivWithinAt (F t) (J.space t y 1) (Icc l u) y :=
      hd.congr_of_mem (fun r hr => (heq t hr).symm) hy
    have hUnique := uniqueDiffOn_Icc hlu y hy
    exact (hd'.derivWithin hUnique).symm.trans ((hx t htT y hy).derivWithin hUnique)
  have hHess := (J.hasFDerivAt_hessian t x hm).hasDerivAt.clm_apply
    (hasDerivAt_const x (1 : ℝ))
  have hd : HasDerivAt (fun r => J.space t r 1) (J.hessian t x 1 1) x := by
    simpa only [map_zero,add_zero] using hHess
  have hd' : HasDerivWithinAt (Fx t) (J.hessian t x 1 1) (Icc l u) x :=
    hd.hasDerivWithinAt.congr (fun _ hy => (hSpace hy).symm) (hSpace hxJ).symm
  have hUnique := uniqueDiffOn_Icc hlu x hxJ
  exact ⟨hTime.unique (ht t htT x hxJ),hSpace hxJ,
    (hd'.derivWithin hUnique).symm.trans ((hxx t htT x hxJ).derivWithin hUnique)⟩

/-- All physical time, first and second jets of the two-wall continuation
are exactly the supplied one-sided closed jets. -/
theorem twoWallScalarC12Jet_readout_of_mem {T : Set ℝ} {l u : ℝ} (hlu : l < u)
    {F Ft Fx Fxx : ℝ → ℝ → ℝ}
    (J : C12JetsOn (T ×ˢ Ioo ((4*l-u)/3) ((4*u-l)/3))
      (fun t => twoWallScalarC12Continuation l u (F t)))
    (ht : ∀ t∈T, ∀ x∈Icc l u, HasDerivAt (fun s => F s x) (Ft t x) t)
    (hx : ∀ t∈T, ∀ x∈Icc l u, HasDerivWithinAt (F t) (Fx t x) (Icc l u) x)
    (hxx : ∀ t∈T, ∀ x∈Icc l u, HasDerivWithinAt (Fx t) (Fxx t x) (Icc l u) x)
    {t x : ℝ} (htT : t ∈ T) (hxJ : x ∈ Icc l u) :
    J.time t x = Ft t x ∧ J.space t x 1 = Fx t x ∧ J.hessian t x 1 1 = Fxx t x :=
  closedScalarC12Jet_readout_of_mem hlu (V := Ioo ((4*l-u)/3) ((4*u-l)/3))
    (fun (y : ℝ) (hy : y ∈ Icc l u) => ⟨by linarith [hy.1,hy.2],by linarith [hy.1,hy.2]⟩) J
    (fun _ _ hy => twoWallScalarC12Continuation_eq_of_mem _ hy) ht hx hxx htT hxJ

/-- A closed backward equation transfers to the genuine continuation jets
on the physical carrier, including both endpoints. -/
theorem twoWallScalarC12Jet_backward_of_mem {T : Set ℝ} {l u : ℝ} (hlu : l < u)
    {F Ft Fx Fxx : ℝ → ℝ → ℝ} {a b : ℝ → ℝ}
    (J : C12JetsOn (T ×ˢ Ioo ((4*l-u)/3) ((4*u-l)/3))
      (fun t => twoWallScalarC12Continuation l u (F t)))
    (ht : ∀ t∈T, ∀ x∈Icc l u, HasDerivAt (fun s => F s x) (Ft t x) t)
    (hx : ∀ t∈T, ∀ x∈Icc l u, HasDerivWithinAt (F t) (Fx t x) (Icc l u) x)
    (hxx : ∀ t∈T, ∀ x∈Icc l u, HasDerivWithinAt (Fx t) (Fxx t x) (Icc l u) x)
    (hPDE : ∀ t∈T, ∀ x∈Icc l u, Ft t x = a x*Fxx t x+b x*Fx t x)
    {t x : ℝ} (htT : t ∈ T) (hxJ : x ∈ Icc l u) :
    J.time t x = a x*J.hessian t x 1 1+b x*J.space t x 1 := by
  obtain ⟨ht',hx',hxx'⟩ := twoWallScalarC12Jet_readout_of_mem hlu J ht hx hxx htT hxJ
  rw [ht',hx',hxx']
  exact hPDE t htT x hxJ

end InterlacingDiffusions.Analysis
