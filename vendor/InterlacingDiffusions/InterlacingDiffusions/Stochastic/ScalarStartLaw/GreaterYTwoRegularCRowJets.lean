module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularCDRows
public import InterlacingDiffusions.Analysis.LocalJointIntegralC12
public import InterlacingDiffusions.Stochastic.C12RegularBlockRowFamily

/-! Actual C¹,² jets for the reversed absorbing primal C row. A positive
earlier semigroup split transports its genuine terminal derivative by
the actual reflected density. Compact integration supplies the jets and
both physical Neumann cancellations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology InnerProductSpace BoundedContinuousFunction
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))

local notation "mid" => ((l+u)/2)
local notation "ν" => scalarSpeedMeasure a b (Ioo l u) mid 1
local notation "m" => scalarSpeedDensity a b mid 1
local notation "d" => F.reflectedRelativeDensity hlu hNull Lb hb R
local notation "dt" => F.reflectedRelativeDensityTime hlu hNull Lb hb R
local notation "U" => (fun (y : ℝ) (t x : ℝ) => d t.toNNReal x y)
local notation "C" => F.reverseAbsorbedCEntry hlu hNull Lb hb R
local notation "K" => F.ambientReflectedTimeKernel hlu hNull Lb hb
local notation "Ut" => (fun (y : ℝ) (t x : ℝ) => dt t x y)
local notation "A" => Ioi (0 : ℝ)
local notation "J" => Icc l u
local notation "O" => Ioo (2*l-u) (2*u-l)
local notation "Dom" => A ×ˢ O

/-- The compact reflected law integrates continuous terminal tests
against the actual relative density and the original speed measure. -/
theorem reflectedTimeLaw_integral_eq_speedIntegral {s : ℝ≥0} (hs : 0 < s)
    (x : ℝ) (g : J → ℝ) (hg : Continuous g) :
    (∫ w : J, g w ∂F.reflectedTimeLaw hlu s (projIcc l u hlu.le x)) =
      ∫ w : J, d s x w.val * g w ∂((ν).comap Subtype.val) := by
  let g₀ (w : ℝ) := g (projIcc l u hlu.le w)
  have hg₀ : Continuous g₀ := hg.comp continuous_projIcc
  have hgEq (w : J) : g₀ w.val = g w := by
    dsimp only [g₀]
    rw [projIcc_of_mem hlu.le w.property]
  have hSupport : ∀ᵐ w ∂ν, w ∈ J :=
    (ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero (c := mid) (k := 1) R)).mono
      (fun _ hw => Ioo_subset_Icc_self hw)
  have hRestr : (ν).restrict J = ν := Measure.restrict_eq_self_of_ae_mem hSupport
  have hdc : Continuous (fun w => d s x w) :=
    (F.reflectedRelativeDensity_continuous_start hlu hNull Lb hb R hs x).congr
      (fun w => F.reflectedRelativeDensity_symm hlu hNull Lb hb R s w x)
  calc
    (∫ w : J, g w ∂F.reflectedTimeLaw hlu s (projIcc l u hlu.le x)) =
        ∫ w, g₀ w ∂K s x := by
      change _ = ∫ w, g₀ w ∂(F.reflectedTimeLaw hlu s (projIcc l u hlu.le x)).map Subtype.val
      rw [integral_map_of_stronglyMeasurable measurable_subtype_coe hg₀.stronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun w => (hgEq w).symm)
    _ = ∫ w, d s x w * g₀ w ∂ν := by
      rw [F.ambientReflectedTimeKernel_eq_reflectedRelativeDensity hlu hNull Lb hb R hs x,
        integral_withDensity_eq_integral_toReal_smul hdc.measurable.ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (F.reflectedRelativeDensity_nonneg hlu hNull Lb hb R hs x _),smul_eq_mul]
    _ = ∫ w in J, d s x w * g₀ w ∂ν := by rw [hRestr]
    _ = ∫ w : J, d s x w.val * g w ∂((ν).comap Subtype.val) := by
      rw [← integral_subtype_comap measurableSet_Icc (fun w => d s x w * g₀ w)]
      exact integral_congr_ae (ae_of_all _ fun w => by
        change d s x w.val * g₀ w.val = d s x w.val * g w
        rw [hgEq w])

/-- The genuine reversed C entry is transported by the actual reflected
relative density. Both physical starting walls are allowed. -/
theorem reverseAbsorbedCEntry_eq_speedIntegral {r s : ℝ≥0} (hr : 0 < r) (hs : 0 < s)
    (x : ℝ) (z : Ioo l u) :
    C (s+r) x z.val = ∫ w : J, d s x w.val * C r w.val z.val ∂((ν).comap Subtype.val) := by
  rw [F.reverseAbsorbedCEntry_semigroup hlu hNull Lb hb R hr hs x z]
  apply F.reflectedTimeLaw_integral_eq_speedIntegral hlu hNull Lb hb R hs x
  have he : Continuous (fun w : J => ((r : ℝ),w.val,z.val)) :=
    continuous_const.prodMk (continuous_subtype_val.prodMk continuous_const)
  exact continuousOn_univ.mp ((F.reverseAbsorbedCEntry_continuousOn hlu hNull Lb hb R).comp
    (f := fun w : J => ((r : ℝ),w.val,z.val)) he.continuousOn
    (fun w _ => ⟨NNReal.coe_pos.mpr hr,w.property,z.property⟩))


/-- On every time chart after a positive earlier split, the actual C
entry has genuine joint backward jets through both reflecting walls. -/
theorem exists_reverseAbsorbedC_even_jointC12_local {r : ℝ≥0} (hr : 0 < r) :
    ∃ Q : C12JointFamilyOn (Ioi (r : ℝ) ×ˢ O)
        (fun z : Ioo l u => twoWallNeumannEven l u (fun t x => C t x z.val)),
      (∀ z t, (r : ℝ) < t → (Q.jets z).space t l 1 = 0 ∧ (Q.jets z).space t u 1 = 0) ∧
      ∀ z t, (r : ℝ) < t → ∀ x ∈ J,
        (Q.jets z).time t x =
          a x * (Q.jets z).hessian t x 1 1 + b x * (Q.jets z).space t x 1 := by
  let _ : IsFiniteMeasure ν := twoRegular_speed_measure_isFinite hlu E
  let _ : IsFiniteMeasure ((ν).comap (Subtype.val : J → ℝ)) :=
    isFiniteMeasure_compactSubtype ν isCompact_Icc
  let μ : Measure J := (ν).comap Subtype.val
  let Dr := Ioi (r : ℝ) ×ˢ O
  have hDr : IsOpen Dr := isOpen_Ioi.prod isOpen_Ioo
  obtain ⟨KD,hDWall,hDBack⟩ := F.exists_reflectedRelativeDensity_even_jointC12 hlu hNull Lb hb R
  let Ktime := (KD.timeAffine 1 (-(r : ℝ))).mono (show Dr ⊆
      (fun p : ℝ × ℝ => (1*p.1+ -(r : ℝ),p.2)) ⁻¹' Dom from
    fun p hp => ⟨by change 0 < 1*p.1+ -(r : ℝ); have hh : (r : ℝ) < p.1 := hp.1; linarith, hp.2⟩)
  let Kbase := Ktime.comp_terminal (fun zw : Ioo l u × J => zw.2.val)
    (continuous_subtype_val.comp continuous_snd)
  let W (zw : Ioo l u × J) := C r zw.2.val zw.1.val
  have hW : Continuous W := by
    let e (zw : Ioo l u × J) : ℝ × ℝ × ℝ := (r,zw.2.val,zw.1.val)
    have he : Continuous e := continuous_const.prodMk
      ((continuous_subtype_val.comp continuous_snd).prodMk (continuous_subtype_val.comp continuous_fst))
    exact continuousOn_univ.mp ((F.reverseAbsorbedCEntry_continuousOn hlu hNull Lb hb R).comp
      (f := e) he.continuousOn (fun zw _ => ⟨NNReal.coe_pos.mpr hr,zw.2.property,zw.1.property⟩))
  let L := Kbase.scalarAffine_terminal W hW 0
  let Q₀ := L.compactTerminalIntegral μ hDr
  have hVal (z : Ioo l u) : EqOn (uncurry (fun t x => ∫ w : J,
      W (z,w) * (twoWallNeumannEven l u (U w.val) (1*t+ -(r : ℝ)) x - 0) ∂μ))
      (uncurry (twoWallNeumannEven l u (fun t x => C t x z.val))) Dr := by
    intro q hq
    let s := (q.1-(r : ℝ)).toNNReal
    have hs : 0 < s := Real.toNNReal_pos.mpr (sub_pos.mpr hq.1)
    have hqpos : 0 < q.1 := (NNReal.coe_pos.mpr hr).trans hq.1
    have htime : s+r = q.1.toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_add,Real.coe_toNNReal _ (sub_pos.mpr hq.1).le,
        Real.coe_toNNReal _ hqpos.le]
      ring
    have hPoint (x : ℝ) : (∫ w : J, W (z,w) * d s x w.val ∂μ) = C q.1 x z.val := by
      have hh := F.reverseAbsorbedCEntry_eq_speedIntegral hlu hNull Lb hb R hr hs x z
      change C ((s+r : ℝ≥0) : ℝ) x z.val = _ at hh
      rw [htime,Real.coe_toNNReal _ hqpos.le] at hh
      exact (integral_congr_ae (ae_of_all _ fun w => mul_comm _ _)).trans hh.symm
    change (∫ w : J, W (z,w) * (twoWallNeumannEven l u (U w.val)
      (1*q.1+ -(r : ℝ)) q.2 - 0) ∂μ) = _
    change (∫ w : J, W (z,w) * (twoWallNeumannEven l u (U w.val)
      (1*q.1+ -(r : ℝ)) q.2 - 0) ∂μ) =
      twoWallNeumannEven l u (fun t x => C t x z.val) q.1 q.2
    by_cases hx : q.2 ≤ u
    · simpa only [twoWallNeumannEven,ite_eq_left hx,lowerNeumannEven,one_mul,
        sub_zero,s,← sub_eq_add_neg] using hPoint (lowerNeumannArgument l q.2)
    · simpa only [twoWallNeumannEven,ite_eq_right hx,one_mul,sub_zero,
        s,← sub_eq_add_neg] using hPoint (2*u-q.2)
  let Q := Q₀.congr hDr hVal
  have hNeumann (z : Ioo l u) (t : ℝ) (ht : (r : ℝ) < t) (wall : ℝ)
      (hwall : wall = l ∨ wall = u) : (Q.jets z).space t wall 1 = 0 := by
    have hwJ : wall ∈ J := by
      rcases hwall with rfl | rfl
      · exact ⟨le_rfl,hlu.le⟩
      · exact ⟨hlu.le,le_rfl⟩
    have hwO : wall ∈ O := ⟨by linarith [hwJ.1],by linarith [hwJ.2]⟩
    change (Q₀.jets z).space t wall 1 = 0
    apply L.compactTerminalIntegral_space_zero μ hDr z ⟨ht,hwO⟩
    intro w
    have hs : 0 < 1*t+ -(r : ℝ) := by linarith
    have hz : (KD.jets w.val).space (1*t+ -(r : ℝ)) wall 1 = 0 := by
      rcases hwall with rfl | rfl
      · exact (hDWall w.val _ hs).1
      · exact (hDWall w.val _ hs).2
    simp only [L,Kbase,Ktime,C12JointFamilyOn.scalarAffine_terminal,
      C12JointFamilyOn.comp_terminal,C12JointFamilyOn.mono,C12JointFamilyOn.timeAffine,
      C12JetsOn.scalarAffine,C12JetsOn.mono,C12JetsOn.comp_time_affine,
      smul_apply,smul_eq_mul,hz,mul_zero]
  refine ⟨Q,fun z t ht => ⟨hNeumann z t ht l (Or.inl rfl),hNeumann z t ht u (Or.inr rfl)⟩,?_⟩
  intro z t ht x hx
  have hxO : x ∈ O := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  change (Q₀.jets z).time t x = a x * (Q₀.jets z).hessian t x 1 1 + b x * (Q₀.jets z).space t x 1
  apply L.compactTerminalIntegral_backward μ hDr z ⟨ht,hxO⟩ (a x) (b x)
  intro w
  have hs : 0 < 1*t+ -(r : ℝ) := by linarith
  have hpde := hDBack w.val _ hs x hx
  simp only [one_mul] at hpde
  simp only [L,Kbase,Ktime,C12JointFamilyOn.scalarAffine_terminal,
    C12JointFamilyOn.comp_terminal,C12JointFamilyOn.mono,C12JointFamilyOn.timeAffine,
    C12JetsOn.scalarAffine,C12JetsOn.mono,C12JetsOn.comp_time_affine,
    one_mul,smul_apply,smul_eq_mul]
  rw [show (KD.jets w.val).time (t+ -(r : ℝ)) x = _ from hpde]
  ring

/-- The actual reversed absorbing-primal C row admits joint C¹,² jets
on an open neighbourhood of the entire physical reflecting lower
interval. Both genuine regulator slopes vanish. -/
theorem exists_reverseAbsorbedC_even_jointC12 :
    ∃ Q : C12JointFamilyOn Dom
        (fun z : Ioo l u => twoWallNeumannEven l u (fun t x => C t x z.val)),
      (∀ z t, 0 < t → (Q.jets z).space t l 1 = 0 ∧ (Q.jets z).space t u 1 = 0) ∧
      ∀ z t, 0 < t → ∀ x ∈ J,
        (Q.jets z).time t x =
          a x * (Q.jets z).hessian t x 1 1 + b x * (Q.jets z).space t x 1 := by
  let H (z : Ioo l u) := twoWallNeumannEven l u (fun t x => C t x z.val)
  have hDom : IsOpen Dom := isOpen_Ioi.prod isOpen_Ioo
  have hLocal : ∀ p ∈ Dom, ∃ V : Set (ℝ × ℝ), IsOpen V ∧ p ∈ V ∧
      V ⊆ Dom ∧ Nonempty (C12JointFamilyOn V H) := by
    intro p hp
    let r := (p.1/2).toNNReal
    have hr : 0 < r := Real.toNNReal_pos.mpr (half_pos hp.1)
    have hr' : (r : ℝ) = p.1/2 := Real.coe_toNNReal _ (half_pos hp.1).le
    obtain ⟨KC,_,_⟩ := F.exists_reverseAbsorbedC_even_jointC12_local hlu hNull Lb hb R hr
    refine ⟨Ioi (r : ℝ) ×ˢ O,isOpen_Ioi.prod isOpen_Ioo,⟨?_,hp.2⟩,?_,⟨KC⟩⟩
    · rw [hr']; exact half_lt_self hp.1
    · intro q hq
      exact ⟨(NNReal.coe_pos.mpr hr).trans hq.1,hq.2⟩
  let Q := C12JointFamilyOn.of_localFamilies hDom hLocal
  have hJO : J ⊆ O := fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩
  refine ⟨Q,?_,?_⟩
  · intro z t ht
    let r := (t/2).toNNReal
    have hr : 0 < r := Real.toNNReal_pos.mpr (half_pos ht)
    have hr' : (r : ℝ) < t := by rw [Real.coe_toNNReal _ (half_pos ht).le]; exact half_lt_self ht
    obtain ⟨KC,hWall,_⟩ := F.exists_reverseAbsorbedC_even_jointC12_local hlu hNull Lb hb R hr
    have hEq (x : ℝ) (hx : x ∈ J) : (Q.jets z).space t x = (KC.jets z).space t x :=
      ((Q.jets z).space_eq_fderiv ⟨ht,hJO hx⟩).trans
        ((KC.jets z).space_eq_fderiv ⟨hr',hJO hx⟩).symm
    rw [hEq l ⟨le_rfl,hlu.le⟩,hEq u ⟨hlu.le,le_rfl⟩]
    exact hWall z t hr'
  · intro z t ht x hx
    let r := (t/2).toNNReal
    have hr : 0 < r := Real.toNNReal_pos.mpr (half_pos ht)
    have hr' : (r : ℝ) < t := by rw [Real.coe_toNNReal _ (half_pos ht).le]; exact half_lt_self ht
    obtain ⟨KC,_,hBack⟩ := F.exists_reverseAbsorbedC_even_jointC12_local hlu hNull Lb hb R hr
    have hq : (t,x) ∈ Dom := ⟨ht,hJO hx⟩
    have hk : (t,x) ∈ Ioi (r : ℝ) ×ˢ O := ⟨hr',hJO hx⟩
    have hTime := ((Q.jets z).time_eq_deriv hq).trans ((KC.jets z).time_eq_deriv hk).symm
    have hSpace := ((Q.jets z).space_eq_fderiv hq).trans ((KC.jets z).space_eq_fderiv hk).symm
    have hHess := ((Q.jets z).hessian_eq_fderiv hDom hq).trans
      ((KC.jets z).hessian_eq_fderiv (isOpen_Ioi.prod isOpen_Ioo) hk).symm
    rw [hTime,hSpace,hHess]
    exact hBack z t hr' x hx

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
