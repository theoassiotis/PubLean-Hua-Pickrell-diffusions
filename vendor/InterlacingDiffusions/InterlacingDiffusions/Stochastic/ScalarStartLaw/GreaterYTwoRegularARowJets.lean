module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointClosedCD
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularCRowJets
public import InterlacingDiffusions.Analysis.ScalarScaleDerivativePDE
public import InterlacingDiffusions.Analysis.ClosedScalarC12Continuation

/-! Compact primitive reconstruction of the absorbing primal A row in
reversed two-regular roles. The speed factor is kept literal. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option Elab.async false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology Interval

namespace InterlacingDiffusions.Analysis

/-- Compact spatial integration preserves joint continuity, including at
both ends of the physical interval. -/
theorem closedSpatialPrimitive_continuousOn
    {Y : Type*} [TopologicalSpace Y] {T : Set ℝ} {l u : ℝ} (hlu : l < u)
    {f : Y → ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun z : (ℝ × ℝ) × Y => f z.2 z.1.1 z.1.2)
      ((T ×ˢ Icc l u) ×ˢ univ)) :
    ContinuousOn (fun z : (ℝ × ℝ) × Y => ∫ q in l..z.1.2, f z.2 z.1.1 q)
      ((T ×ˢ Icc l u) ×ˢ univ) := by
  let S := (T ×ˢ Icc l u) ×ˢ (univ : Set Y)
  let g (z : S) (q : ℝ) := f z.val.2 z.val.1.1 (projIcc l u hlu.le q).val
  have hg : Continuous (uncurry g) := by
    apply hf.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).fst.fst.prodMk
        (continuous_subtype_val.comp ((continuous_projIcc (h := hlu.le)).comp continuous_snd)) |>.prodMk
          (continuous_subtype_val.comp continuous_fst).snd)
    intro z
    exact ⟨⟨z.1.property.1.1,(projIcc l u hlu.le z.2).property⟩,mem_univ _⟩
  have hp : Continuous (fun z : S => ∫ q in l..z.val.1.2, g z q) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hg
      continuous_subtype_val.fst.snd
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply hp.congr
  intro z
  exact intervalIntegral.integral_congr (fun q hq => by
    dsimp [g]
    rw [show (projIcc l u hlu.le q).val = q from congrArg Subtype.val
      (projIcc_of_mem hlu.le ((uIcc_subset_Icc ⟨le_rfl,hlu.le⟩ z.property.1.2) hq))])

/-- The compact primitive has its genuine one-sided spatial derivative
on the entire physical carrier. -/
theorem closedSpatialPrimitive_hasDerivWithinAt
    {l u x : ℝ} (hlu : l < u) (hx : x ∈ Icc l u) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc l u)) :
    HasDerivWithinAt (fun x => ∫ q in l..x, f q) (f x) (Icc l u) x := by
  let g (q : ℝ) := f (projIcc l u hlu.le q).val
  have hg : Continuous g := hf.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun q => (projIcc l u hlu.le q).property)
  have hD := (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable l x)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).hasDerivWithinAt (s := Icc l u)
  have hEq (r : ℝ) (hr : r ∈ Icc l u) :
      (∫ q in l..r, f q) = ∫ q in l..r, g q := by
    apply intervalIntegral.integral_congr
    intro q hq
    dsimp [g]
    rw [projIcc_of_mem hlu.le ((uIcc_subset_Icc ⟨le_rfl,hlu.le⟩ hr) hq)]
  have hD' := hD.congr_of_mem hEq hx
  simpa only [g,projIcc_of_mem hlu.le hx] using hD'

/-- Continuous closed one-sided jets follow from the genuine interior
derivative by compact FTC. -/
theorem hasDerivWithinAt_Icc_of_interior
    {l u x : ℝ} (hlu : l < u) (hx : x ∈ Icc l u) {f fx : ℝ → ℝ}
    (hf : ContinuousOn f (Icc l u)) (hfx : ContinuousOn fx (Icc l u))
    (hd : ∀ q ∈ Ioo l u, HasDerivAt f (fx q) q) :
    HasDerivWithinAt f (fx x) (Icc l u) x := by
  have he (r : ℝ) (hr : r ∈ Icc l u) :
      f r = (∫ q in l..r, fx q) + f l := by
    have hsub : Icc l r ⊆ Icc l u := Icc_subset_Icc le_rfl hr.2
    have hi : IntervalIntegrable fx volume l r := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hr.1]
      exact hfx.mono hsub
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
      (hf.mono hsub) (fun q hq => hd q ⟨hq.1,hq.2.trans_le hr.2⟩) hi
    rw [h]
    ring
  exact ((closedSpatialPrimitive_hasDerivWithinAt hlu hx hfx).add_const (f l)).congr_of_mem he hx

/-- A continuous density vanishing at the lower absorbing wall is the
compact primitive of its literal normalized C row. -/
theorem absorbingDensity_eq_negative_speed_primitive
    {l u : ℝ} (hlu : l < u) {A C m : ℝ → ℝ}
    (hA : ContinuousOn A (Icc l u)) (hC : ContinuousOn C (Icc l u))
    (hm : ContinuousOn m (Icc l u)) (hAl : A l = 0)
    (hAx : ∀ x ∈ Ioo l u, HasDerivAt A (-(m x) * C x) x)
    {x : ℝ} (hx : x ∈ Icc l u) :
    A x = -(∫ q in l..x, m q * C q) := by
  have hSub : Icc l x ⊆ Icc l u := Icc_subset_Icc le_rfl hx.2
  have hInt : IntervalIntegrable (fun q => -(m q) * C q) volume l x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.1]
    exact (hm.neg.mul hC).mono hSub
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (hA.mono hSub) (fun q hq => hAx q ⟨hq.1,hq.2.trans_le hx.2⟩)
    hInt
  simp only [neg_mul,intervalIntegral.integral_neg,hAl,sub_zero] at hFTC
  exact hFTC.symm

/-- Positive-time differentiation of a compact spatial primitive uses only
joint continuity and the actual time derivative of its integrand. -/
theorem closedSpatialPrimitive_hasDerivAt_time
    {Y : Type*} [TopologicalSpace Y] {T : Set ℝ} (hT : IsOpen T)
    {l u : ℝ} {f ft : Y → ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun z : (ℝ × ℝ) × Y => f z.2 z.1.1 z.1.2)
      ((T ×ˢ Icc l u) ×ˢ univ))
    (hft : ContinuousOn (fun z : (ℝ × ℝ) × Y => ft z.2 z.1.1 z.1.2)
      ((T ×ˢ Icc l u) ×ˢ univ))
    (ht : ∀ y t, t ∈ T → ∀ x ∈ Icc l u, HasDerivAt (fun s => f y s x) (ft y t x) t)
    (y : Y) {t x : ℝ} (ht₀ : t ∈ T) (hx : x ∈ Icc l u) :
    HasDerivAt (fun s => ∫ q in l..x, f y s q) (∫ q in l..x, ft y t q) t := by
  let e (z : ℝ × ℝ) : (ℝ × ℝ) × Y := ((z.2,z.1),y)
  have he : Continuous e := (continuous_snd.prodMk continuous_fst).prodMk continuous_const
  have hm : MapsTo e (Icc l x ×ˢ T) ((T ×ˢ Icc l u) ×ˢ univ) :=
    fun z hz => ⟨⟨hz.2,hz.1.1,hz.1.2.trans hx.2⟩,mem_univ _⟩
  exact hasDerivAt_intervalIntegral_parameter_of_le (f := fun q s => f y s q)
    (g := fun q s => ft y s q) hT hx.1 ht₀
    (hf.comp he.continuousOn hm) (hft.comp he.continuousOn hm)
    (fun q hq s hs => ht y s hs q ⟨hq.1,hq.2.trans hx.2⟩)

/-- The primitive of a closed C row has the genuine closed A jets.
This records all analytic obligations before choosing an open continuation. -/
theorem negativeSpeedPrimitive_closed_jets
    {Y : Type*} [TopologicalSpace Y] {T O : Set ℝ} (hT : IsOpen T)
    {l u : ℝ} (hlu : l < u) (hJO : Icc l u ⊆ O)
    (C : Y → ℝ → ℝ → ℝ) (K : C12JointFamilyOn (T ×ˢ O) C)
    {m mx : ℝ → ℝ} (hm : ContinuousOn m (Icc l u)) (hmx : ContinuousOn mx (Icc l u))
    (hmd : ∀ x ∈ Icc l u, HasDerivWithinAt m (mx x) (Icc l u) x) :
    let A (y : Y) (t x : ℝ) := -(∫ q in l..x, m q * C y t q)
    let At (y : Y) (t x : ℝ) := -(∫ q in l..x, m q * (K.jets y).time t q)
    let Ax (y : Y) (t x : ℝ) := -(m x * C y t x)
    let Axx (y : Y) (t x : ℝ) := -(mx x * C y t x + m x * (K.jets y).space t x 1)
    ContinuousOn (fun z : (ℝ × ℝ) × Y => A z.2 z.1.1 z.1.2) ((T ×ˢ Icc l u) ×ˢ univ) ∧
    ContinuousOn (fun z : (ℝ × ℝ) × Y => At z.2 z.1.1 z.1.2) ((T ×ˢ Icc l u) ×ˢ univ) ∧
    ContinuousOn (fun z : (ℝ × ℝ) × Y => Ax z.2 z.1.1 z.1.2) ((T ×ˢ Icc l u) ×ˢ univ) ∧
    ContinuousOn (fun z : (ℝ × ℝ) × Y => Axx z.2 z.1.1 z.1.2) ((T ×ˢ Icc l u) ×ˢ univ) ∧
    (∀ y t, t ∈ T → ∀ x ∈ Icc l u, HasDerivAt (fun s => A y s x) (At y t x) t) ∧
    (∀ y t, t ∈ T → ∀ x ∈ Icc l u, HasDerivWithinAt (A y t) (Ax y t x) (Icc l u) x) ∧
    (∀ y t, t ∈ T → ∀ x ∈ Icc l u, HasDerivWithinAt (Ax y t) (Axx y t x) (Icc l u) x) := by
  dsimp only
  let S := (T ×ˢ Icc l u) ×ˢ (univ : Set Y)
  have hSub : S ⊆ (T ×ˢ O) ×ˢ univ := prod_mono (prod_mono Subset.rfl hJO) Subset.rfl
  have hC := K.value.mono hSub
  have hCt := K.time.mono hSub
  have hCx := (K.space.clm_apply (continuousOn_const (c := (1 : ℝ)))).mono hSub
  have hM : ContinuousOn (fun z : (ℝ × ℝ) × Y => m z.1.2) S :=
    hm.comp continuous_fst.snd.continuousOn (fun z hz => hz.1.2)
  have hMx : ContinuousOn (fun z : (ℝ × ℝ) × Y => mx z.1.2) S :=
    hmx.comp continuous_fst.snd.continuousOn (fun z hz => hz.1.2)
  refine ⟨(closedSpatialPrimitive_continuousOn (f := fun y t q => m q * C y t q) hlu (hM.mul hC)).neg,
    (closedSpatialPrimitive_continuousOn (f := fun y t q => m q * (K.jets y).time t q) hlu (hM.mul hCt)).neg,
    (hM.mul hC).neg,((hMx.mul hC).add (hM.mul hCx)).neg,?_,?_,?_⟩
  · intro y t ht x hx
    exact (closedSpatialPrimitive_hasDerivAt_time
      (f := fun y t q => m q * C y t q) (ft := fun y t q => m q * (K.jets y).time t q)
      hT (hM.mul hC) (hM.mul hCt)
      (fun y t ht x hx => ((K.jets y).hasDerivAt_time t x ⟨ht,hJO hx⟩).const_mul (m x))
      y ht hx).neg
  · intro y t ht x hx
    have hc : ContinuousOn (C y t) (Icc l u) :=
      (K.jets y).continuous_value.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx => ⟨ht,hJO hx⟩)
    exact (closedSpatialPrimitive_hasDerivWithinAt hlu hx (hm.mul hc)).neg
  · intro y t ht x hx
    exact ((hmd x hx).mul
      ((K.jets y).scalar_hasDerivAt_space (show (t,x) ∈ T ×ˢ O from ⟨ht,hJO hx⟩)).hasDerivWithinAt).neg

end InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw InterlacingDiffusions.Analysis

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ Ioo l u) {k : ℝ} (hk : 0 < k)

local notation "J" => Icc l u
local notation "I" => Ioo l u
local notation "Pos" => Ioi (0 : ℝ)
local notation "O" => Ioo (2*l-u) (2*u-l)
local notation "mid" => ((l+u)/2)
local notation "p" => actualLifetimeRegularDensityReal G (dualInteriorRegular (E := E)) hNull hc hk
local notation "Ac" => closedActualDualDensity G hNull hc hk
local notation "m" => scalarSpeedDensity E.diffusion E.drift mid 1
local notation "mhat" => scalarSpeedDensity a b mid 1

include hlu in
/-- Exact reconstruction bridge: a genuine through-wall C family with
its literal interior block identity determines the actual absorbing A row.
The density is the actual killed density continued by zero at both ends. -/
theorem reverseAbsorbedA_eq_negative_speed_primitive_of_C
    (C : I → ℝ → ℝ → ℝ) (K : C12JointFamilyOn (Pos ×ˢ O) C)
    (hC : ∀ (z : I) t, 0 < t → ∀ x ∈ I,
      C z t x = diffusionTerminalC
        (actualLifetimeRegularDensity G (dualInteriorRegular (E := E)) hNull hc hk t.toNNReal)
        mhat x z.val)
    (z : I) {t x : ℝ} (ht : 0 < t) (hx : x ∈ J) :
    Ac t x z.val = -(∫ q in l..x, m q * C z t q) := by
  have hmJ : mid ∈ J := ⟨by linarith,by linarith⟩
  have hmEq (q : ℝ) (hq : q ∈ J) : m q = mhat q := by
    simp only [scalarSpeedDensity,E.diffusion_eq hq,E.scaleDensity_eq hmJ hq]
  have hJO : J ⊆ O := fun q hq => ⟨by linarith [hq.1],by linarith [hq.2]⟩
  have hCont : ContinuousOn (fun q => Ac t q z.val) J :=
    (closedActualDualDensity_continuousOn G hNull hc hk hlu).comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
      (fun q hq => ⟨ht,hq,z.property⟩)
  have hContC : ContinuousOn (C z t) J :=
    (K.jets z).continuous_value.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun q hq => ⟨ht,hJO hq⟩)
  have hM : ContinuousOn m J :=
    (E.regular.speedDensity_continuousOn (mem_univ mid) one_pos).mono (subset_univ J)
  have hAl : Ac t l z.val = 0 :=
    closedActualDualDensity_eq_zero_of_start_notMem G hNull hc hk (by simp) t z.val
  refine absorbingDensity_eq_negative_speed_primitive hlu hCont hContC hM hAl ?_ hx
  intro q hq
  obtain ⟨Q,_,_⟩ := exists_actualLifetimeRegularDensityReal_joint_backward_jets
    G (dualInteriorRegular (E := E)) hNull hc hk
  have hd := (Q.jets z).scalar_hasDerivAt_space (show (t,q) ∈ Pos ×ˢ I from ⟨ht,hq⟩)
  have hAt : HasDerivAt (fun q => Ac t q z.val) ((Q.jets z).space t q 1) q := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hq] with w hw
    exact closedActualDualDensity_eq_of_start_mem G hNull hc hk hw t z.val
  apply hAt.congr_deriv
  have h := hC z t ht q hq
  change C z t q = -(mhat q)⁻¹ * deriv (fun w => p t w z.val) q at h
  rw [← hmEq q (Ioo_subset_Icc_self hq),hd.deriv] at h
  rw [h]
  have hm0 : m q ≠ 0 := (E.regular.speedDensity_pos (c := mid) one_pos (mem_univ q)).ne'
  field_simp [hm0]

include hlu in
/-- Genuine A-row jets through both absorbing walls, reconstructed from
an identified through-wall C family. The backward equation holds on the
entire physical carrier, and both absorbing time traces vanish. -/
theorem exists_reverseAbsorbedA_closed_backward_jets_of_C
    (C : I → ℝ → ℝ → ℝ) (K : C12JointFamilyOn (Pos ×ˢ O) C)
    (hC : ∀ (z : I) t, 0 < t → ∀ x ∈ I,
      C z t x = diffusionTerminalC
        (actualLifetimeRegularDensity G (dualInteriorRegular (E := E)) hNull hc hk t.toNNReal)
        mhat x z.val) :
    ∃ V : I → ℝ → ℝ → ℝ,
      (∀ z t, 0 < t → EqOn (V z t) (fun x => Ac t x z.val) J) ∧
      ∃ Q : C12JointFamilyOn (Pos ×ˢ Ioo ((4*l-u)/3) ((4*u-l)/3)) V,
        (∀ z t, 0 < t → ∀ x ∈ J, (Q.jets z).time t x =
          E.diffusion x * (Q.jets z).hessian t x 1 1 + E.dualDrift x * (Q.jets z).space t x 1) ∧
        (∀ z t, 0 < t → ∀ x ∈ J,
          (Q.jets z).space t x 1 = -(m x * C z t x)) ∧
        (∀ z t, 0 < t →
          V z t l = 0 ∧ (Q.jets z).time t l = 0 ∧
          V z t u = 0 ∧ (Q.jets z).time t u = 0) := by
  let mx (x : ℝ) := -(E.dualDrift x / E.diffusion x) * m x
  have hJO : J ⊆ O := fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hm : ContinuousOn m J :=
    (E.regular.speedDensity_continuousOn (mem_univ mid) one_pos).mono (subset_univ J)
  have hmx : ContinuousOn mx J :=
    (((E.regular.dual.drift.div E.regular.diffusion.continuousOn
      (fun x hx => (E.regular.positive x hx).ne')).neg).mul
      (E.regular.speedDensity_continuousOn (mem_univ mid) one_pos)).mono (subset_univ J)
  have hmd (x : ℝ) (_ : x ∈ J) : HasDerivWithinAt m (mx x) J x :=
    (E.regular.hasDerivAt_speedDensity (mem_univ mid) (mem_univ x) one_pos).hasDerivWithinAt
  let A (z : I) (t x : ℝ) := -(∫ q in l..x, m q * C z t q)
  let At (z : I) (t x : ℝ) := -(∫ q in l..x, m q * (K.jets z).time t q)
  let Ax (z : I) (t x : ℝ) := -(m x * C z t x)
  let Axx (z : I) (t x : ℝ) := -(mx x * C z t x + m x * (K.jets z).space t x 1)
  obtain ⟨hA,hAt,hAx,hAxx,ht,hx,hxx⟩ :=
    negativeSpeedPrimitive_closed_jets isOpen_Ioi hlu hJO C K hm hmx hmd
  have hEq (z : I) (t : ℝ) (ht : 0 < t) : EqOn (A z t) (fun x => Ac t x z.val) J :=
    fun x hx => (reverseAbsorbedA_eq_negative_speed_primitive_of_C
      G hlu hNull hc hk C K hC z ht hx).symm
  let V (z : I) (t x : ℝ) := twoWallScalarC12Continuation l u (A z t) x
  let Q := twoWallScalarC12JointFamily isOpen_Ioi hlu A At Ax Axx hA hAt hAx hAxx ht hx hxx
  have hRead (z : I) (t : ℝ) (ht₀ : 0 < t) (x : ℝ) (hx₀ : x ∈ J) :=
    twoWallScalarC12Jet_readout_of_mem hlu (Q.jets z) (ht z) (hx z) (hxx z) ht₀ hx₀
  have hV (z : I) (t : ℝ) (ht₀ : 0 < t) : EqOn (V z t) (fun x => Ac t x z.val) J := by
    intro x hx₀
    exact (twoWallScalarC12Continuation_eq_of_mem (A z t) hx₀).trans (hEq z t ht₀ hx₀)
  have hPI (z : I) (t : ℝ) (ht₀ : 0 < t) (x : ℝ) (hx₀ : x ∈ I) :
      A z t x = p t x z.val :=
    (hEq z t ht₀ (Ioo_subset_Icc_self hx₀)).trans
      (closedActualDualDensity_eq_of_start_mem G hNull hc hk hx₀ t z.val)
  obtain ⟨Q₀,_,hPDE₀⟩ := exists_actualLifetimeRegularDensityReal_joint_backward_jets
    G (dualInteriorRegular (E := E)) hNull hc hk
  have hPX (z : I) (t : ℝ) (ht₀ : 0 < t) (x : ℝ) (hx₀ : x ∈ I) :
      (Q₀.jets z).space t x 1 = Ax z t x := by
    have hd := (hx z t ht₀ x (Ioo_subset_Icc_self hx₀)).hasDerivAt (Icc_mem_nhds hx₀.1 hx₀.2)
    have he : HasDerivAt (fun q => p t q z.val) (Ax z t x) x := by
      apply hd.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hx₀] with q hq
      exact (hPI z t ht₀ q hq).symm
    exact ((Q₀.jets z).scalar_hasDerivAt_space ⟨ht₀,hx₀⟩).unique he
  have hPDE (z : I) (t : ℝ) (ht₀ : 0 < t) :
      EqOn (At z t) (fun x => E.diffusion x * Axx z t x + E.dualDrift x * Ax z t x) J := by
    have hInt : EqOn (At z t) (fun x => E.diffusion x * Axx z t x + E.dualDrift x * Ax z t x) I := by
      intro x hx₀
      have htA : HasDerivAt (fun s => p s x z.val) (At z t x) t := by
        apply (ht z t ht₀ x (Ioo_subset_Icc_self hx₀)).congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds ht₀] with s hs
        exact (hPI z s hs x hx₀).symm
      have hTime := htA.unique ((Q₀.jets z).hasDerivAt_time t x ⟨ht₀,hx₀⟩)
      have hd := (hxx z t ht₀ x (Ioo_subset_Icc_self hx₀)).hasDerivAt (Icc_mem_nhds hx₀.1 hx₀.2)
      have hd' : HasDerivAt (fun q => (Q₀.jets z).space t q 1) (Axx z t x) x := by
        apply hd.congr_of_eventuallyEq
        filter_upwards [isOpen_Ioo.mem_nhds hx₀] with q hq
        exact hPX z t ht₀ q hq
      have hD2 := ((Q₀.jets z).hasFDerivAt_hessian t x ⟨ht₀,hx₀⟩).hasDerivAt.clm_apply
        (hasDerivAt_const x (1 : ℝ))
      have hSecond : HasDerivAt (fun q => (Q₀.jets z).space t q 1)
          ((Q₀.jets z).hessian t x 1 1) x := by
        simpa only [map_zero,add_zero] using hD2
      rw [hTime,hPDE₀ z t x ⟨ht₀,hx₀⟩,hSecond.unique hd',hPX z t ht₀ x hx₀]
    have hSlice (f : I → ℝ → ℝ → ℝ)
        (hf : ContinuousOn (fun q : (ℝ × ℝ) × I => f q.2 q.1.1 q.1.2)
          ((Pos ×ˢ J) ×ˢ univ)) : ContinuousOn (f z t) J :=
      hf.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
        (fun x hx => ⟨⟨ht₀,hx⟩,mem_univ _⟩)
    exact hInt.of_subset_closure (hSlice At hAt)
      (((E.regular.diffusion.continuousOn.mono (subset_univ J)).mul (hSlice Axx hAxx)).add
        ((E.regular.dual.drift.mono (subset_univ J)).mul (hSlice Ax hAx)))
      Ioo_subset_Icc_self (by rw [closure_Ioo hlu.ne])
  refine ⟨V,hV,Q,?_,?_,?_⟩
  · intro z t ht₀ x hx₀
    obtain ⟨h₁,h₂,h₃⟩ := hRead z t ht₀ x hx₀
    rw [h₁,h₂,h₃]
    exact hPDE z t ht₀ hx₀
  · intro z t ht₀ x hx₀
    exact (hRead z t ht₀ x hx₀).2.1
  · intro z t ht₀
    have hEnd (e : ℝ) (he : e = l ∨ e = u) :
        V z t e = 0 ∧ (Q.jets z).time t e = 0 := by
      have heJ : e ∈ J := by rcases he with rfl | rfl <;> exact ⟨by linarith,by linarith⟩
      have heI : e ∉ I := by rcases he with rfl | rfl <;> simp
      have hZero (s : ℝ) (hs : 0 < s) : A z s e = 0 :=
        (hEq z s hs heJ).trans
          (closedActualDualDensity_eq_zero_of_start_notMem G hNull hc hk heI s z.val)
      have hd : HasDerivAt (fun s => A z s e) 0 t := by
        apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds ht₀] with s hs using hZero s hs
      exact ⟨(hV z t ht₀ heJ).trans
        (closedActualDualDensity_eq_zero_of_start_notMem G hNull hc hk heI t z.val),
        (hRead z t ht₀ e heJ).1.trans ((ht z t ht₀ e heJ).unique hd)⟩
    exact ⟨(hEnd l (Or.inl rfl)).1,(hEnd l (Or.inl rfl)).2,
      (hEnd u (Or.inr rfl)).1,(hEnd u (Or.inr rfl)).2⟩

/-- The actual reversed absorbing primal density has genuine joint
backward jets through both physical absorbing walls. All C-family
premises of the reconstruction bridge are supplied by the actual
reflected scalar law. -/
theorem exists_reverseAbsorbedA_closed_backward_jets
    (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
    (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) :
    ∃ V : I → ℝ → ℝ → ℝ,
      (∀ z t, 0 < t → EqOn (V z t) (fun x => Ac t x z.val) J) ∧
      ∃ Q : C12JointFamilyOn (Pos ×ˢ Ioo ((4*l-u)/3) ((4*u-l)/3)) V,
        (∀ z t, 0 < t → ∀ x ∈ J, (Q.jets z).time t x =
          E.diffusion x * (Q.jets z).hessian t x 1 1 + E.dualDrift x * (Q.jets z).space t x 1) ∧
        (∀ z t, 0 < t → ∀ x ∈ J,
          (Q.jets z).space t x 1 =
            -(m x * F.reverseAbsorbedCEntry hlu hNull L hb R t x z.val)) ∧
        (∀ z t, 0 < t →
          V z t l = 0 ∧ (Q.jets z).time t l = 0 ∧
          V z t u = 0 ∧ (Q.jets z).time t u = 0) := by
  let C (z : I) := twoWallNeumannEven l u
    (fun t x => F.reverseAbsorbedCEntry hlu hNull L hb R t x z.val)
  obtain ⟨K,_,_⟩ := F.exists_reverseAbsorbedC_even_jointC12 hlu hNull L hb R
  have hC (z : I) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I) :
      C z t x = diffusionTerminalC
        (actualLifetimeRegularDensity G (dualInteriorRegular (E := E)) hNull hc hk t.toNNReal)
        mhat x z.val := by
    rw [show C z t x = F.reverseAbsorbedCEntry hlu hNull L hb R t x z.val from
      twoWallNeumannEven_eq_of_mem _ (Ioo_subset_Icc_self hx)]
    exact F.reverseAbsorbedCEntry_eq_diffusionTerminalC hlu hNull L hb R G hc hk ht ⟨x,hx⟩ z
  obtain ⟨V,hV,Q,hPDE,hSlope,hWall⟩ :=
    exists_reverseAbsorbedA_closed_backward_jets_of_C G hlu hNull hc hk C K hC
  refine ⟨V,hV,Q,hPDE,?_,hWall⟩
  intro z t ht x hx
  rw [hSlope z t ht x hx]
  exact congrArg (fun r => -(m x * r)) (twoWallNeumannEven_eq_of_mem _ hx)

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
