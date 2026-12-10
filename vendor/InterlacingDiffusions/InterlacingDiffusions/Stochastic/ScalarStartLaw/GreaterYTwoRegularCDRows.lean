module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReverseAbsorbedCDF
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedDensityBackward
public import InterlacingDiffusions.Analysis.C12IntegralOn

/-! Reversed two-regular scalar lower rows for arXiv:1607.07182v3,
(10)–(11) and the paragraph after Proposition 2.14. The absorbed
primal retains its full CDF;
its autonomous dual reflects at both physical endpoints. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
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
local notation "Ut" => (fun (y : ℝ) (t x : ℝ) => dt t x y)
local notation "A" => Ioi (0 : ℝ)
local notation "J" => Icc l u
local notation "O" => Ioo (2*l-u) (2*u-l)
local notation "Dom" => A ×ˢ O

private theorem reflectedRelativeDensity_graph_profiles (y : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ v : ℕ → ℝ → ℝ,
      (∀ n, ContDiffOn ℝ 2 (v n) (Ioo (l-1) (u+1)) ∧ deriv (v n) l = 0 ∧ deriv (v n) u = 0) ∧
      Tendsto (fun n => (eLpNorm (v n - U y t) 2 ν).toReal) atTop (𝓝 0) ∧
      Tendsto (fun n => (eLpNorm (scalarDiffusionGenerator a b (v n) - Ut y t) 2 ν).toReal)
        atTop (𝓝 0) := by
  let r := (t/2).toNNReal
  have hr : 0 < r := Real.toNNReal_pos.mpr (half_pos ht)
  have hr' : (r : ℝ) = t/2 := Real.coe_toNNReal _ (half_pos ht).le
  have hSum : r + r = t.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add, hr', Real.coe_toNNReal _ ht.le]
    ring
  let g := F.reflectedRelativeDensityTest hlu hNull Lb hb R hr y
  have hAction (s : ℝ≥0) (hs : 0 < s) (x : ℝ) :
      F.reflectedAction hlu g s x = d (s+r) x y := by
    rw [← F.integral_ambientReflectedTimeKernel hlu hNull Lb hb]
    rw [F.integral_ambientReflectedTimeKernel hlu hNull Lb hb,
      F.reflectedAction_relativeDensityTest_add hlu hNull Lb hb R hr hs]
  have hDt (x : ℝ) (_ : x ∈ Icc l u) :
      HasDerivAt (fun s => F.reflectedAction hlu g s x) (Ut y t x) (r : ℝ) := by
    let shift (s : ℝ) := s+(r : ℝ)
    have hAt : shift r = t := by dsimp [shift]; rw [hr']; ring
    have hDerivative := F.reflectedRelativeDensity_hasDerivAt_time hlu hNull Lb hb R ht x y
    rw [← hAt] at hDerivative
    have hS : HasDerivAt shift 1 (r : ℝ) := (hasDerivAt_id (r : ℝ)).add_const (r : ℝ)
    have h := hDerivative.scomp (r : ℝ) hS
    rw [hAt, one_smul] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (NNReal.coe_pos.mpr hr)] with s hs
    have he : (s.toNNReal+r : ℝ≥0) = (shift s).toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_add, Real.coe_toNNReal _ hs.le]
      exact (Real.coe_toNNReal _ (add_nonneg hs.le r.coe_nonneg)).symm
    change F.reflectedAction hlu g s x = d (shift s).toNNReal x y
    rw [← he, ← hAction s.toNNReal (Real.toNNReal_pos.mpr hs) x,
      Real.coe_toNNReal _ hs.le]
  obtain ⟨v,hv,_,_,_,hV,hW⟩ :=
    F.reflectedAction_exists_graph_profiles hlu hNull Lb hb R g hr (Ut y t) hDt
  have he : (fun x => F.reflectedAction hlu g r x) = U y t := by
    funext x
    rw [hAction r hr x, hSum]
  exact ⟨v,hv,by simpa only [he] using hV,hW⟩

/-- The actual reflected relative density has joint backward jets even
when its terminal parameter is a physical endpoint. -/
theorem exists_reflectedRelativeDensity_even_jointC12 :
    ∃ Q : C12JointFamilyOn Dom (fun y : ℝ => twoWallNeumannEven l u (U y)),
      (∀ y t, 0 < t → (Q.jets y).space t l 1 = 0 ∧ (Q.jets y).space t u 1 = 0) ∧
      ∀ y t, 0 < t → ∀ x ∈ J,
        (Q.jets y).time t x =
          a x * (Q.jets y).hessian t x 1 1 + b x * (Q.jets y).space t x 1 := by
  let big := (A ×ˢ J) ×ˢ (univ : Set ℝ)
  let e (q : (ℝ × ℝ) × ℝ) : ℝ × ℝ × ℝ := (q.1.1,q.1.2,q.2)
  have he : Continuous e := continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  have hm : MapsTo e big (A ×ˢ (univ : Set (ℝ × ℝ))) := fun q hq => ⟨hq.1.1,mem_univ _⟩
  have hU : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => U q.2 q.1.1 q.1.2) big :=
    (F.reflectedRelativeDensity_continuousOn_positive hlu hNull Lb hb R).comp (f := e) he.continuousOn hm
  have hUt : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => Ut q.2 q.1.1 q.1.2) big :=
    (F.reflectedRelativeDensityTime_continuousOn_positive hlu hNull Lb hb R).comp (f := e) he.continuousOn hm
  refine exists_twoRegularNeumannEven_backwardFamily (Z := ℝ) E hlu U Ut hU hUt ?_ ?_
  · intro y t ht x hx
    exact F.reflectedRelativeDensity_hasDerivAt_time hlu hNull Lb hb R ht x y
  · intro y t ht
    exact F.reflectedRelativeDensity_graph_profiles hlu hNull Lb hb R y ht

/-- Physical derivatives of the reflected relative density agree with
its open even jets, including both physical starting walls. -/
theorem reflectedRelativeDensity_even_jointC12_physical_eq
    (K : C12JointFamilyOn Dom (fun y : ℝ => twoWallNeumannEven l u (U y)))
    (z : ℝ) {t x : ℝ} (ht : 0 < t) (hx : x ∈ J) :
    (K.jets z).time t x = dt t x z ∧
      (K.jets z).space t x 1 = derivWithin (fun w => d t.toNNReal w z) J x ∧
      (K.jets z).hessian t x 1 1 =
        derivWithin (fun v => derivWithin (fun w => d t.toNNReal w z) J v) J x := by
  have hJO : J ⊆ O := fun w hw => ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have hT := (K.jets z).hasDerivAt_time t x ⟨ht,hJO hx⟩
  have hT' : HasDerivAt (fun s => d s.toNNReal x z) ((K.jets z).time t x) t :=
    hT.congr_of_eventuallyEq (Eventually.of_forall fun s =>
      (twoWallNeumannEven_eq_of_mem (U z) (t := s) hx).symm)
  have hDx (v : ℝ) (hv : v ∈ J) :
      (K.jets z).space t v 1 = derivWithin (fun w => d t.toNNReal w z) J v := by
    have h := ((K.jets z).scalar_hasDerivAt_space ⟨ht,hJO hv⟩).hasDerivWithinAt (s := J)
    exact ((h.congr_of_mem (fun w hw =>
      (twoWallNeumannEven_eq_of_mem (U z) (t := t) hw).symm) hv).derivWithin
      (uniqueDiffOn_Icc hlu v hv)).symm
  have hXX : HasDerivWithinAt (fun v => (K.jets z).space t v 1)
      ((K.jets z).hessian t x 1 1) J x := by
    have h := ((K.jets z).hasFDerivAt_hessian t x ⟨ht,hJO hx⟩).hasDerivAt.clm_apply
      (hasDerivAt_const x (1 : ℝ))
    simpa only [map_zero,add_zero] using h.hasDerivWithinAt (s := J)
  refine ⟨hT'.unique (F.reflectedRelativeDensity_hasDerivAt_time hlu hNull Lb hb R ht x z),
    hDx x hx,?_⟩
  exact ((hXX.congr_of_mem (fun v hv => (hDx v hv).symm) hx).derivWithin
    (uniqueDiffOn_Icc hlu x hx)).symm

/-- Both genuine one-sided spatial derivatives are jointly continuous
on the closed physical start interval, for every real terminal parameter. -/
theorem reflectedRelativeDensity_closedSpatialJets_continuousOn :
    ContinuousOn (fun q : ℝ × ℝ × ℝ =>
      derivWithin (fun w => d q.1.toNNReal w q.2.2) J q.2.1)
      (A ×ˢ (J ×ˢ univ)) ∧
    ContinuousOn (fun q : ℝ × ℝ × ℝ =>
      derivWithin (fun v => derivWithin (fun w => d q.1.toNNReal w q.2.2) J v) J q.2.1)
      (A ×ˢ (J ×ˢ univ)) := by
  obtain ⟨K,_,_⟩ := F.exists_reflectedRelativeDensity_even_jointC12 hlu hNull Lb hb R
  let e (q : ℝ × ℝ × ℝ) : (ℝ × ℝ) × ℝ := ((q.1,q.2.1),q.2.2)
  have he : Continuous e := (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  have hm : MapsTo e (A ×ˢ (J ×ˢ univ)) (Dom ×ˢ univ) := by
    intro q hq
    exact ⟨⟨hq.1,by constructor <;> linarith [hq.2.1.1,hq.2.1.2]⟩,mem_univ _⟩
  constructor
  · refine ((K.space.clm_apply (continuousOn_const (c := (1 : ℝ)))).comp (f := e) he.continuousOn hm).congr ?_
    intro q hq
    exact (F.reflectedRelativeDensity_even_jointC12_physical_eq hlu hNull Lb hb R K q.2.2 hq.1 hq.2.1).2.1.symm
  · refine (((K.hessian.clm_apply (continuousOn_const (c := (1 : ℝ)))).clm_apply
      (continuousOn_const (c := (1 : ℝ)))).comp (f := e) he.continuousOn hm).congr ?_
    intro q hq
    exact (F.reflectedRelativeDensity_even_jointC12_physical_eq hlu hNull Lb hb R K q.2.2 hq.1 hq.2.1).2.2.symm

/-- The actual reflected relative density has zero physical inward
slope at both lower reflecting walls. -/
theorem reflectedRelativeDensity_closed_neumann {t : ℝ} (ht : 0 < t) (z : ℝ) :
    derivWithin (fun w => d t.toNNReal w z) J l = 0 ∧
      derivWithin (fun w => d t.toNNReal w z) J u = 0 := by
  obtain ⟨K,hW,_⟩ := F.exists_reflectedRelativeDensity_even_jointC12 hlu hNull Lb hb R
  obtain ⟨hl,hu⟩ := hW z t ht
  exact ⟨(F.reflectedRelativeDensity_even_jointC12_physical_eq hlu hNull Lb hb R K z ht
      ⟨le_rfl,hlu.le⟩).2.1.symm.trans hl,
    (F.reflectedRelativeDensity_even_jointC12_physical_eq hlu hNull Lb hb R K z ht
      ⟨hlu.le,le_rfl⟩).2.1.symm.trans hu⟩

/-- The reversed D row is the actual reflected Lebesgue density. Its
physical lower start admits both Neumann cancellations. -/
theorem exists_reverseAbsorbedD_even_jointC12 :
    ∃ Q : C12JointFamilyOn Dom
        (fun z : Ioo l u => twoWallNeumannEven l u
          (fun t x => F.reflectedLebesgueDensity hlu hNull Lb hb R t.toNNReal x z.val)),
      (∀ z t, 0 < t → (Q.jets z).space t l 1 = 0 ∧ (Q.jets z).space t u 1 = 0) ∧
      ∀ z t, 0 < t → ∀ x ∈ J,
        (Q.jets z).time t x =
          a x * (Q.jets z).hessian t x 1 1 + b x * (Q.jets z).space t x 1 :=
  F.exists_reflectedLebesgueDensity_even_jointC12 hlu hNull Lb hb R

/-- The physical continuation of the reversed C row. The terminal
parameter stays interior; its reflected lower start may be either wall.
The actual source dual speed is retained in the identification below. -/
def reverseAbsorbedCEntry (t x z : ℝ) : ℝ :=
  deriv (fun w => d t.toNNReal w x) z

local notation "C" => F.reverseAbsorbedCEntry hlu hNull Lb hb R

/-- Literal dual-speed normalization identifies C with the actual
absorbed primal derivative. This is not a unit-speed replacement. -/
theorem reverseAbsorbedCEntry_eq_diffusionTerminalC
    {c k : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
    (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
    (hc : c ∈ Ioo l u) (hk : 0 < k)
    {t : ℝ} (ht : 0 < t) (x z : Ioo l u) :
    C t x.val z.val = diffusionTerminalC
      (actualLifetimeRegularDensity G (dualInteriorRegular (E := E)) hNull hc hk t.toNNReal)
      m x.val z.val := by
  rw [F.reverseAbsorbed_diffusionTerminalC_eq_reflected_deriv hlu hNull Lb hb R G hc hk
    (Real.toNNReal_pos.mpr ht)]
  have hm : m x.val ≠ 0 := (R.speedDensity_pos (c := mid) one_pos x.property).ne'
  have hd := congrArg (fun f : ℝ → ℝ => deriv f z.val)
    (show (fun w => F.reflectedLebesgueDensity hlu hNull Lb hb R t.toNNReal w x.val) =
      fun w => m x.val * d t.toNNReal w x.val from rfl)
  rw [hd,deriv_const_mul_field]
  exact (mul_div_cancel_left₀ (C t x.val z.val) hm).symm

include hlu in
/-- The compatible absorbed primal scale is literally the reflecting
dual speed, including both physical endpoints. -/
theorem reverseAbsorbed_scaleDensity_eq_reflectedSpeed {x : ℝ} (hx : x ∈ J) :
    scalarScaleDensity E.diffusion E.dualDrift mid (1/(E.diffusion mid*1)) x = m x := by
  have hc : mid ∈ J := ⟨by linarith,by linarith⟩
  change scalarScaleDensity E.diffusion (fun y => deriv E.diffusion y - E.drift y) mid
    (1/(E.diffusion mid*1)) x = m x
  rw [E.regular.dual_scaleDensity (mem_univ mid) (mem_univ x) one_pos]
  simp only [scalarSpeedDensity,E.diffusion_eq hx,E.scaleDensity_eq hc hx]

/-- C is jointly continuous through both physical reflecting lower
walls. The derivative is supplied by actual reflected density jets. -/
theorem reverseAbsorbedCEntry_continuousOn :
    ContinuousOn (fun q : ℝ × ℝ × ℝ => C q.1 q.2.1 q.2.2)
      (A ×ˢ (J ×ˢ Ioo l u)) := by
  obtain ⟨K,_,_⟩ := F.exists_reflectedRelativeDensity_even_jointC12 hlu hNull Lb hb R
  let e (q : ℝ × ℝ × ℝ) : (ℝ × ℝ) × ℝ := ((q.1,q.2.2),q.2.1)
  have he : Continuous e := (continuous_fst.prodMk continuous_snd.snd).prodMk continuous_snd.fst
  have hm : MapsTo e (A ×ˢ (J ×ˢ Ioo l u)) (Dom ×ˢ univ) := by
    intro q hq
    exact ⟨⟨hq.1,by constructor <;> linarith [hq.2.2.1,hq.2.2.2]⟩,mem_univ _⟩
  refine ((K.space.clm_apply (continuousOn_const (c := (1 : ℝ)))).comp (f := e) he.continuousOn hm).congr ?_
  intro q hq
  have hD := (K.jets q.2.1).scalar_hasDerivAt_space (hm hq).1
  have hDer : HasDerivAt (fun w => d q.1.toNNReal w q.2.1)
      ((K.jets q.2.1).space q.1 q.2.2 1) q.2.2 := by
    apply hD.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hq.2.2] with w hw
    exact (twoWallNeumannEven_eq_of_mem (U q.2.1) (t := q.1) (Ioo_subset_Icc_self hw)).symm
  exact hDer.deriv

/-- A genuine starting derivative of the reflected relative row at an
interior point, uniformly meaningful for every physical terminal point. -/
theorem reflectedRelativeDensity_hasDerivAt_start {t : ℝ} (ht : 0 < t)
    (x : ℝ) (z : Ioo l u) :
    HasDerivAt (fun w => d t.toNNReal w x) (C t x z.val) z.val := by
  obtain ⟨K,_,_⟩ := F.exists_reflectedRelativeDensity_even_jointC12 hlu hNull Lb hb R
  have hz : z.val ∈ O := ⟨by linarith [z.property.1],by linarith [z.property.2]⟩
  have hd := (K.jets x).scalar_hasDerivAt_space ⟨ht,hz⟩
  have he : HasDerivAt (fun w => d t.toNNReal w x)
      ((K.jets x).space t z.val 1) z.val := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds z.property] with w hw
    exact (twoWallNeumannEven_eq_of_mem (U x) (t := t) (Ioo_subset_Icc_self hw)).symm
  exact he.differentiableAt.hasDerivAt

/-- Differentiating the positive-time semigroup split in the interior
terminal parameter transports the actual C row by the reflected law.
Compact joint continuity supplies the differentiation bound. -/
theorem reverseAbsorbedCEntry_semigroup {r s : ℝ≥0} (hr : 0 < r) (hs : 0 < s)
    (x : ℝ) (z : Ioo l u) :
    C (s+r) x z.val = ∫ w : J, C r w.val z.val
      ∂F.reflectedTimeLaw hlu s (projIcc l u hlu.le x) := by
  let μ := F.reflectedTimeLaw hlu s (projIcc l u hlu.le x)
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ,reflectedTimeLaw]
    exact (Measure.isProbabilityMeasure_map_iff
      (F.reflectedObservation_measurable hlu s (projIcc l u hlu.le x)).aemeasurable).2 inferInstance
  let f (v : ℝ) (w : J) := d r v w.val
  let f' (v : ℝ) (w : J) := C r w.val v
  have hF : ContinuousOn (uncurry f) (Ioo l u ×ˢ univ) := by
    let e (q : ℝ × J) : ℝ × ℝ × ℝ := (r,q.1,q.2.val)
    have he : Continuous e := continuous_const.prodMk (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))
    have hh := (F.reflectedRelativeDensity_continuousOn_positive hlu hNull Lb hb R).comp (f := e)
      he.continuousOn (s := Ioo l u ×ˢ (univ : Set J))
      (fun _ _ => ⟨NNReal.coe_pos.mpr hr,mem_univ _⟩)
    refine hh.congr ?_
    intro q hq
    change d r q.1 q.2.val = d ((r : ℝ).toNNReal) q.1 q.2.val
    rw [Real.toNNReal_coe]
  have hF' : ContinuousOn (uncurry f') (Ioo l u ×ˢ univ) := by
    let e (q : ℝ × J) : ℝ × ℝ × ℝ := (r,q.2.val,q.1)
    have he : Continuous e := continuous_const.prodMk
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
    have hh := (F.reverseAbsorbedCEntry_continuousOn hlu hNull Lb hb R).comp (f := e)
      he.continuousOn (s := Ioo l u ×ˢ (univ : Set J))
      (fun q hq => ⟨NNReal.coe_pos.mpr hr,q.2.property,hq.1⟩)
    exact hh.congr (fun q hq => rfl)
  have hd := CompactParametricIntegral.hasDerivAt_integral μ isOpen_Ioo hF hF'
    (fun v hv w => by
      simpa only [f,f',Real.toNNReal_coe] using
        F.reflectedRelativeDensity_hasDerivAt_start hlu hNull Lb hb R
          (NNReal.coe_pos.mpr hr) w.val ⟨v,hv⟩) z.property
  have hCK (v : ℝ) : (∫ w : J, f v w ∂μ) = d (s+r) x v := by
    have hh := F.reflectedAction_relativeDensityTest_add hlu hNull Lb hb R hr hs x v
    change (∫ w : J, d r v w.val ∂μ) = _
    simp only [reflectedAction,Real.toNNReal_coe,reflectedRelativeDensityTest_apply] at hh
    exact (integral_congr_ae (ae_of_all _ fun (w : J) =>
      F.reflectedRelativeDensity_symm hlu hNull Lb hb R r v w.val)).trans hh
  have hd' : HasDerivAt (fun v => d (s+r) v x) (∫ w : J, f' z.val w ∂μ) z.val :=
    hd.congr_of_eventuallyEq (Eventually.of_forall fun v =>
      (F.reflectedRelativeDensity_symm hlu hNull Lb hb R (s+r) v x).trans (hCK v).symm)
  have hAdd : ((s : ℝ)+(r : ℝ)).toNNReal = s+r := by
    rw [← NNReal.coe_add,Real.toNNReal_coe]
  simpa only [reverseAbsorbedCEntry,hAdd,Real.toNNReal_coe,μ,f'] using hd'.deriv

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
