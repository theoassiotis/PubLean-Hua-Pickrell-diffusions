module

public import InterlacingDiffusions.Analysis.TwoWallLeftSlopeJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedCEntryJointJets

/-! Primal A jets through both finite physical walls for an absorbing
left endpoint and reflecting right endpoint. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology Interval
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ}
  {W : ScalarOneWallExhaustion (Ioo l u) false u}
  {A : ScalarTwoRegularExtension a b l u}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (D : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u)) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "mid" => (l+u)/2
local notation "J" => Icc l u
local notation "Pos" => Ioi (0 : ℝ)
local notation "O" => Ioo (2*l-u) (2*u-l)
local notation "m" => scalarSpeedDensity a b mid 1
local notation "s'" => scalarScaleDensity a b mid 1
local notation "d" => F.actualFiniteMixedRelativeDensity G rfl hlu hNull R D L hb hρ hNoise
local notation "p" => F.actualFiniteMixedDensity G rfl hlu hNull R D L hb hρ hNoise
local notation "C" => F.actualFiniteMixedCEntry G rfl hlu hNull R D L hb hρ hNoise
local notation "dt" => fun (t x y : ℝ) => deriv (fun s : ℝ => d s.toNNReal x y) t
local notation "dx" => fun (t x y : ℝ) => derivWithin (fun z : ℝ => d t.toNNReal z y) J x
local notation "dxx" => fun (t x y : ℝ) => derivWithin (fun z : ℝ => dx t z y) J x

include G hlu in
/-- The physical A slope is the actual C entry times negative primal
scale, including at the absorbing left wall. -/
theorem actualFiniteMixedAEntry_hasDerivWithinAt_of_C
    {t x y : ℝ} (ht : 0 < t) (hx : x ∈ J) :
    HasDerivWithinAt (fun z => p t.toNNReal z y) (-(s' x)*C t x y) J x := by
  have hV := F.actualFiniteMixedRelativeDensity_contDiffOn_closed G rfl hlu hNull R D L hb hρ hNoise ht y
  have hD := ((hV.differentiableOn (by norm_num) x hx).hasDerivWithinAt).const_mul (m y)
  have hFlux := (F.actualFiniteMixedRelativeDensity_closed_flux G rfl hlu hNull R D L hb hρ hNoise
    ht y).1 hx
  change dx t x y = s' x * ∫ z in u..x, m z * dt t z y at hFlux
  change HasDerivWithinAt (fun z => p t.toNNReal z y) (m y * dx t x y) J x at hD
  apply hD.congr_deriv
  rw [hFlux,actualFiniteMixedCEntry]
  ring

include G hlu in
/-- A physical density jet agrees with the original Lebesgue density
on the entire interval and solves its primal backward equation there. -/
theorem exists_actualFiniteMixedAEntry_closed_backward_jets :
    ∃ V : J → ℝ → ℝ → ℝ,
      (∀ y t, 0 < t → EqOn (V y t) (fun x => p t.toNNReal x y.val) J) ∧
      ∃ K : C12JointFamilyOn (Pos ×ˢ O) V,
        (∀ y t, 0 < t → ∀ x ∈ J, (K.jets y).time t x =
          a x * (K.jets y).hessian t x 1 1 + b x * (K.jets y).space t x 1) ∧
        (∀ y t, 0 < t → V y t l = 0 ∧ (K.jets y).time t l = 0 ∧
          (K.jets y).space t l 1 = -(s' l) * C t l y.val) ∧
        (∀ y t, 0 < t → (K.jets y).space t u 1 = 0) := by
  let v (y : J) (t x : ℝ) := p t.toNNReal x y.val
  let vt (y : J) (t x : ℝ) := m y.val * dt t x y.val
  let vx (y : J) (t x : ℝ) := m y.val * dx t x y.val
  let vxx (y : J) (t x : ℝ) := m y.val * dxx t x y.val
  let βt (y : J) (t : ℝ) := -(s' l) * deriv (fun s : ℝ => C s l y.val) t
  let Dom := (Pos ×ˢ J) ×ˢ (univ : Set J)
  let Q := Pos ×ˢ (J ×ˢ J)
  let e (z : (ℝ × ℝ) × J) : ℝ × ℝ × ℝ := (z.1.1,z.1.2,z.2.val)
  have he : Continuous e := continuous_fst.fst.prodMk
    (continuous_fst.snd.prodMk (continuous_subtype_val.comp continuous_snd))
  have hM : MapsTo e Dom Q := fun z hz => ⟨hz.1.1,hz.1.2,z.2.property⟩
  have hcJ : mid ∈ J := ⟨by linarith,by linarith⟩
  have hm : ContinuousOn m J :=
    ((A.regular.speedDensity_continuousOn (mem_univ mid) one_pos).mono (subset_univ J)).congr
      (fun z hz => by simp only [scalarSpeedDensity,A.diffusion_eq hz,A.scaleDensity_eq hcJ hz])
  have hMt : ContinuousOn (fun z : (ℝ × ℝ) × J => m z.2.val) Dom :=
    hm.comp (continuous_subtype_val.comp continuous_snd).continuousOn (fun z _ => z.2.property)
  have hD := F.actualFiniteMixedRelativeDensity_value_timeJets_continuousOn G rfl hlu hNull R D L hb hρ hNoise
  obtain ⟨hDX,hDXX⟩ := F.actualFiniteMixedRelativeDensity_closedSpatialJets_continuousOn
    G rfl hlu hNull R D L hb hρ hNoise (Subset.rfl : Pos ⊆ Pos) hD.2.1
  have hV : ContinuousOn (fun z : (ℝ × ℝ) × J => v z.2 z.1.1 z.1.2) Dom :=
    (hMt.mul (hD.1.comp he.continuousOn hM)).congr (fun _ _ => rfl)
  have hVT : ContinuousOn (fun z : (ℝ × ℝ) × J => vt z.2 z.1.1 z.1.2) Dom :=
    (hMt.mul (hD.2.1.comp he.continuousOn hM)).congr (fun _ _ => rfl)
  have hVX : ContinuousOn (fun z : (ℝ × ℝ) × J => vx z.2 z.1.1 z.1.2) Dom :=
    (hMt.mul (hDX.comp he.continuousOn hM)).congr (fun _ _ => rfl)
  have hVXX : ContinuousOn (fun z : (ℝ × ℝ) × J => vxx z.2 z.1.1 z.1.2) Dom :=
    (hMt.mul (hDXX.comp he.continuousOn hM)).congr (fun _ _ => rfl)
  let f (z : ℝ × J) : ℝ × ℝ × ℝ := (z.1,l,z.2.val)
  have hf : Continuous f := continuous_fst.prodMk
    (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))
  have hF : MapsTo f (Pos ×ˢ univ) Q := fun z hz => ⟨hz.1,⟨le_rfl,hlu.le⟩,z.2.property⟩
  have hβt : ContinuousOn (fun z : ℝ × J => βt z.2 z.1) (Pos ×ˢ univ) :=
    (continuousOn_const.mul ((F.actualFiniteMixedCEntry_time_continuousOn
      G rfl hlu hNull R D L hb hρ hNoise).comp hf.continuousOn hF)).congr (fun _ _ => rfl)
  have hT (y : J) (t : ℝ) (ht : t ∈ Pos) (x : ℝ) (_ : x ∈ J) :
      HasDerivAt (fun s => v y s x) (vt y t x) t :=
    ((F.actualFiniteMixedRelativeDensity_differentiableAt_time G rfl hlu hNull R D L hb hρ hNoise
      ht x y.val).hasDerivAt.const_mul (m y.val))
  have hC2 (y : J) (t : ℝ) (ht : t ∈ Pos) : ContDiffOn ℝ 2 (fun x => d t.toNNReal x y.val) J :=
    F.actualFiniteMixedRelativeDensity_contDiffOn_closed G rfl hlu hNull R D L hb hρ hNoise ht y.val
  have hX (y : J) (t : ℝ) (ht : t ∈ Pos) (x : ℝ) (hx : x ∈ J) :
      HasDerivWithinAt (v y t) (vx y t x) J x :=
    ((hC2 y t ht).differentiableOn (by norm_num) x hx).hasDerivWithinAt.const_mul (m y.val)
  have hXX (y : J) (t : ℝ) (ht : t ∈ Pos) (x : ℝ) (hx : x ∈ J) :
      HasDerivWithinAt (vx y t) (vxx y t x) J x := by
    have h1 : ContDiffOn ℝ 1 (fun z => dx t z y.val) J :=
      (hC2 y t ht).derivWithin (uniqueDiffOn_Icc hlu) (by norm_num)
    exact ((h1.differentiableOn one_ne_zero x hx).hasDerivWithinAt.const_mul (m y.val))
  have hAX (y : J) (t : ℝ) (ht : t ∈ Pos) (x : ℝ) (hx : x ∈ J) :
      vx y t x = -(s' x)*C t x y.val :=
    ((hX y t ht x hx).derivWithin (uniqueDiffOn_Icc hlu x hx)).symm.trans
      ((F.actualFiniteMixedAEntry_hasDerivWithinAt_of_C G hlu hNull R D L hb hρ hNoise
        (y := y.val) ht hx).derivWithin (uniqueDiffOn_Icc hlu x hx))
  have hlJ : l ∈ J := ⟨le_rfl,hlu.le⟩
  have huJ : u ∈ J := ⟨hlu.le,le_rfl⟩
  have hSlope (y : J) (t : ℝ) (ht : t ∈ Pos) : HasDerivAt (fun s => vx y s l) (βt y t) t := by
    have hh := (F.actualFiniteMixedCEntry_hasDerivAt_time G rfl hlu hNull R D L hb hρ hNoise
      ht hlJ y.property).differentiableAt.hasDerivAt.const_mul (-(s' l))
    apply hh.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hAX y s hs l hlJ
  have hUp (y : J) (t : ℝ) (ht : t ∈ Pos) : vx y t u = 0 :=
    ((hX y t ht u huJ).derivWithin (uniqueDiffOn_Icc hlu u huJ)).symm.trans
      ((F.actualFiniteMixedDensity_hasDerivWithinAt_reflecting G rfl hlu hNull R D L hb hρ hNoise
        ht y.val).derivWithin (uniqueDiffOn_Icc hlu u huJ))
  let V (y : J) (t x : ℝ) := twoWallLeftSlopeContinuation l u (v y) (fun s => vx y s l) t x
  have hEq (y : J) (t : ℝ) (_ : 0 < t) : EqOn (V y t) (v y t) J :=
    fun _ hx => twoWallLeftSlopeContinuation_eq_of_mem _ _ hx
  obtain ⟨K⟩ : Nonempty (C12JointFamilyOn (Pos ×ˢ O) V) :=
    exists_twoWallLeftSlopeContinuation_jointJets isOpen_Ioi hlu v vt vx vxx βt
      hV hVT hVX hVXX hβt hT hX hXX hSlope hUp
  have hJO : J ⊆ O := fun _ hz => ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hRead (y : J) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ J) :=
    (K.jets y).scalar_closed_readout_of_eq hlu hJO (hEq y) isOpen_Ioi (hT y) (hX y) (hXX y) ht hx
  have hPDE (y : J) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ J) :
      vt y t x = a x * vxx y t x + b x * vx y t x := by
    have ha : a x ≠ 0 := by
      rw [← A.diffusion_eq hx]
      exact (A.regular.positive x (mem_univ _)).ne'
    have hf := (F.actualFiniteMixedRelativeDensity_closed_flux G rfl hlu hNull R D L hb hρ hNoise
      ht y.val).2 hx
    change dxx t x y.val = (dt t x y.val-b x * dx t x y.val)/a x at hf
    have hh := (eq_div_iff ha).mp hf
    have hPlain : dt t x y.val = a x * dxx t x y.val + b x * dx t x y.val := by linarith only [hh]
    simp only [vt,vxx,vx,hPlain]
    ring
  have hAbs (y : J) (s : ℝ) (hs : 0 < s) : v y s l = 0 := by
    obtain ⟨w,_,hw,_,hwl,_⟩ := F.actualFiniteMixedRelativeDensity_exists_neumann
      G rfl hlu hNull R D L hb hρ hNoise hs y.val
    have he : w l = 0 := hwl
    change m y.val * d s.toNNReal l y.val = 0
    have hwl' : d s.toNNReal l y.val = w l := hw hlJ
    rw [hwl',he,mul_zero]
  refine ⟨V,hEq,K,?_,?_,?_⟩
  · intro y t ht x hx
    obtain ⟨h1,h2,h3⟩ := hRead y t ht x hx
    rw [h1,h2,h3,hPDE y t ht x hx]
  · intro y t ht
    obtain ⟨h1,h2,_⟩ := hRead y t ht l hlJ
    refine ⟨(hEq y t ht hlJ).trans (hAbs y t ht),?_,h2.trans (hAX y t ht l hlJ)⟩
    have hZero : HasDerivAt (fun s => v y s l) 0 t := by
      apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds ht] with s hs using hAbs y s hs
    exact h1.trans ((hT y t ht l hlJ).unique hZero)
  · intro y t ht
    exact (hRead y t ht u huJ).2.1.trans (hUp y t ht)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
