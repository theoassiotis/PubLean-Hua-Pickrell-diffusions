module

public import InterlacingDiffusions.Analysis.OneWallRegularC12Closure
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedKernelClosedJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedKernelJointTime

/-! The actual finite mixed scalar density admits joint backward jets
on an open start chart across its reflecting wall. Its opposite,
absorbing wall remains outside the chart. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Analysis

/-- The open physical interval enlarged by even reflection at just its
reflecting endpoint. -/
def mixedNeumannStartInterval (reflectLower : Bool) (l u : ℝ) : Set ℝ :=
  if reflectLower then Ioo (2*l-u) u else Ioo l (2*u-l)

/-- Fold a starting position into the physical interval by reflection at
just its reflecting endpoint. -/
def mixedNeumannStartArgument (reflectLower : Bool) (l u x : ℝ) : ℝ :=
  if reflectLower then lowerNeumannArgument l x else -(lowerNeumannArgument (-u) (-x))

theorem mixedNeumannStartArgument_eq_of_mem {reflectLower : Bool} {l u x : ℝ} (hx : x ∈ Icc l u) :
    mixedNeumannStartArgument reflectLower l u x = x := by
  cases reflectLower
  · simp only [mixedNeumannStartArgument,Bool.false_eq_true,ite_false,
      lowerNeumannArgument_of_le (neg_le_neg hx.2),neg_neg]
  · simp only [mixedNeumannStartArgument,ite_true,lowerNeumannArgument_of_le hx.1]

theorem mixedNeumannStartInterval_isOpen (reflectLower : Bool) (l u : ℝ) :
    IsOpen (mixedNeumannStartInterval reflectLower l u) := by
  cases reflectLower <;> exact isOpen_Ioo

theorem Ioo_subset_mixedNeumannStartInterval {reflectLower : Bool} {l u : ℝ} (hlu : l < u) :
    Ioo l u ⊆ mixedNeumannStartInterval reflectLower l u := by
  intro x hx
  rcases reflectLower
  · exact ⟨hx.1,by linarith [hx.2]⟩
  · exact ⟨by linarith [hx.1],hx.2⟩

/-- Joint scalar one-sided jets extend to a joint family on the open
chart obtained by even reflection at the designated Neumann edge. -/
def mixedNeumannEvenJointFamily {Y : Type*} [TopologicalSpace Y] (reflectLower : Bool)
    {T : Set ℝ} {l u : ℝ} (hlu : l < u)
    (v vt vx vxx : Y → ℝ → ℝ → ℝ)
    (hv : ContinuousOn (fun p : (ℝ × ℝ) × Y => v p.2 p.1.1 p.1.2)
      ((T ×ˢ Icc l u) ×ˢ univ))
    (hvt : ContinuousOn (fun p : (ℝ × ℝ) × Y => vt p.2 p.1.1 p.1.2)
      ((T ×ˢ Icc l u) ×ˢ univ))
    (hvx : ContinuousOn (fun p : (ℝ × ℝ) × Y => vx p.2 p.1.1 p.1.2)
      ((T ×ˢ Icc l u) ×ˢ univ))
    (hvxx : ContinuousOn (fun p : (ℝ × ℝ) × Y => vxx p.2 p.1.1 p.1.2)
      ((T ×ˢ Icc l u) ×ˢ univ))
    (ht : ∀ y t, t ∈ T → ∀ x ∈ Icc l u, HasDerivAt (v y · x) (vt y t x) t)
    (hx : ∀ y t, t ∈ T → ∀ x ∈ Icc l u, HasDerivWithinAt (v y t) (vx y t x) (Icc l u) x)
    (hxx : ∀ y t, t ∈ T → ∀ x ∈ Icc l u, HasDerivWithinAt (vx y t) (vxx y t x) (Icc l u) x)
    (hWall : ∀ y t, t ∈ T → vx y t (if reflectLower then l else u) = 0) :
    C12JointFamilyOn (T ×ˢ mixedNeumannStartInterval reflectLower l u)
      (fun y t x => v y t (mixedNeumannStartArgument reflectLower l u x)) := by
  cases reflectLower
  · exact upperNeumannEvenJointFamily hlu v vt vx vxx hv hvt hvx hvxx ht hx hxx hWall
  · exact lowerNeumannEvenJointFamily hlu v vt vx vxx hv hvt hvx hvxx ht hx hxx hWall

end InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

open InterlacingDiffusions.Analysis

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u wall : ℝ} {isLower : Bool}
  {E : ScalarOneWallExhaustion (Ioo l u) isLower wall}
  {A : ScalarTwoRegularExtension a b l u}
  (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
  (G : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  (hWall : wall = if isLower then l else u) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (D : ScalarRegularEndpointLimits a b (Ioo l u) wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u)) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hnoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "J" => Icc l u
local notation "Pos" => Ioi (0 : ℝ)
local notation "d" => F.actualFiniteMixedRelativeDensity G hWall hlu hNull R D L hb hρ hnoise
local notation "Q" => Pos ×ˢ (J ×ˢ J)

include G hWall hlu in
/-- Joint continuity of the actual positive-time value and time
derivative gives genuine C¹,² jets across the reflecting wall and
jointly in the original terminal parameter on the physical interval. -/
def actualFiniteMixedRelativeDensity_even_joint_jets
    (hValue : ContinuousOn (fun z : ℝ × ℝ × ℝ => d z.1.toNNReal z.2.1 z.2.2) Q)
    (hTime : ContinuousOn (fun z : ℝ × ℝ × ℝ =>
      deriv (fun s : ℝ => d s.toNNReal z.2.1 z.2.2) z.1) Q) :
    C12JointFamilyOn (Pos ×ˢ mixedNeumannStartInterval isLower l u)
      (fun y : J => fun t x => d t.toNNReal (mixedNeumannStartArgument isLower l u x) y.val) := by
  let v (y : J) (t x : ℝ) := d t.toNNReal x y.val
  let vt (y : J) (t x : ℝ) := deriv (fun s : ℝ => v y s x) t
  let vx (y : J) (t x : ℝ) := derivWithin (v y t) J x
  let vxx (y : J) (t x : ℝ) := derivWithin (vx y t) J x
  let ψ (z : (ℝ × ℝ) × J) : ℝ × ℝ × ℝ := (z.1.1,z.1.2,z.2.val)
  have hψ : Continuous ψ := continuous_fst.fst.prodMk
    (continuous_fst.snd.prodMk (continuous_subtype_val.comp continuous_snd))
  have hψm : MapsTo ψ ((Pos ×ˢ J) ×ˢ univ) Q :=
    fun z hz => ⟨hz.1.1,hz.1.2,z.2.property⟩
  have hv : ContinuousOn (fun z : (ℝ × ℝ) × J => v z.2 z.1.1 z.1.2) ((Pos ×ˢ J) ×ˢ univ) := by
    exact (hValue.comp hψ.continuousOn hψm).congr (fun _ _ => rfl)
  have hvt : ContinuousOn (fun z : (ℝ × ℝ) × J => vt z.2 z.1.1 z.1.2) ((Pos ×ˢ J) ×ˢ univ) := by
    exact (hTime.comp hψ.continuousOn hψm).congr (fun _ _ => rfl)
  obtain ⟨hx,hxx⟩ :=
    F.actualFiniteMixedRelativeDensity_closedSpatialJets_continuousOn G hWall hlu hNull R D L hb hρ hnoise
      (Subset.rfl : Pos ⊆ Pos) hTime
  have hvx : ContinuousOn (fun z : (ℝ × ℝ) × J => vx z.2 z.1.1 z.1.2) ((Pos ×ˢ J) ×ˢ univ) := by
    exact (hx.comp hψ.continuousOn hψm).congr (fun _ _ => rfl)
  have hvxx : ContinuousOn (fun z : (ℝ × ℝ) × J => vxx z.2 z.1.1 z.1.2) ((Pos ×ˢ J) ×ˢ univ) := by
    exact (hxx.comp hψ.continuousOn hψm).congr (fun _ _ => rfl)
  have hT (y : J) (t : ℝ) (ht : t ∈ Pos) (x : ℝ) (_ : x ∈ J) :
      HasDerivAt (fun s => v y s x) (vt y t x) t :=
    (F.actualFiniteMixedRelativeDensity_differentiableAt_time
      G hWall hlu hNull R D L hb hρ hnoise ht x y.val).hasDerivAt
  have hC2 (y : J) (t : ℝ) (ht : t ∈ Pos) : ContDiffOn ℝ 2 (v y t) J :=
    F.actualFiniteMixedRelativeDensity_contDiffOn_closed G hWall hlu hNull R D L hb hρ hnoise ht y.val
  have hX (y : J) (t : ℝ) (ht : t ∈ Pos) (x : ℝ) (hx' : x ∈ J) :
      HasDerivWithinAt (v y t) (vx y t x) J x :=
    ((hC2 y t ht).differentiableOn (by norm_num : (2 : WithTop ℕ∞) ≠ 0) x hx').hasDerivWithinAt
  have hXX (y : J) (t : ℝ) (ht : t ∈ Pos) (x : ℝ) (hx' : x ∈ J) :
      HasDerivWithinAt (vx y t) (vxx y t x) J x := by
    have hh : ContDiffOn ℝ 1 (vx y t) J :=
      (hC2 y t ht).derivWithin (uniqueDiffOn_Icc hlu) (by norm_num)
    exact (hh.differentiableOn one_ne_zero x hx').hasDerivWithinAt
  have hw : wall ∈ J := by
    rw [hWall]
    cases isLower <;> simp [hlu.le]
  have hW (y : J) (t : ℝ) (ht : t ∈ Pos) : vx y t wall = 0 :=
    (F.actualFiniteMixedRelativeDensity_hasDerivWithinAt_reflecting
      G hWall hlu hNull R D L hb hρ hnoise ht y.val).derivWithin (uniqueDiffOn_Icc hlu wall hw)
  exact mixedNeumannEvenJointFamily isLower hlu v vt vx vxx hv hvt hvx hvxx hT hX hXX
    (fun y t ht => by rw [← hWall]; exact hW y t ht)

include G hWall hlu in
/-- At the physical reflecting wall the actual even extension has zero
first scalar jet. -/
theorem actualFiniteMixedRelativeDensity_even_joint_jets_neumann
    (hValue : ContinuousOn (fun z : ℝ × ℝ × ℝ => d z.1.toNNReal z.2.1 z.2.2) Q)
    (hTime : ContinuousOn (fun z : ℝ × ℝ × ℝ =>
      deriv (fun s : ℝ => d s.toNNReal z.2.1 z.2.2) z.1) Q)
    (y : J) {t : ℝ} (ht : 0 < t) :
    ((F.actualFiniteMixedRelativeDensity_even_joint_jets G hWall hlu hNull R D L hb hρ hnoise
      hValue hTime).jets y).space t wall 1 = 0 := by
  let K := F.actualFiniteMixedRelativeDensity_even_joint_jets G hWall hlu hNull R D L hb hρ hnoise hValue hTime
  have hw : wall ∈ J := by
    rw [hWall]
    cases isLower <;> simp [hlu.le]
  have hW' : wall ∈ mixedNeumannStartInterval isLower l u := by
    rw [hWall]
    cases isLower
    · change l < u ∧ u < 2*u-l
      exact ⟨hlu,by linarith⟩
    · change 2*l-u < l ∧ l < u
      exact ⟨by linarith,hlu⟩
  have hK := ((K.jets y).scalar_hasDerivAt_space (show (t,wall) ∈
    Pos ×ˢ mixedNeumannStartInterval isLower l u from ⟨ht,hW'⟩)).hasDerivWithinAt (s := J)
  have hAgree (x : ℝ) (hx : x ∈ J) :
      d t.toNNReal x y.val = d t.toNNReal (mixedNeumannStartArgument isLower l u x) y.val := by
    rw [mixedNeumannStartArgument_eq_of_mem hx]
  exact ((hK.congr_of_mem hAgree hw).derivWithin (uniqueDiffOn_Icc hlu wall hw)).symm.trans
    ((F.actualFiniteMixedRelativeDensity_hasDerivWithinAt_reflecting
      G hWall hlu hNull R D L hb hρ hnoise ht y.val).derivWithin (uniqueDiffOn_Icc hlu wall hw))


include G hWall hlu in
/-- The jets of the reflected extension recover the original backward
equation on its physical part, including the reflecting wall. -/
theorem actualFiniteMixedRelativeDensity_even_joint_jets_backward
    (hValue : ContinuousOn (fun z : ℝ × ℝ × ℝ => d z.1.toNNReal z.2.1 z.2.2) Q)
    (hTime : ContinuousOn (fun z : ℝ × ℝ × ℝ =>
      deriv (fun s : ℝ => d s.toNNReal z.2.1 z.2.2) z.1) Q)
    (y : J) {t x : ℝ} (ht : 0 < t) (hx : x ∈ J)
    (hx' : x ∈ mixedNeumannStartInterval isLower l u) :
    let K := F.actualFiniteMixedRelativeDensity_even_joint_jets
      G hWall hlu hNull R D L hb hρ hnoise hValue hTime
    (K.jets y).time t x =
      a x * (K.jets y).hessian t x 1 1 + b x * (K.jets y).space t x 1 := by
  let M := mixedNeumannStartInterval isLower l u
  let K := F.actualFiniteMixedRelativeDensity_even_joint_jets G hWall hlu hNull R D L hb hρ hnoise hValue hTime
  let E (t x : ℝ) := d t.toNNReal (mixedNeumannStartArgument isLower l u x) y.val
  let Kx (z : ℝ) := (K.jets y).space t z 1
  obtain ⟨v,hv,hMatch,_,_,hBack⟩ :=
    F.actualFiniteMixedRelativeDensity_exists_neumann G hWall hlu hNull R D L hb hρ hnoise ht y.val
  have hJO : J ⊆ Ioo (l-1) (u+1) := fun _ hz => ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hV (z : ℝ) (hz : z ∈ J) : E t z = v z :=
    (congrArg (fun q => d t.toNNReal q y.val) (mixedNeumannStartArgument_eq_of_mem hz)).trans (hMatch hz)
  have hDx (z : ℝ) (hz : z ∈ J) (hzM : z ∈ M) : Kx z = deriv v z := by
    have hE := ((K.jets y).scalar_hasDerivAt_space (show (t,z) ∈ Pos ×ˢ M from ⟨ht,hzM⟩)).hasDerivWithinAt (s := J)
    have hVx := (hv.contDiffAt (isOpen_Ioo.mem_nhds (hJO hz))).differentiableAt
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
    exact ((hE.congr_of_mem (fun z' hz' => (hV z' hz').symm) hz).derivWithin
      (uniqueDiffOn_Icc hlu z hz)).symm.trans
      (hVx.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlu z hz))
  have hDxx : (K.jets y).hessian t x 1 1 = deriv (deriv v) x := by
    have hm : (t,x) ∈ Pos ×ˢ M := ⟨ht,hx'⟩
    have hEval : HasDerivWithinAt Kx ((K.jets y).hessian t x 1 1) J x := by
      have h := ((K.jets y).hasFDerivAt_hessian t x hm).hasDerivAt.clm_apply
        (hasDerivAt_const x (1 : ℝ))
      simpa only [map_zero,add_zero] using h.hasDerivWithinAt (s := J)
    have hNear : M ∈ 𝓝[J] x :=
      nhdsWithin_le_nhds ((mixedNeumannStartInterval_isOpen isLower l u).mem_nhds hx')
    have hEq : deriv v =ᶠ[𝓝[J] x] Kx := by
      filter_upwards [self_mem_nhdsWithin (s := J),hNear] with z hz hz'
      exact (hDx z hz hz').symm
    have hv₁ := hv.deriv_of_isOpen (m := 1) isOpen_Ioo (by norm_num)
    have hVxx := (hv₁.contDiffAt (isOpen_Ioo.mem_nhds (hJO hx))).differentiableAt one_ne_zero
    exact ((hEval.congr_of_eventuallyEq hEq (hDx x hx hx').symm).derivWithin
      (uniqueDiffOn_Icc hlu x hx)).symm.trans
      (hVxx.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlu x hx))
  have hTe : HasDerivAt (fun s => d s.toNNReal x y.val) ((K.jets y).time t x) t := by
    have h := (K.jets y).hasDerivAt_time t x (show (t,x) ∈ Pos ×ˢ M from ⟨ht,hx'⟩)
    simpa only [mixedNeumannStartArgument_eq_of_mem hx] using h
  change (K.jets y).time t x = _
  rw [hTe.unique (hBack x hx),hDxx,show (K.jets y).space t x 1 = deriv v x from hDx x hx hx']
  rfl

include G hWall hlu in
/-- Unconditional joint C¹,² jets of the original density after even
reflection at its physical reflecting edge. -/
def actualFiniteMixedRelativeDensity_even_jets :
    C12JointFamilyOn (Pos ×ˢ mixedNeumannStartInterval isLower l u)
      (fun y : J => fun t x => d t.toNNReal (mixedNeumannStartArgument isLower l u x) y.val) :=
  let h := F.actualFiniteMixedRelativeDensity_value_timeJets_continuousOn
    G hWall hlu hNull R D L hb hρ hnoise
  F.actualFiniteMixedRelativeDensity_even_joint_jets G hWall hlu hNull R D L hb hρ hnoise h.1 h.2.1

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
