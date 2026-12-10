module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedCEntryJointJetsTime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedJointEvenJets

/-! The actual mixed C entry has joint backward jets on the compact
physical interval and an open continuation at the reflecting dual
endpoint, as needed for the stopped test of Proposition 5.7. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology Interval
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

private theorem continuousOn_neg_weighted_moving_intervalIntegral {T : Set ℝ} {l u w : ℝ}
    (hlu : l ≤ u) (hw : w ∈ Icc l u) {m : ℝ → ℝ} (hm : ContinuousOn m (Icc l u))
    {v : ℝ → ℝ → ℝ → ℝ}
    (hv : ContinuousOn (fun p : ℝ × ℝ × ℝ => v p.1 p.2.1 p.2.2)
      (T ×ˢ (Icc l u ×ˢ Icc l u))) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => -m p.2.2 * ∫ z in w..p.2.1, m z * v p.1 z p.2.2)
      (T ×ˢ (Icc l u ×ˢ Icc l u)) := by
  let J₀ := Icc l u
  let Q₀ := T ×ˢ (J₀ ×ˢ J₀)
  let φ (p : (ℝ × ℝ × ℝ) × ℝ) : ℝ × ℝ × ℝ := (p.1.1,p.2,p.1.2.2)
  have hφ : Continuous φ := continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd.snd)
  have hMap : MapsTo φ (Q₀ ×ˢ J₀) Q₀ := fun _ hp => ⟨hp.1.1,hp.2,hp.1.2.2⟩
  have hInt : ContinuousOn (uncurry (fun (p : ℝ × ℝ × ℝ) (z : ℝ) =>
      m z * v p.1 z p.2.2)) (Q₀ ×ˢ J₀) :=
    (hm.comp continuous_snd.continuousOn (fun _ hp => hp.2)).mul (hv.comp hφ.continuousOn hMap)
  exact (hm.neg.comp continuous_snd.snd.continuousOn (fun _ hp => hp.2.2)).mul
    (continuousOn_intervalIntegral_param hlu hInt continuousOn_const
      continuous_snd.fst.continuousOn (fun _ _ => hw) (fun _ hp => hp.2.1))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion (Ioo l u) isLower wall}
  {A : ScalarTwoRegularExtension a b l u}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  (hWall : wall = if isLower then l else u) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (D : ScalarRegularEndpointLimits a b (Ioo l u) wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u)) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "mid" => (l+u)/2
local notation "J" => Icc l u
local notation "Pos" => Ioi (0 : ℝ)
local notation "Q" => Pos ×ˢ (J ×ˢ J)
local notation "m" => scalarSpeedDensity a b mid 1
local notation "d" => F.actualFiniteMixedRelativeDensity G hWall hlu hNull R D L hb hρ hNoise
local notation "C" => F.actualFiniteMixedCEntry G hWall hlu hNull R D L hb hρ hNoise
local notation "Ct" => fun (t x y : ℝ) => deriv (fun s : ℝ => C s x y) t
local notation "Cx" => fun (t x y : ℝ) => derivWithin (fun z : ℝ => C t z y) J x
local notation "Cxx" => fun (t x y : ℝ) => derivWithin (fun z : ℝ => Cx t z y) J x

include G hWall hlu in
/-- The actual mixed C time derivative is jointly continuous through
both physical coordinates at positive time. -/
theorem actualFiniteMixedCEntry_time_continuousOn :
    ContinuousOn (fun z : ℝ × ℝ × ℝ => Ct z.1 z.2.1 z.2.2) Q := by
  let ptt (t x y : ℝ) :=
    deriv (fun s : ℝ => deriv (fun r : ℝ => d r.toNNReal x y) s) t
  have hw : wall ∈ J := by rw [hWall]; cases isLower <;> simp [hlu.le]
  have hcJ : mid ∈ J := ⟨by linarith,by linarith⟩
  have hm : ContinuousOn m J :=
    ((A.regular.speedDensity_continuousOn (mem_univ mid) one_pos).mono (subset_univ J)).congr
      (fun z hz => by simp only [scalarSpeedDensity,A.diffusion_eq hz,A.scaleDensity_eq hcJ hz])
  have hPtt : ContinuousOn (fun z : ℝ × ℝ × ℝ => ptt z.1 z.2.1 z.2.2) Q :=
    (F.actualFiniteMixedRelativeDensity_value_timeJets_continuousOn
      G hWall hlu hNull R D L hb hρ hNoise).2.2
  have hI := continuousOn_neg_weighted_moving_intervalIntegral hlu.le hw hm hPtt
  refine hI.congr ?_
  intro z hz
  exact (F.actualFiniteMixedCEntry_hasDerivAt_time
    G hWall hlu hNull R D L hb hρ hNoise hz.1 hz.2.1 hz.2.2).deriv

include G hWall hlu in
/-- The ordinary time and within-interval spatial jets satisfy the
literal dual backward equation on the closed physical interval. -/
theorem actualFiniteMixedCEntry_time_eq_dual_generator {t x y : ℝ}
    (ht : 0 < t) (hx : x ∈ J) (hy : y ∈ J) :
    Ct t x y = a x * Cxx t x y + A.dualDrift x * Cx t x y := by
  have h := F.actualFiniteMixedCEntry_closed_backward G hWall hlu hNull R D L hb hρ hNoise ht hx hy
  have hUnique := uniqueDiffOn_Icc hlu x hx
  have hx₁ := (F.actualFiniteMixedCEntry_hasDerivWithinAt G hWall hlu hNull R D L hb hρ hNoise
    (y := y) ht hx).derivWithin hUnique
  have hx₂ := h.1.derivWithin hUnique
  change deriv (fun s : ℝ => C s x y) t =
    a x * derivWithin (derivWithin (fun z : ℝ => C t z y) J) J x +
      A.dualDrift x * derivWithin (fun z : ℝ => C t z y) J x
  rw [hx₂,hx₁]
  exact h.2.deriv

include G hWall hlu in
/-- The physical second spatial derivative of C is continuous jointly
up to both walls, by the actual dual backward equation. -/
theorem actualFiniteMixedCEntry_second_space_continuousOn :
    ContinuousOn (fun z : ℝ × ℝ × ℝ => Cxx z.1 z.2.1 z.2.2) Q := by
  let v (z : ℝ × ℝ × ℝ) := Ct z.1 z.2.1 z.2.2
  let w (z : ℝ × ℝ × ℝ) := Cx z.1 z.2.1 z.2.2
  have hV : ContinuousOn v Q :=
    F.actualFiniteMixedCEntry_time_continuousOn G hWall hlu hNull R D L hb hρ hNoise
  have hW : ContinuousOn w Q :=
    (F.actualFiniteMixedCEntry_value_space_continuousOn G hWall hlu hNull R D L hb hρ hNoise).2
  have hA : ContinuousOn a J :=
    (A.regular.diffusion.continuousOn.mono (subset_univ J)).congr (fun _ hz => (A.diffusion_eq hz).symm)
  have hB : ContinuousOn A.dualDrift J := A.regular.dual.drift.mono (subset_univ J)
  have hMap : MapsTo (fun z : ℝ × ℝ × ℝ => z.2.1) Q J := fun _ hz => hz.2.1
  have hDen (z : ℝ × ℝ × ℝ) (hz : z ∈ Q) : a z.2.1 ≠ 0 := by
    rw [← A.diffusion_eq (hMap hz)]
    exact (A.regular.positive z.2.1 (mem_univ _)).ne'
  have hv := hV.sub ((hB.comp continuous_snd.fst.continuousOn hMap).mul hW)
  refine (hv.div (hA.comp continuous_snd.fst.continuousOn hMap) hDen).congr ?_
  intro z hz
  have hEq := F.actualFiniteMixedCEntry_time_eq_dual_generator G hWall hlu hNull R D L hb hρ hNoise
    hz.1 hz.2.1 hz.2.2
  change Cxx z.1 z.2.1 z.2.2 = (Ct z.1 z.2.1 z.2.2 - A.dualDrift z.2.1 * Cx z.1 z.2.1 z.2.2) / a z.2.1
  rw [hEq]
  field_simp [hDen z hz]
  ring

include G hWall hlu in
/-- The C entry continued evenly at its reflecting dual wall has
genuine joint C¹,² jets with terminal parameter in the physical
closed interval. -/
def actualFiniteMixedCEntry_even_jets :
    C12JointFamilyOn (Pos ×ˢ mixedNeumannStartInterval (!isLower) l u)
      (fun y : J => fun t x => C t (mixedNeumannStartArgument (!isLower) l u x) y.val) := by
  let Dom := (Pos ×ˢ J) ×ˢ (univ : Set J)
  let e (z : (ℝ × ℝ) × J) : ℝ × ℝ × ℝ := (z.1.1,z.1.2,z.2.val)
  let v (y : J) (t x : ℝ) := C t x y.val
  let vt (y : J) (t x : ℝ) := Ct t x y.val
  let vx (y : J) (t x : ℝ) := Cx t x y.val
  let vxx (y : J) (t x : ℝ) := Cxx t x y.val
  have he : Continuous e := continuous_fst.fst.prodMk
    (continuous_fst.snd.prodMk (continuous_subtype_val.comp continuous_snd))
  have hMap : MapsTo e Dom Q := fun z hz => ⟨hz.1.1,hz.1.2,z.2.property⟩
  obtain ⟨hVal,hCx⟩ := F.actualFiniteMixedCEntry_value_space_continuousOn G hWall hlu hNull R D L hb hρ hNoise
  have hCt := F.actualFiniteMixedCEntry_time_continuousOn G hWall hlu hNull R D L hb hρ hNoise
  have hCxx := F.actualFiniteMixedCEntry_second_space_continuousOn G hWall hlu hNull R D L hb hρ hNoise
  have hv : ContinuousOn (fun z : (ℝ × ℝ) × J => v z.2 z.1.1 z.1.2) Dom :=
    (hVal.comp he.continuousOn hMap).congr (fun _ _ => rfl)
  have hvt : ContinuousOn (fun z : (ℝ × ℝ) × J => vt z.2 z.1.1 z.1.2) Dom :=
    (hCt.comp he.continuousOn hMap).congr (fun _ _ => rfl)
  have hvx : ContinuousOn (fun z : (ℝ × ℝ) × J => vx z.2 z.1.1 z.1.2) Dom :=
    (hCx.comp he.continuousOn hMap).congr (fun _ _ => rfl)
  have hvxx : ContinuousOn (fun z : (ℝ × ℝ) × J => vxx z.2 z.1.1 z.1.2) Dom :=
    (hCxx.comp he.continuousOn hMap).congr (fun _ _ => rfl)
  have hT (y : J) (t : ℝ) (ht : t ∈ Pos) (x : ℝ) (hx : x ∈ J) :
      HasDerivAt (fun s => v y s x) (vt y t x) t :=
    (F.actualFiniteMixedCEntry_hasDerivAt_time G hWall hlu hNull R D L hb hρ hNoise
      ht hx y.property).differentiableAt.hasDerivAt
  have hX (y : J) (t : ℝ) (ht : t ∈ Pos) (x : ℝ) (hx : x ∈ J) :
      HasDerivWithinAt (v y t) (vx y t x) J x :=
    (F.actualFiniteMixedCEntry_hasDerivWithinAt G hWall hlu hNull R D L hb hρ hNoise
      (y := y.val) ht hx).differentiableWithinAt.hasDerivWithinAt
  have hXX (y : J) (t : ℝ) (ht : t ∈ Pos) (x : ℝ) (hx : x ∈ J) :
      HasDerivWithinAt (vx y t) (vxx y t x) J x :=
    (F.actualFiniteMixedCEntry_closed_backward G hWall hlu hNull R D L hb hρ hNoise
      ht hx y.property).1.differentiableWithinAt.hasDerivWithinAt
  have hW (y : J) (t : ℝ) (ht : t ∈ Pos) : vx y t (if !isLower then l else u) = 0 := by
    let w := if isLower then u else l
    have hw : w ∈ J := by cases isLower <;> simp [w,hlu.le]
    have heq : (if !isLower then l else u) = w := by cases isLower <;> rfl
    rw [heq]
    exact (F.actualFiniteMixedCEntry_hasDerivWithinAt_primal_absorbing G hWall hlu hNull R D L hb hρ hNoise
      (y := y.val) ht).derivWithin (uniqueDiffOn_Icc hlu w hw)
  exact mixedNeumannEvenJointFamily (!isLower) hlu v vt vx vxx hv hvt hvx hvxx hT hX hXX hW


include G hWall hlu in
/-- On the physical part of the open chart, the even C continuation
recovers the canonical time derivative and both within-interval
spatial derivatives. -/
theorem actualFiniteMixedCEntry_even_jets_physical_eq
    (y : J) {t x : ℝ} (ht : 0 < t) (hx : x ∈ J)
    (hx' : x ∈ mixedNeumannStartInterval (!isLower) l u) :
    let K := F.actualFiniteMixedCEntry_even_jets G hWall hlu hNull R D L hb hρ hNoise
    (K.jets y).time t x = Ct t x y.val ∧
      (K.jets y).space t x 1 = Cx t x y.val ∧
      (K.jets y).hessian t x 1 1 = Cxx t x y.val := by
  let M := mixedNeumannStartInterval (!isLower) l u
  let K := F.actualFiniteMixedCEntry_even_jets G hWall hlu hNull R D L hb hρ hNoise
  let V (t x : ℝ) := C t (mixedNeumannStartArgument (!isLower) l u x) y.val
  let Kx (z : ℝ) := (K.jets y).space t z 1
  have hV (t' z : ℝ) (hz : z ∈ J) : C t' z y.val = V t' z := by
    simp only [V,mixedNeumannStartArgument_eq_of_mem hz]
  have ht' : (t,x) ∈ Pos ×ˢ M := ⟨ht,hx'⟩
  have hT : (K.jets y).time t x = Ct t x y.val := by
    have he : HasDerivAt (fun s : ℝ => C s x y.val) ((K.jets y).time t x) t := by
      have hh : HasDerivAt (fun s : ℝ => V s x) ((K.jets y).time t x) t :=
        (K.jets y).hasDerivAt_time t x ht'
      exact hh.congr_of_eventuallyEq (Eventually.of_forall fun s => hV s x hx)
    exact he.deriv.symm
  have hDx (z : ℝ) (hz : z ∈ J) (hzM : z ∈ M) : Kx z = Cx t z y.val := by
    have he : HasDerivWithinAt (V t) (Kx z) J z :=
      ((K.jets y).scalar_hasDerivAt_space (show (t,z) ∈ Pos ×ˢ M from ⟨ht,hzM⟩)).hasDerivWithinAt
    exact ((he.congr_of_mem (hV t) hz).derivWithin (uniqueDiffOn_Icc hlu z hz)).symm
  have hDxx : (K.jets y).hessian t x 1 1 = Cxx t x y.val := by
    have he : HasDerivWithinAt Kx ((K.jets y).hessian t x 1 1) J x := by
      have hh := ((K.jets y).hasFDerivAt_hessian t x ht').hasDerivAt.clm_apply
        (hasDerivAt_const x (1 : ℝ))
      simpa only [map_zero,add_zero] using hh.hasDerivWithinAt (s := J)
    have hNear : M ∈ 𝓝[J] x :=
      nhdsWithin_le_nhds ((mixedNeumannStartInterval_isOpen (!isLower) l u).mem_nhds hx')
    have hEq : (fun z : ℝ => Cx t z y.val) =ᶠ[𝓝[J] x] Kx := by
      filter_upwards [self_mem_nhdsWithin (s := J),hNear] with z hz hm
      exact (hDx z hz hm).symm
    have hh := he.congr_of_eventuallyEq hEq (hDx x hx hx').symm
    exact (hh.derivWithin (uniqueDiffOn_Icc hlu x hx)).symm
  exact ⟨hT,hDx x hx hx',hDxx⟩

include G hWall hlu in
/-- The open C jet satisfies the original dual backward equation on
the physical part of its start chart, including the reflecting dual wall. -/
theorem actualFiniteMixedCEntry_even_jets_dual_backward
    (y : J) {t x : ℝ} (ht : 0 < t) (hx : x ∈ J)
    (hx' : x ∈ mixedNeumannStartInterval (!isLower) l u) :
    let K := F.actualFiniteMixedCEntry_even_jets G hWall hlu hNull R D L hb hρ hNoise
    (K.jets y).time t x = a x * (K.jets y).hessian t x 1 1 +
      A.dualDrift x * (K.jets y).space t x 1 := by
  obtain ⟨hT,hX,hXX⟩ := F.actualFiniteMixedCEntry_even_jets_physical_eq
    G hWall hlu hNull R D L hb hρ hNoise y ht hx hx'
  dsimp only
  rw [hT,hX,hXX]
  exact F.actualFiniteMixedCEntry_time_eq_dual_generator
    G hWall hlu hNull R D L hb hρ hNoise ht hx y.property

include G hWall hlu in
/-- The even C continuation has zero spatial jet at the reflecting
dual wall, which is the primal absorbing endpoint. -/
theorem actualFiniteMixedCEntry_even_jets_neumann (y : J) {t : ℝ} (ht : 0 < t) :
    let K := F.actualFiniteMixedCEntry_even_jets G hWall hlu hNull R D L hb hρ hNoise
    (K.jets y).space t (if isLower then u else l) 1 = 0 := by
  let w := if isLower then u else l
  have hw : w ∈ J := by cases isLower <;> simp [w,hlu.le]
  have hw' : w ∈ mixedNeumannStartInterval (!isLower) l u := by
    cases isLower
    · change 2*l-u < l ∧ l < u
      exact ⟨by linarith,hlu⟩
    · change l < u ∧ u < 2*u-l
      exact ⟨hlu,by linarith⟩
  have hX := (F.actualFiniteMixedCEntry_even_jets_physical_eq
    G hWall hlu hNull R D L hb hρ hNoise y ht hw hw').2.1
  dsimp only
  rw [hX]
  exact (F.actualFiniteMixedCEntry_hasDerivWithinAt_primal_absorbing G hWall hlu hNull R D L hb hρ hNoise
    (y := y.val) ht).derivWithin (uniqueDiffOn_Icc hlu w hw)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
