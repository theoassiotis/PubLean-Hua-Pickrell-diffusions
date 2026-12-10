module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedLifetimeLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryMixedEstimates

/-! The resolvent of the actual finite mixed killed transition
agrees with the mixed Poisson solution on the physical compact interval. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology BoundedContinuousFunction
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

private theorem compact_mem_live_or_eq_absorbing {l u wall x : ℝ} {reflectLower : Bool}
    (hWall : wall = if reflectLower then l else u) (hx : x ∈ Icc l u) :
    x ∈ insert wall (Ioo l u) ∨ x = (if reflectLower then u else l) := by
  rcases lt_or_eq_of_le hx.1 with hl | rfl
  · rcases lt_or_eq_of_le hx.2 with hu | rfl
    · exact Or.inl (mem_insert_of_mem _ ⟨hl,hu⟩)
    · cases reflectLower <;> simp [hWall]
  · cases reflectLower <;> simp [hWall]

private theorem compact_absorbing_notMem_live {l u wall : ℝ} {reflectLower : Bool}
    (hlu : l < u) (hWall : wall = if reflectLower then l else u) :
    (if reflectLower then u else l) ∉ insert wall (Ioo l u) := by
  cases reflectLower
  · simpa [hWall] using hlu.ne
  · simpa [hWall] using hlu.ne.symm

namespace ScalarCompactReflectedScaleFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {A l x u C c : ℝ}
  (F : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x u C c)

private theorem mixedDiscountOccupation_mean_eq_laplace
    (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I)
    (reflectLower : Bool) {rate : ℝ} (hRate : 0 < rate) (g : ℝ →ᵇ ℝ) :
    (∫ ω, F.mixedDiscountOccupation reflectLower rate g ω ∂P) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-rate*t) *
        (∫ y, g y ∂P.map (F.mixedPath reflectLower t.toNNReal)) := by
  let s := scalarScalePrimitive a b c 1
  have hI : Icc l u ⊆ I := (Icc_subset_Icc hAl.le huC.le).trans hseg
  have hs : s l < s u := R.scalePrimitive_strictMonoOn hc
    (by norm_num : (0 : ℝ) < 1) (hI ⟨le_rfl,hlu.le⟩) (hI ⟨hlu.le,le_rfl⟩) hlu
  obtain ⟨X,hXm,hX⟩ := F.exists_mixedPath_measurable_version hs reflectLower
  have hReg := F.mixedPath_regular R hc hAl hlu huC hseg reflectLower
  have hXc : ∀ᵐ ω ∂P, Continuous (X · ω) := by
    filter_upwards [hX,hReg] with ω hx hω
    rw [show (X · ω) = (F.mixedPath reflectLower · ω) from funext hx]
    exact hω.1
  obtain ⟨Y,_,hYm,hY⟩ := LinearTraceOccupation.exists_joint_measurable_continuous_modification X hXm hXc
  have hAgree : ∀ᵐ ω ∂P, ∀ t, Y t ω = F.mixedPath reflectLower t ω := by
    filter_upwards [hX,hY] with ω hx hy t
    exact (hy t).trans (hx t)
  let ρ := scalarResolventTimeMeasure rate
  let _ : IsFiniteMeasure ρ := scalarResolventTimeMeasure_isFinite hRate
  let Z (p : ℝ × Ω) := g (Y p.1.toNNReal p.2)
  have hYm' : Measurable (fun p : ℝ × Ω => Y p.1.toNNReal p.2) :=
    hYm.measurable.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hI : Integrable Z (ρ.prod P) :=
    (integrable_const ‖g‖).mono' (g.continuous.measurable.comp hYm').aestronglyMeasurable
      (Eventually.of_forall fun p => g.norm_coe_le_norm (Y p.1.toNNReal p.2))
  have hEval (t : ℝ) :
      (∫ ω, Z (t,ω) ∂P) = ∫ y, g y ∂P.map (F.mixedPath reflectLower t.toNNReal) := by
    rw [← Measure.map_congr (hAgree.mono fun ω hω => hω t.toNNReal)]
    exact (integral_map (hYm'.comp measurable_prodMk_left).aemeasurable
      g.continuous.measurable.aestronglyMeasurable).symm
  calc
    _ = ∫ ω, ∫ t, Z (t,ω) ∂ρ ∂P := by
      apply integral_congr_ae
      filter_upwards [hAgree] with ω hω
      rw [mixedDiscountOccupation,scalarDiscountOccupation,integral_scalarResolventTimeMeasure]
      simp only [le_top,ite_true,Z,hω]
    _ = ∫ t, ∫ ω, Z (t,ω) ∂P ∂ρ :=
      (integral_prod_symm Z hI).symm.trans (integral_prod Z hI)
    _ = _ := by
      rw [integral_scalarResolventTimeMeasure]
      simp_rw [hEval]

end ScalarCompactReflectedScaleFamily

end InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

open Analysis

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

local notation "N" => F.realTimeKernel hNull R D L hb hρ hnoise

include G hWall hlu in
/-- The actual mixed killed resolvent agrees on the closed physical
interval with a smooth Poisson representative having the reflecting
Neumann condition and the absorbing zero value. -/
theorem mixed_realTimeKernel_resolvent_exists_poisson {rate : ℝ} (hRate : 0 < rate)
    (g : ℝ →ᵇ ℝ) (hg : g (if isLower then u else l) = 0) :
    ∃ v : ℝ → ℝ, ContDiffOn ℝ 2 v (Ioo (l-1) (u+1)) ∧
      (∀ x ∈ Icc l u, (∫ t in Ioi (0 : ℝ), Real.exp (-rate*t) *
        (∫ y, g y ∂N t.toNNReal x)) = v x) ∧
      HasDerivAt v 0 wall ∧ v (if isLower then u else l) = 0 ∧
      (∀ x ∈ Icc l u, rate * v x - scalarDiffusionGenerator a b v x = g x) := by
  have hAl : l-1 < l := by linarith
  have huC : u < u+1 := by linarith
  have hI : Icc l u ⊆ Ioo (l-1) (u+1) := fun _ h =>
    ⟨hAl.trans_le h.1,h.2.trans_lt huC⟩
  obtain ⟨v,hv,hEq,hRef,hAbs⟩ := A.regular.exists_compact_mixed_poisson_oriented
    hAl hlu huC (subset_univ _) hRate g g.continuous.continuousOn isLower
  have hAbsV : v (if isLower then u else l) = 0 := by rw [hAbs,hg,zero_div]
  have hw : wall ∈ Icc l u := by
    rw [hWall]
    cases isLower <;> simp [hlu.le]
  have hAt := hv.contDiffAt (isOpen_Ioo.mem_nhds (hI hw))
  have hDv := (hAt.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasDerivAt
  rw [hWall,hRef] at hDv
  have hSource (x : ℝ) (hx : x ∈ Icc l u) :
      rate * v x - scalarDiffusionGenerator a b v x = g x := by
    simpa only [scalarDiffusionGenerator,A.diffusion_eq hx,A.drift_eq hx] using hEq x hx
  refine ⟨v,hv,?_,hWall.symm ▸ hDv,hAbsV,hSource⟩
  intro x hx
  by_cases hlive : x ∈ insert wall (Ioo l u)
  · let xc : Icc l u := ⟨x,hx⟩
    let Z := G.reflected xc
    let xw : ↥(insert wall (Ioo l u)) := ⟨x,hlive⟩
    let X := F.actual xw
    have hResolvent := Z.mixedDiscountOccupation_eq_poisson_of_zero
      A.regular (mem_univ _) hAl hlu huC (subset_univ _) hx isLower hRate
      v g hv g.continuous.continuousOn hEq hRef hAbsV hg
    have hMean := Z.mixedDiscountOccupation_mean_eq_laplace A.regular (mem_univ _)
      hAl hlu huC (subset_univ _) isLower hRate g
    have hAction (t : ℝ≥0) :
        (∫ y, g y ∂ N t x) = ∫ y, g y ∂P.map (Z.mixedPath isLower t) := by
      have hK : N t x = F.law xw t :=
        F.realStartKernel_apply_of_mem hNull R D L hb hρ hnoise (x,t) hlive
      rw [hK,show F.law xw t = (P.map (Z.mixedPath isLower t)).restrict
          (insert wall (Ioo l u)) from
        (X.map_finiteMixedPath_restrict_eq_lifetimeLaw A Z hWall hlu
          (fun J _ hJ => hNull J hJ) t).symm]
      rw [← integral_indicator (isOpen_Ioo.measurableSet.insert wall)]
      apply integral_congr_ae
      have hz := Z.mixedPath_aemeasurable_of_regular A.regular (mem_univ _) hlu
        (mem_univ _) (mem_univ _) isLower t
      have hRange : ∀ᵐ y ∂P.map (Z.mixedPath isLower t), y ∈ Icc l u :=
        (ae_map_iff hz measurableSet_Icc).mpr
          ((Z.mixedPath_regular A.regular (mem_univ _) hAl hlu huC
            (subset_univ _) isLower).mono fun _ h => h.2 t)
      filter_upwards [hRange] with y hy
      rcases compact_mem_live_or_eq_absorbing hWall hy with hh | rfl
      · exact indicator_of_mem hh g
      · rw [indicator_of_notMem (compact_absorbing_notMem_live hlu hWall),hg]
    change (∫ t in Ioi (0 : ℝ), Real.exp (-rate*t) * (∫ y, g y ∂N t.toNNReal x)) = v x
    simp_rw [hAction]
    exact hMean.symm.trans hResolvent.2
  · have hxE := (compact_mem_live_or_eq_absorbing hWall hx).resolve_left hlive
    have hK (t : ℝ≥0) : N t x = 0 :=
      F.realStartKernel_apply_of_notMem hNull R D L hb hρ hnoise (x,t) hlive
    change (∫ t in Ioi (0 : ℝ), Real.exp (-rate*t) * (∫ y, g y ∂N t.toNNReal x)) = v x
    rw [show v x = 0 from hxE ▸ hAbsV]
    simp only [hK,integral_zero_measure,mul_zero,integral_zero]

include G hWall hlu in
/-- A bounded continuous test vanishing at the absorbing endpoint yields
an actual mixed killed resolvent continuous on the closed physical interval. -/
theorem mixed_realTimeKernel_resolvent_continuousOn {rate : ℝ} (hRate : 0 < rate)
    (g : ℝ →ᵇ ℝ) (hg : g (if isLower then u else l) = 0) :
    ContinuousOn (fun x => ∫ t in Ioi (0 : ℝ), Real.exp (-rate*t) *
      (∫ y, g y ∂N t.toNNReal x)) (Icc l u) := by
  obtain ⟨v,hv,hEq,_,_,_⟩ :=
    F.mixed_realTimeKernel_resolvent_exists_poisson G hWall hlu hNull R D L hb hρ hnoise hRate g hg
  refine (hv.continuousOn.mono ?_).congr hEq
  exact fun _ hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
