module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomLowerPrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointStages
public import InterlacingDiffusions.Stochastic.RegulatorAdaptedCompactPrefix

/-! The actual autonomous lower row for the finite mixed random-start
system. The fixed-wall continuation supplies a continuous path up to
the absorbing contact, with the left regulator kept literally. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage

namespace InterlacingDiffusions.Stochastic.EqualFiniteMixedRandomStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {𝒢 : Filtration ℝ≥0 mΩ} {hYBa : ∀ i, StronglyAdapted 𝒢 (YB i)}
  {hindY : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (𝒢 s) P}
  {a b d : ℝ → ℝ} {l u : ℝ} {y : Ω → Fin (n+1) → ℝ}

local notation "σ" => (fun z => Real.sqrt (2*a z))

/-- Fixed compact equations for the original dual coefficients on the
lower filtration, at every deterministic time cap. -/
abbrev LowerFamily (P : Measure Ω) [IsProbabilityMeasure P]
    (YB : Fin (n+1) → ℝ≥0 → Ω → ℝ) (hYB : ∀ i, IsBrownianReal (YB i) P)
    (𝒢 : Filtration ℝ≥0 mΩ) (hYBa : ∀ i, StronglyAdapted 𝒢 (YB i))
    (hindY : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (𝒢 s) P)
    (a d : ℝ → ℝ) (l u : ℝ) (y : Ω → Fin (n+1) → ℝ) :=
  ∀ j : ℕ, ∀ i : Fin (n+1), RandomFixedWallPrefix P (YB i) (hYB i) 𝒢
    (hYBa i) (hindY i) (fun z => Real.sqrt (2*a z)) d l u (scalarInteriorHorizon j) (fun ω => y ω i)

theorem exists_compact_noise_lipschitz (A : ScalarTwoRegularExtension a b l u) :
    ∃ Lσ : ℝ≥0, LipschitzOnWith Lσ σ (Icc l u) := by
  let g (z : ℝ) := Real.sqrt (2*A.diffusion z)
  have hg : ContDiffOn ℝ 1 g univ :=
    (contDiffOn_const.mul A.regular.diffusion).sqrt (fun z hz =>
      (mul_pos (by norm_num) (A.regular.positive z hz)).ne')
  have hgc := (hg.continuousOn_deriv_of_isOpen isOpen_univ le_rfl).mono
    (subset_univ (Icc l u))
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  have hLip : LipschitzOnWith C.toNNReal g (Icc l u) :=
    Convex.lipschitzOnWith_of_nnnorm_deriv_le
      (fun z _ => (hg.differentiableOn_one z (mem_univ _)).differentiableAt univ_mem)
      (fun z hz => NNReal.coe_le_coe.mp ((hC z hz).trans (Real.le_coe_toNNReal C)))
      (convex_Icc l u)
  have heq : EqOn g σ (Icc l u) := fun _ hz =>
    congrArg (fun z => Real.sqrt (2*z)) (A.diffusion_eq hz)
  refine ⟨C.toNNReal,fun z hz w hw => ?_⟩
  rw [← heq hz,← heq hw]
  exact hLip hz hw

theorem dual_lipschitzOn_Icc (A : ScalarTwoRegularExtension a b l u) (hlu : l < u)
    (L : ℝ≥0) (hD : LipschitzOnWith L A.dualDrift (Ioo l u)) :
    LipschitzOnWith L A.dualDrift (Icc l u) := by
  rw [← closure_Ioo hlu.ne]
  exact hD.closure (A.regular.dual.drift.mono (subset_univ _))

/-- The random initial lower equations on the lower Brownian basis. -/
theorem exists_lowerFamily (A : ScalarTwoRegularExtension a b l u)
    (hlu : l < u) (L : ℝ≥0) (hD : LipschitzOnWith L A.dualDrift (Ioo l u))
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[𝒢 0] N)
    (hyM : Measurable[𝒢 0] y) (hy : ∀ ω i, y ω i ∈ Icc l u) :
    Nonempty (LowerFamily P YB hYB 𝒢 hYBa hindY a A.dualDrift l u y) := by
  obtain ⟨Lσ,hLσ⟩ := exists_compact_noise_lipschitz A
  have hDc := dual_lipschitzOn_Icc A hlu L hD
  let : MeasurableSpace Ω := 𝒢 0
  have hp (j : ℕ) (i : Fin (n+1)) :=
    exists_randomFixedWallPrefix_of_lipschitzOn (hB := hYB i)
      (hBa := hYBa i) (hind := hindY i)
      hNull σ A.dualDrift l u hlu Lσ L hLσ hDc (scalarInteriorHorizon j) (fun ω => y ω i)
      (((measurable_pi_apply i).comp hyM).stronglyMeasurable) (fun ω => hy ω i)
  exact ⟨fun j i => (hp j i).some⟩

namespace LowerFamily

variable (G : LowerFamily P YB hYB 𝒢 hYBa hindY a d l u y)

def raw (j : ℕ) (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) : ℝ := (G j i).equation.path t ω

theorem raw_initial (j : ℕ) (ω : Ω) : G.raw j 0 ω = y ω :=
  funext fun i => (G j i).initial ω

theorem raw_continuous (j : ℕ) (ω : Ω) : Continuous (G.raw j · ω) :=
  continuous_pi fun i => (G j i).continuous ω

theorem raw_adapted (j : ℕ) : StronglyAdapted 𝒢 (G.raw j) := fun t => by
  let : MeasurableSpace Ω := 𝒢 t
  exact (Measurable.of_eval fun i => ((G j i).equation.adapted t).measurable).stronglyMeasurable

theorem raw_mem (j : ℕ) (ω : Ω) (t : ℝ≥0) (i : Fin (n+1)) : G.raw j t ω i ∈ Icc l u :=
  (G j i).domain ω t

private theorem constant_closedExit (T : ℝ≥0) (ω : Ω) :
    boundedClosedExitTime (fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ)) T ω = T := by
  apply le_antisymm (boundedClosedExitTime_le _ _ _)
  by_contra! h
  exact (not_le_of_gt zero_lt_one : ¬ (1 : ℝ) ≤ 0)
    (boundedClosedExitTime_touch _ _ _ continuous_const h)

theorem prefixes_agree (hlu : l < u) (Lσ Ld : ℝ≥0)
    (hσ : LipschitzOnWith Lσ σ (Icc l u)) (hd : LipschitzOnWith Ld d (Icc l u)) :
    ∀ᵐ ω ∂P, ∀ j k, ∀ t ≤ min (scalarInteriorHorizon j) (scalarInteriorHorizon k),
      G.raw j t ω = G.raw k t ω ∧
      ∀ i, (G j i).equation.lowerPush ω t = (G k i).equation.lowerPush ω t ∧
        (G j i).equation.upperPush ω t = (G k i).equation.upperPush ω t := by
  have h (j k : ℕ) (i : Fin (n+1)) :
      ∀ᵐ ω ∂P, ∀ t ≤ min (scalarInteriorHorizon j) (scalarInteriorHorizon k),
        G.raw j t ω i = G.raw k t ω i ∧
        (G j i).equation.lowerPush ω t = (G k i).equation.lowerPush ω t ∧
          (G j i).equation.upperPush ω t = (G k i).equation.upperPush ω t := by
    let q (_ : ℝ≥0) (_ : Ω) : ℝ := 1
    let T := min (scalarInteriorHorizon j) (scalarInteriorHorizon k)
    let κ := boundedClosedExitTime q T
    have hκ (ω : Ω) : κ ω = T := constant_closedExit T ω
    let S := (G j i).equation.restrictPrefix κ
      (Eventually.of_forall fun ω => (hκ ω).trans_le (min_le_left _ _))
      (fun _ => ContinuousMap.const _ l) (fun _ => ContinuousMap.const _ u)
      (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
    let R := (G k i).equation.restrictPrefix κ
      (Eventually.of_forall fun ω => (hκ ω).trans_le (min_le_right _ _))
      (fun _ => ContinuousMap.const _ l) (fun _ => ContinuousMap.const _ u)
      (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
    have hA := S.path_push_unique_of_contact R (fun _ => stronglyMeasurable_const)
      (Eventually.of_forall fun _ => continuous_const) scalarLinearYWModulus
      (Lσ^2*(u-l).toNNReal)
      (fun x hx z hz _ => ScalarStartLaw.fixedWall_noise_linearModulus hlu.le Lσ hσ x hx z hz)
      (Eventually.of_forall fun ω t _ => (G j i).domain ω t)
      (Eventually.of_forall fun ω t _ => (G k i).domain ω t) Ld hd
      (Eventually.of_forall fun ω => ((G j i).initial ω).trans ((G k i).initial ω).symm)
      (Eventually.of_forall fun _ _ _ => hlu)
    exact hA.mono fun ω hω t ht => hω t (ht.trans_eq (hκ ω).symm)
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => ae_all_iff.mpr (h j k)]
    with ω hω j k t ht
  exact ⟨funext fun i => (hω j k i t ht).1,fun i => (hω j k i t ht).2⟩

/-- Continuous physical lower path, read only from the lower filtration. -/
def path (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) : ℝ :=
  ywLifetimePatch (fun j s v => G.raw j s v i) t ω

theorem path_initial (ω : Ω) : G.path 0 ω = y ω :=
  funext fun i => ywLifetimePatch_const_initial (fun j s v => G.raw j s v i) _
    (fun j v => (G j i).initial v) ω

theorem path_adapted : StronglyAdapted 𝒢 G.path := fun t => by
  let : MeasurableSpace Ω := 𝒢 t
  exact (Measurable.of_eval fun i => (ywLifetimePatch_stronglyAdapted 𝒢
    (fun j s v => G.raw j s v i) (fun j => (G j i).equation.adapted) t).measurable).stronglyMeasurable

theorem path_eq_raw
    (h : ∀ᵐ ω ∂P, ∀ j k, ∀ t ≤ min (scalarInteriorHorizon j) (scalarInteriorHorizon k),
      G.raw j t ω = G.raw k t ω) :
    ∀ᵐ ω ∂P, ∀ j t, t ≤ scalarInteriorHorizon j → G.path t ω = G.raw j t ω := by
  have hA (i : Fin (n+1)) := ywLifetimePatch_prefix_agreement P
    (fun j (_ : Ω) => scalarInteriorHorizon j)
    (fun _ => scalarInteriorHorizon_monotone)
    (fun j s v => G.raw j s v i)
    (fun j k => h.mono fun _ hω t ht => congrFun (hω j k t ht) i)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hA i)] with ω hω j t ht
  exact funext fun i => (hω i j t ht).symm

theorem horizon_exists (t : ℝ≥0) : ∃ j, t < scalarInteriorHorizon j := by
  obtain ⟨j,hj⟩ := exists_nat_gt t
  refine ⟨j,?_⟩
  change t < (j : ℝ≥0)+1
  exact hj.trans (lt_add_of_pos_right _ zero_lt_one)

theorem path_regular
    (h : ∀ᵐ ω ∂P, ∀ j t, t ≤ scalarInteriorHorizon j → G.path t ω = G.raw j t ω) :
    ∀ᵐ ω ∂P, Continuous (G.path · ω) ∧ ∀ t i, G.path t ω i ∈ Icc l u := by
  filter_upwards [h] with ω hω
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨j,hj⟩ := horizon_exists t
    apply (G.raw_continuous j ω).continuousAt.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hj] with r hr
    exact hω j r hr.le
  · intro t i
    obtain ⟨j,hj⟩ := horizon_exists t
    rw [hω j t hj.le]
    exact G.raw_mem j ω t i

end LowerFamily
end InterlacingDiffusions.Stochastic.EqualFiniteMixedRandomStage
