module

public import InterlacingDiffusions.Stochastic.FellerOneWallNonarrival
public import InterlacingDiffusions.Stochastic.FellerReflectedMean
public import InterlacingDiffusions.Stochastic.FellerOneWallChart
public import InterlacingDiffusions.Stochastic.ScalarOneWallLifetime
public import InterlacingDiffusions.Stochastic.PrefixCoefficientCongruence

/-! Nonarrival for actual compact random starts. The initial wall-anchored
Feller potential is integrable by the fixed initial compact chart; no
deterministic-start or conditional expectation premise is inserted. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarOneWallFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ} {ξ : Ω → ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}
  (F : ScalarOneWallFamily P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b E ξ)

/-- The actual one-wall observation at the lesser of the given time and
its compact clock, tested by the common original wall-anchored potential. -/
def randomFellerStoppedTest (c k : ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  scalarFellerPotential a b c k wall ((F.compact n).path ω (min T (F.clock n ω)))

theorem randomFellerStoppedTest_mean_of_bcPlus (R : ScalarDiffusionRegularOn a b I)
    (D : ScalarRegularEndpointLimits a b I wall) {c k : ℝ} (hk : 0 < k)
    (T : ℝ≥0) (n : ℕ) (hc : c ∈ Icc (E.lower n) (E.upper n)) :
    Integrable (fun ω => scalarFellerPotential a b c k wall (ξ ω)) P ∧
      Integrable (F.randomFellerStoppedTest c k T n) P ∧
      (∫ ω, F.randomFellerStoppedTest c k T n ω ∂P) ≤
        (∫ ω, scalarFellerPotential a b c k wall (ξ ω) ∂P) + (T : ℝ) := by
  let l := E.lower n
  let u := E.upper n
  let S := F.compact n
  let X : ℝ≥0 → Ω → ℝ := fun t ω => S.path ω t
  let τ := F.clock n
  let ρ := fun ω => min T (τ ω)
  let w : Ω → C(ℝ≥0, ℝ) := compactScalarOneWall isLower l u
  obtain ⟨A⟩ := E.exists_twoRegularExtension_of_bcPlus R D n
  let g := scalarFellerPotential A.diffusion A.drift c k wall
  have hg : ContDiff ℝ 2 g := contDiffOn_univ.mp
    (A.regular.fellerPotential_contDiffOn (mem_univ c) hk (mem_univ wall))
  have hGen : ∀ z ∈ Icc l u, scalarDiffusionGenerator A.diffusion A.drift g z = 1 :=
    fun z _ => A.regular.fellerPotential_generator (mem_univ c) hk (mem_univ wall) (mem_univ z)
  have hDer : deriv g wall = 0 := by
    rw [(A.regular.hasDerivAt_fellerPotential (mem_univ c) hk (mem_univ wall) (mem_univ wall)).deriv,
      scalarFellerIntegrand,sub_self,mul_zero]
  have hRng : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, X t ω ∈ Icc l u := by
    filter_upwards [S.wall_bound] with ω hω t ht
    have hInit : X 0 ω ∈ Icc l u := by
      change S.path ω 0 ∈ Icc l u
      rw [S.initial]
      exact F.initial_mem n ω
    exact compactScalarOneWallExit_prefix_mem isLower l u (S.path ω).continuous hInit hω ht
  obtain ⟨N,hN,_⟩ :
      ∃ N : OneWallPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b isLower w τ,
        N.path = X ∧ N.push = S.push := S.prefix_equation (scalarInteriorHorizon n)
  let lo : Ω → C(ℝ≥0, ℝ) := fun _ => ContinuousMap.const _ (l - 1)
  let hi : Ω → C(ℝ≥0, ℝ) := fun _ => ContinuousMap.const _ (u + 1)
  have hlo : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, lo ω t ≤ N.path t ω := by
    filter_upwards [hRng] with ω hω t ht
    rw [hN]
    exact (sub_le_self l (by norm_num : (0 : ℝ) ≤ 1)).trans (hω t ht).1
  have hhi : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, N.path t ω ≤ hi ω t := by
    filter_upwards [hRng] with ω hω t ht
    rw [hN]
    exact (hω t ht).2.trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
  let M := N.toTwoWall lo hi hlo hhi
  have hM : M.path = X := (N.toTwoWall_path lo hi hlo hhi).trans hN
  have hσ : ∀ᵐ ω ∂P, ∀ t ≤ τ ω,
      Real.sqrt (2 * a (M.path t ω)) = Real.sqrt (2 * A.diffusion (M.path t ω)) := by
    filter_upwards [hRng] with ω hω t ht
    rw [hM, A.diffusion_eq (hω t ht)]
  have hb : ∀ᵐ ω ∂P, ∀ t ≤ τ ω, b (M.path t ω) = A.drift (M.path t ω) := by
    filter_upwards [hRng] with ω hω t ht
    rw [hM, A.drift_eq (hω t ht)]
  let Q := M.congrCoefficients (fun z => Real.sqrt (2 * A.diffusion z)) A.drift hσ hb
  have hQ : Q.path = X := hM
  have hL : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, Q.path t ω = (if isLower then w else lo) ω t →
      deriv g (Q.path t ω) = 0 := by
    filter_upwards [hRng] with ω hω t ht he
    rw [hQ] at he ⊢
    have ht' := ht.trans (min_le_right T (τ ω))
    cases isLower with
    | false =>
      change X t ω = l - 1 at he
      linarith only [(hω t ht').1,he]
    | true =>
      change X t ω = wall at he
      rw [he,hDer]
  have hU : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, Q.path t ω = (if isLower then hi else w) ω t →
      deriv g (Q.path t ω) = 0 := by
    filter_upwards [hRng] with ω hω t ht he
    rw [hQ] at he ⊢
    have ht' := ht.trans (min_le_right T (τ ω))
    cases isLower with
    | false =>
      change X t ω = wall at he
      rw [he,hDer]
    | true =>
      change X t ω = u + 1 at he
      linarith only [(hω t ht').2,he]
  have hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)) := by
    simpa only [ρ,WithTop.coe_min] using (isStoppingTime_const ℱ T).min (F.clock_isStoppingTime n)
  have hCut : ∀ ω, ρ ω ≤ τ ω := fun _ => min_le_right _ _
  have hBound : ∀ ω, ρ ω ≤ T := fun _ => min_le_left _ _
  have hTr : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, Q.path t ω ∈ Icc l u := by
    filter_upwards [hRng] with ω hω t ht
    rw [hQ]
    exact hω t (ht.trans (hCut ω))
  have hmean := Q.stopped_unit_generator_mean ρ hρ hBound (Eventually.of_forall hCut) g hg
    (Icc l u) isCompact_Icc hTr (A.regular.diffusion.continuousOn.mono (subset_univ _))
    (fun z _ => (A.regular.positive z (mem_univ _)).le) hGen hL hU
  have hw : wall ∈ Icc l u := by
    cases isLower
    · exact ⟨(E.lower_lt_upper n).le,le_rfl⟩
    · exact ⟨le_rfl,(E.lower_lt_upper n).le⟩
  have hVal : (fun ω => g (Q.path (ρ ω) ω) - g (Q.path 0 ω) - (ρ ω : ℝ)) =ᵐ[P]
      fun ω => F.randomFellerStoppedTest c k T n ω - scalarFellerPotential a b c k wall (ξ ω) - (ρ ω : ℝ) := by
    filter_upwards [hRng] with ω hω
    have hInit : X 0 ω = ξ ω := S.initial ω
    rw [hQ, hInit]
    dsimp only [g]
    rw [A.fellerPotential_eq hc hw (F.initial_mem n ω),
      A.fellerPotential_eq hc hw (hω (ρ ω) (hCut ω))]
    rfl
  have hi := hmean.1.congr hVal
  have he := (integral_congr_ae hVal).symm.trans hmean.2
  have hmρ : Measurable ρ := by
    apply measurable_of_Iic
    intro t
    have heq : ρ ⁻¹' Iic t = {ω | (ρ ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} := by
      ext ω
      simp only [mem_preimage,mem_Iic,mem_ofPred_eq,WithTop.coe_le_coe]
    rw [heq]
    exact ℱ.le t _ (hρ t)
  have hiρ : Integrable (fun ω => (ρ ω : ℝ)) P :=
    (integrable_const (T : ℝ)).mono'
      (NNReal.continuous_coe.measurable.comp hmρ).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (ρ ω).coe_nonneg]
        exact NNReal.coe_le_coe.mpr (hBound ω))
  let c0 (ω : Ω) := scalarFellerPotential a b c k wall (ξ ω)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuous.continuousOn
  have hiG : Integrable (fun ω => g (Q.path 0 ω)) P :=
    (integrable_const C).mono'
      (hg.continuous.comp_stronglyMeasurable ((Q.adapted 0).mono (ℱ.le 0))).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        apply hC
        rw [hQ]
        change S.path ω 0 ∈ Icc l u
        rw [S.initial]
        exact F.initial_mem n ω)
  have hi0 : Integrable c0 P := by
    apply hiG.congr
    exact Eventually.of_forall fun ω => by
      rw [hQ]
      change g (S.path ω 0) = c0 ω
      rw [S.initial]
      exact A.fellerPotential_eq hc hw (F.initial_mem n ω)
  have hiZ : Integrable (F.randomFellerStoppedTest c k T n) P := by
    have h := (hi.add hi0).add hiρ
    convert h using 1
    ext ω
    change _ = _ - c0 ω - (ρ ω : ℝ) + c0 ω + (ρ ω : ℝ)
    ring
  have he' := he
  have hSplit := integral_sub (hiZ.sub hi0) hiρ
  simp only [Pi.sub_apply] at hSplit
  rw [hSplit, integral_sub hiZ hi0] at he'
  have hbρ : (∫ ω, (ρ ω : ℝ) ∂P) ≤ ∫ _ : Ω, (T : ℝ) ∂P :=
    integral_mono hiρ (integrable_const _) fun ω => NNReal.coe_le_coe.mpr (hBound ω)
  simp only [integral_const,probReal_univ,one_smul] at hbρ
  exact ⟨hi0,hiZ,by linarith only [he',hbρ]⟩


/-- The genuine one-wall reflected lifetime is infinite when the
opposite physical endpoint is inaccessible by its exact Feller test. -/
theorem random_lifetime_eq_top_ae_of_opposite_fellerSigma_eq_top
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    {c k q : ℝ} (hc : c ∈ I) (hk : 0 < k) (hq : q ∈ I)
    (hSigma : if isLower then scalarFellerUpperSigma a b I c k q = ⊤
      else scalarFellerLowerSigma a b I c k q = ⊤) :
    ∀ᵐ ω ∂P, F.lifetime ω = ⊤ := by
  obtain ⟨j,hj,hcChart,hDiv⟩ := E.exists_cofinal_fellerPotential_tendsto R D hc hk hq hSigma
  have hPos (T : ℝ≥0) (n : ℕ) : 0 ≤ᵐ[P] F.randomFellerStoppedTest c k T (j n) := by
    obtain ⟨A⟩ := E.exists_twoRegularExtension_of_bcPlus R D (j n)
    have hw : wall ∈ Icc (E.lower (j n)) (E.upper (j n)) := by
      cases isLower
      · exact ⟨(E.lower_lt_upper (j n)).le,le_rfl⟩
      · exact ⟨le_rfl,(E.lower_lt_upper (j n)).le⟩
    filter_upwards [F.path_mem_prefix,F.path_push_prefix] with ω hm hp
    let t := min T (F.clock (j n) ω)
    have hz := hm (j n) t (min_le_right _ _)
    change 0 ≤ scalarFellerPotential a b c k wall ((F.compact (j n)).path ω t)
    rw [← (hp (j n) t (min_le_right _ _)).1, ← A.fellerPotential_eq (hcChart n) hw hz]
    exact A.regular.fellerPotential_nonneg (mem_univ c) hk (mem_univ wall) (mem_univ _)
  have hNot := ae_all_iff.mpr (fun K : ℕ =>
    let T := scalarInteriorHorizon K
    let M := (∫ ω, scalarFellerPotential a b c k wall (ξ ω) ∂P) + (T : ℝ)
    ae_not_tendsto_atTop_of_nonnegative_bounded_means (fun n => F.randomFellerStoppedTest c k T (j n))
      (fun n => (F.randomFellerStoppedTest_mean_of_bcPlus R D hk T (j n) (hcChart n)).2.1)
      (hPos T) M (fun n => (F.randomFellerStoppedTest_mean_of_bcPlus R D hk T (j n) (hcChart n)).2.2))
  filter_upwards [hNot, F.finite_lifetime_compact_escape, F.path_push_prefix] with ω hNot hEscape hPrefix
  by_contra hn
  obtain ⟨L,hL⟩ := WithTop.ne_top_iff_exists.mp hn
  obtain ⟨K,hK⟩ := scalarInteriorHorizon_covers L
  apply hNot K
  apply hDiv.congr'
  filter_upwards [hj.eventually (hEscape L hL.symm ∅ isCompact_empty (empty_subset _))] with n hn
  have he := (hPrefix (j n) (F.clock (j n) ω) le_rfl).1
  rw [randomFellerStoppedTest, min_eq_right (hn.1.trans hK).le, ← he, hn.2.1]


end InterlacingDiffusions.Stochastic.ScalarOneWallFamily
