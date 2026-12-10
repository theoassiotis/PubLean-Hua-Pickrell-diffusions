module

public import InterlacingDiffusions.Stochastic.FellerFiniteBounds
public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountLimitLocation

/-! Exact compact physical exit means controlled by a local generator-one
potential. The terminal potential and clock are the actual producer's. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarCompactHorizonFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u x : ℝ}
  (F : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x)

private theorem capped_exit_mean_le_of_unit_generator
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) (hlx : l < x) (hxu : x < u)
    (hl : l ∈ I) (hu : u ∈ I)
    (g : ℝ → ℝ) (hg : ContDiffOn ℝ 2 g I)
    (hLg : ∀ z ∈ Icc l u, scalarDiffusionGenerator a b g z = 1)
    (C : ℝ) (hC : ∀ z ∈ Icc l u, g z ≤ C) (n : ℕ) :
    Integrable (fun ω => (F.clock n ω : ℝ)) P ∧
      (∫ ω, (F.clock n ω : ℝ) ∂P) ≤ C - g x := by
  have hseg := R.ordConnected.out hl hu
  let S := F.prefix_data n
  have hd := S.exit_dynkin_local (F.noise_cap n) (F.noise_bound n)
    (scalarInteriorHorizon_pos n) hlx hxu (fun z hz => (R.positive z (hseg hz)).le)
    R.isOpen g hg hseg
  have hdt (ω : Ω) : (∫ r in Ioc (0 : ℝ) (F.clock n ω : ℝ),
      scalarDiffusionGenerator a b g (S.path r.toNNReal ω)) = (F.clock n ω : ℝ) := by
    calc
      _ = ∫ r in Ioc (0 : ℝ) (F.clock n ω : ℝ), (1 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro r hr
        exact hLg _ (S.prefix_bounds (scalarInteriorHorizon_pos n) hlx hxu ω
          (Real.toNNReal_le_iff_le_coe.mpr hr.2))
      _ = _ := by simp [Real.volume_real_Ioc_of_le (F.clock n ω).coe_nonneg]
  have hi : Integrable (fun ω => (F.clock n ω : ℝ)) P :=
    hd.2.1.congr (Eventually.of_forall hdt)
  have hId := hd.2.2
  change (∫ ω, g (S.path (F.clock n ω) ω) ∂P) - g x =
     ∫ ω, (∫ r in Ioc (0 : ℝ) (F.clock n ω : ℝ),
      scalarDiffusionGenerator a b g (S.path r.toNNReal ω)) ∂P at hId
  have hRHS : (∫ ω, (∫ r in Ioc (0 : ℝ) (F.clock n ω : ℝ),
      scalarDiffusionGenerator a b g (S.path r.toNNReal ω)) ∂P) =
    ∫ ω, (F.clock n ω : ℝ) ∂P :=
    integral_congr_ae (Eventually.of_forall hdt)
  have hb : (∫ ω, g (S.path (F.clock n ω) ω) ∂P) ≤ ∫ ω, C ∂P := by
    apply integral_mono hd.1 (integrable_const _)
    intro ω
    exact hC _ (S.prefix_bounds (scalarInteriorHorizon_pos n) hlx hxu ω le_rfl)
  rw [hRHS] at hId
  refine ⟨hi, ?_⟩
  simp only [integral_const, probReal_univ, one_smul] at hb
  linarith only [hId,hb]

/-- The true uncapped compact exit has an integrable real time, bounded
by the difference between the potential supremum and its initial value. -/
theorem expected_exit_le_of_unit_generator
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) (hlx : l < x) (hxu : x < u)
    (hl : l ∈ I) (hu : u ∈ I)
    (g : ℝ → ℝ) (hg : ContDiffOn ℝ 2 g I)
    (hLg : ∀ z ∈ Icc l u, scalarDiffusionGenerator a b g z = 1)
    (C : ℝ) (hC : ∀ z ∈ Icc l u, g z ≤ C) :
    Integrable F.exitReal P ∧ (∫ ω, F.exitReal ω ∂P) ≤ C - g x := by
  have hcap := fun n => F.capped_exit_mean_le_of_unit_generator R hlx hxu hl hu g hg hLg C hC n
  have hm (n : ℕ) : AEMeasurable (fun ω => (F.clock n ω : ℝ≥0∞)) P := by
    simpa only [ENNReal.ofReal_coe_nnreal] using (hcap n).1.aemeasurable.ennreal_ofReal
  have hsum : (∫⁻ ω, (F.exitTime ω : ℝ≥0∞) ∂P) ≤ ENNReal.ofReal (C - g x) := by
    change (∫⁻ ω, ⨆ n, (F.clock n ω : ℝ≥0∞) ∂P) ≤ _
    rw [lintegral_iSup' hm]
    · apply iSup_le
      intro n
      rw [lintegral_coe_eq_integral (F.clock n) (hcap n).1]
      exact ENNReal.ofReal_le_ofReal (hcap n).2
    · filter_upwards [F.clock_monotone R hlx hxu (R.ordConnected.out hl hu)] with ω hMon
      exact fun _ _ h => ENNReal.coe_le_coe.mpr (hMon h)
  have hm' : AEMeasurable (fun ω => (F.exitTime ω : ℝ≥0∞)) P := AEMeasurable.iSup hm
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum
  have hne := ae_lt_top' hm' hf
  refine ⟨integrable_toReal_of_lintegral_ne_top hm' hf, ?_⟩
  change (∫ ω, ENNReal.toReal (F.exitTime ω) ∂P) ≤ _
  rw [integral_toReal hm' hne]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum).trans_eq
    (ENNReal.toReal_ofReal (sub_nonneg.mpr (hC x ⟨hlx.le,hxu.le⟩)))

end InterlacingDiffusions.Stochastic.ScalarCompactHorizonFamily
