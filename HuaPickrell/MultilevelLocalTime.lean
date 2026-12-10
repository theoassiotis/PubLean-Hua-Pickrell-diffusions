module

public import HuaPickrell.MultilevelLocalTimeComparison

/-! The usual one-sided occupation window at zero for a nonnegative gap.
The bracket is the quadratic variation of the actual two original drivers. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ProbabilityTheory
open InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.LinearTraceOccupation

namespace HuaPickrell.ContactLocalTime

/-- The unnormalized bracket spent by a nonnegative gap in `[0, ε)`. -/
def windowMass {Ω : Type*} (Z Q : Time → Ω → ℝ) (q : Ω → Time)
    (ε : ℝ) (ω : Ω) : ℝ :=
  ∫ r in Ioc (0 : ℝ) (q ω : ℝ),
    if 0 ≤ Z r.toNNReal ω ∧ Z r.toNNReal ω < ε then Q r.toNNReal ω else 0

/-- Right one-sided occupation approximation at zero. Applying this to
`-Z` gives the corresponding left approximation for a nonpositive gap. -/
def rightOccupation {Ω : Type*} (Z Q : Time → Ω → ℝ) (q : Ω → Time)
    (ε : ℝ) (ω : Ω) : ℝ := windowMass Z Q q ε ω / ε

theorem integrable_windowMass {Z Q : Time → ℝ} (T : Time) (ε : ℝ)
    (hZ : Continuous Z) (hQ : Continuous Q) :
    IntegrableOn (fun r : ℝ => if 0 ≤ Z r.toNNReal ∧ Z r.toNNReal < ε
      then Q r.toNNReal else 0) (Ioc (0 : ℝ) (T : ℝ)) := by
  have hZm := (hZ.comp continuous_real_toNNReal).measurable
  have hDomain : MeasurableSet {r : ℝ | 0 ≤ Z r.toNNReal ∧ Z r.toNNReal < ε} :=
    (measurableSet_le measurable_const hZm).inter (measurableSet_lt hZm measurable_const)
  have hInt : IntegrableOn (fun r : ℝ => Q r.toNNReal) (Ioc (0 : ℝ) (T : ℝ)) volume :=
    (hQ.comp continuous_real_toNNReal).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he : (fun r : ℝ => if 0 ≤ Z r.toNNReal ∧ Z r.toNNReal < ε then Q r.toNNReal else 0) =
      ({r : ℝ | 0 ≤ Z r.toNNReal ∧ Z r.toNNReal < ε}.indicator fun r => Q r.toNNReal) := by
    funext r
    let S : Set ℝ := {r | 0 ≤ Z r.toNNReal ∧ Z r.toNNReal < ε}
    change (if 0 ≤ Z r.toNNReal ∧ Z r.toNNReal < ε then Q r.toNNReal else 0) =
      S.indicator (fun r => Q r.toNNReal) r
    by_cases hr : r ∈ S
    · rw [ite_eq_left (show 0 ≤ Z r.toNNReal ∧ Z r.toNNReal < ε from hr), Set.indicator_of_mem hr]
    · rw [ite_eq_right (show ¬ (0 ≤ Z r.toNNReal ∧ Z r.toNNReal < ε) from hr), Set.indicator_of_notMem hr]
  rw [he]
  exact hInt.indicator hDomain

private theorem profileOccupation_sandwich {Ω : Type*} (Z Q : Time → Ω → ℝ) (q : Ω → Time)
    (ω : Ω) (n : ℕ) (hZ : Continuous (fun t => Z t ω)) (hQ : Continuous (fun t => Q t ω))
    (hNonneg : ∀ t ≤ q ω, 0 ≤ Z t ω) (hQ₀ : ∀ t, 0 ≤ Q t ω) :
    profileOccupation Z Q q false n ω ≤ rightOccupation Z Q q (width n) ω ∧
      rightOccupation Z Q q (width n) ω ≤ profileOccupation Z Q q true n ω := by
  let A := Ioc (0 : ℝ) (q ω : ℝ)
  have hInt (upper : Bool) : IntegrableOn (fun r : ℝ =>
      (profile upper n (Z r.toNNReal ω) / width n) * Q r.toNNReal ω) A :=
    ((((continuous_profile upper n).comp hZ).div_const _).mul hQ |>.comp
      continuous_real_toNNReal).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hMid := (integrable_windowMass (q ω) (width n) hZ hQ).div_const (width n)
  unfold profileOccupation rightOccupation windowMass
  rw [← integral_div]
  constructor
  · apply integral_mono_ae (hInt false) hMid
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hN := hNonneg r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    rw [show (if 0 ≤ Z r.toNNReal ω ∧ Z r.toNNReal ω < width n then Q r.toNNReal ω else 0) / width n =
      ((if 0 ≤ Z r.toNNReal ω ∧ Z r.toNNReal ω < width n then 1 else 0) / width n) * Q r.toNNReal ω by
      split <;> simp [div_eq_mul_inv, mul_comm]]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (profile_window_sandwich n hN).1 (width_pos n).le) (hQ₀ _)
  · apply integral_mono_ae hMid (hInt true)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hN := hNonneg r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    rw [show (if 0 ≤ Z r.toNNReal ω ∧ Z r.toNNReal ω < width n then Q r.toNNReal ω else 0) / width n =
      ((if 0 ≤ Z r.toNNReal ω ∧ Z r.toNNReal ω < width n then 1 else 0) / width n) * Q r.toNNReal ω by
      split <;> simp [div_eq_mul_inv, mul_comm]]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (profile_window_sandwich n hN).2 (width_pos n).le) (hQ₀ _)

theorem tendstoInMeasure_of_between {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {l : Filter J} {f g h : J → Ω → ℝ} {L : Ω → ℝ}
    (hf : TendstoInMeasure μ f l L) (hh : TendstoInMeasure μ h l L)
    (hfg : ∀ᶠ n in l, f n ≤ᵐ[μ] g n) (hgh : ∀ᶠ n in l, g n ≤ᵐ[μ] h n) :
    TendstoInMeasure μ g l L := by
  rw [tendstoInMeasure_iff_dist] at hf hh ⊢
  intro ε hε
  have hlim := (hf ε hε).add (hh ε hε)
  rw [zero_add] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hfg, hgh] with n h₁ h₂
  apply le_trans _ (measure_union_le _ _)
  apply measure_mono_ae
  filter_upwards [h₁,h₂] with ω h₁ω h₂ω
  simp only [mem_ofPred_eq, mem_union, Real.dist_eq]
  intro hg
  by_contra! h
  obtain ⟨hfl, _⟩ := abs_lt.mp h.1
  obtain ⟨_, hhu⟩ := abs_lt.mp h.2
  exact (not_lt_of_ge hg) (abs_lt.mpr ⟨by linarith only [hfl, h₁ω], by linarith only [hhu, h₂ω]⟩)

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The literal right occupation window converges to the same limit as the
smooth bracket approximation, with the full quadratic variation kept. -/
theorem rightOccupation_tendsto_width (S : Data (ι := ι) m μ)
    (c : ι → ℝ) (d : ℝ) (T : Time) (q : Ω → Time)
    (hq : IsStoppingTime S.filtration (fun ω => (q ω : WithTop Time)))
    (hT : ∀ᵐ ω ∂μ, q ω ≤ T)
    (hNonneg : ∀ᵐ ω ∂μ, ∀ t ≤ q ω, 0 ≤ trace c d (S.X t ω))
    (hOccupation : ∀ᵐ ω ∂μ, ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (q ω : ℝ)),
      trace c d (S.X r.toNNReal ω) ≠ 0)
    (L : Ω → ℝ) (hL : TendstoInMeasure μ (contactOccupationApprox S c d q) atTop L) :
    TendstoInMeasure μ (fun n => rightOccupation (fun t ω => trace c d (S.X t ω))
      (fun t ω => quadratic c (S.K t ω)) q (width n)) atTop L := by
  let Z := fun t ω => trace c d (S.X t ω)
  let Q := fun t ω => quadratic c (S.K t ω)
  have hSand (n : ℕ) : ∀ᵐ ω ∂μ,
      profileOccupation Z Q q false n ω ≤ rightOccupation Z Q q (width n) ω ∧
        rightOccupation Z Q q (width n) ω ≤ profileOccupation Z Q q true n ω := by
    filter_upwards [S.hXc, ae_all_iff.mpr S.hKc, hNonneg] with ω hx hk hn
    exact profileOccupation_sandwich Z Q q ω n
      (((traceCLM c).continuous.comp hx).sub continuous_const)
      (continuous_finsetSum _ fun i _ => continuous_const.mul ((hk i).pow 2)) hn
      (fun _ => quadratic_nonneg c _)
  exact tendstoInMeasure_of_between
    (profileOccupation_tendsto_of_contactOccupationApprox S c d T q hq hT hNonneg hOccupation false L hL)
    (profileOccupation_tendsto_of_contactOccupationApprox S c d T q hq hT hNonneg hOccupation true L hL)
    (Eventually.of_forall fun n => (hSand n).mono fun _ he => he.1)
    (Eventually.of_forall fun n => (hSand n).mono fun _ he => he.2)

end HuaPickrell.ContactLocalTime
