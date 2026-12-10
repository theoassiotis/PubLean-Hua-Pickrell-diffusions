module

public import InterlacingDiffusions.Stochastic.FoldedBrownianOccupation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A globally positive integrable speed weight defines a continuous
strictly increasing folded Brownian clock, with a unique inverse on every
finite horizon. The weight may be unbounded on compact intervals. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic

/-- The additive clock of the literal folded Brownian path. -/
def foldedBrownianClock {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (x : ℝ) (f : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ r in Ioc (0 : ℝ) (t : ℝ), f |x + B r.toNNReal ω|

theorem foldedBrownianClock_zero {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (x : ℝ) (f : ℝ → ℝ) (ω : Ω) :
    foldedBrownianClock B x f 0 ω = 0 := by simp [foldedBrownianClock]

theorem foldedBrownian_integrableOn_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBm : Measurable (uncurry B))
    (x : ℝ) {f : ℝ → ℝ} (hf : Measurable f) (hfnonneg : ∀ z, 0 ≤ f z)
    (hfint : Integrable f volume) :
    ∀ᵐ ω ∂P, ∀ T : ℝ, 0 ≤ T →
      IntegrableOn (fun r : ℝ => f |x + B r.toNNReal ω|) (Ioc 0 T) := by
  have hF : (∫⁻ z : ℝ, ENNReal.ofReal (f z)) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hfnonneg)).mp hfint.2
  have hAll := ae_all_iff.mpr fun n : ℕ =>
    foldedBrownian_lintegral_lt_top_ae hB hBm x (n : ℝ) (Nat.cast_nonneg _) hf.ennreal_ofReal hF
  filter_upwards [hAll] with ω hω T hT
  obtain ⟨n,hn⟩ := exists_nat_ge T
  have hPath : Measurable (fun r : ℝ => f |x + B r.toNNReal ω|) :=
    hf.comp (continuous_abs.measurable.comp (measurable_const.add
      ((Measurable.of_uncurry_right (y := ω) hBm).comp measurable_real_toNNReal)))
  have hi : IntegrableOn (fun r : ℝ => f |x + B r.toNNReal ω|) (Ioc 0 (n : ℝ)) :=
    ⟨hPath.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => hfnonneg _)).mpr (hω n)⟩
  exact hi.mono_set (Ioc_subset_Ioc_right hn)

theorem foldedBrownianClock_continuous_strictMono_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBm : Measurable (uncurry B))
    (x : ℝ) {f : ℝ → ℝ} (hf : Measurable f) (hfpos : ∀ z, 0 < f z)
    (hfint : Integrable f volume) :
    ∀ᵐ ω ∂P, Continuous (fun t => foldedBrownianClock B x f t ω) ∧
      StrictMono (fun t => foldedBrownianClock B x f t ω) := by
  filter_upwards [foldedBrownian_integrableOn_ae hB hBm x hf (fun z => (hfpos z).le) hfint]
    with ω hInt
  let g (r : ℝ) := f |x + B r.toNNReal ω|
  have hI (t : ℝ≥0) : IntervalIntegrable g volume 0 (t : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mpr (hInt (t : ℝ) t.coe_nonneg)
  have hEq (t : ℝ≥0) : foldedBrownianClock B x f t ω = ∫ r in (0 : ℝ)..(t : ℝ), g r :=
    (intervalIntegral.integral_of_le t.coe_nonneg).symm
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro t
    let b := t + 1
    have hlt : t < b := lt_add_of_pos_right _ zero_lt_one
    have hC : ContinuousOn (fun s => foldedBrownianClock B x f s ω) (Icc 0 b) := by
      simp_rw [hEq]
      have hBound : ContinuousOn (fun r : ℝ => ∫ v in (0 : ℝ)..r, g v)
          (uIcc 0 (b : ℝ)) := intervalIntegral.continuousOn_primitive_interval' (hI b) left_mem_uIcc
      apply hBound.comp NNReal.continuous_coe.continuousOn
      intro s hs
      rw [uIcc_of_le b.coe_nonneg]
      exact ⟨s.coe_nonneg,hs.2⟩
    apply hC.continuousAt
    filter_upwards [Iio_mem_nhds hlt] with s hs
    exact ⟨bot_le,hs.le⟩
  · intro s t hst
    have hst' : (s : ℝ) < (t : ℝ) := hst
    have hi : IntegrableOn g (Ioc (s : ℝ) (t : ℝ)) :=
      (hInt (t : ℝ) t.coe_nonneg).mono_set (Ioc_subset_Ioc_left s.coe_nonneg)
    have hSupport : support g = univ := by
      ext r
      exact iff_of_true ((hfpos _).ne') (mem_univ r)
    have hPos : 0 < ∫ r in Ioc (s : ℝ) (t : ℝ), g r :=
      (integral_pos_iff_support_of_nonneg (fun z => (hfpos _).le) hi).mpr (by
        rw [hSupport,Measure.restrict_apply_univ,Real.volume_Ioc]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hst'))
    have hAdd : foldedBrownianClock B x f t ω - foldedBrownianClock B x f s ω =
        ∫ r in Ioc (s : ℝ) (t : ℝ), g r := by
      rw [hEq,hEq,intervalIntegral.integral_interval_sub_left (hI t) (hI s),
        intervalIntegral.integral_of_le hst'.le]
    exact sub_pos.mp (hAdd.symm ▸ hPos)

theorem foldedBrownianClock_existsUnique_inverse_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBm : Measurable (uncurry B))
    (x : ℝ) {f : ℝ → ℝ} (hf : Measurable f) (hfpos : ∀ z, 0 < f z)
    (hfint : Integrable f volume) :
    ∀ᵐ ω ∂P, ∀ (T : ℝ≥0) (u : ℝ), u ∈ Icc 0 (foldedBrownianClock B x f T ω) →
      ∃! t : ℝ≥0, t ≤ T ∧ foldedBrownianClock B x f t ω = u := by
  filter_upwards [foldedBrownianClock_continuous_strictMono_ae hB hBm x hf hfpos hfint]
    with ω hω T u hu
  let A := fun t => foldedBrownianClock B x f t ω
  have hImage : A '' Icc 0 T = Icc 0 (A T) := by
    rw [ContinuousOn.image_Icc_of_monotoneOn (show (0 : ℝ≥0) ≤ T from bot_le)
      hω.1.continuousOn (hω.2.monotone.monotoneOn _)]
    exact congrArg (fun r : ℝ => Icc r (A T)) (foldedBrownianClock_zero B x f ω)
  have hMem : u ∈ A '' Icc 0 T := by rwa [hImage]
  obtain ⟨t,ht,he⟩ := hMem
  exact ⟨t,⟨ht.2,he⟩,fun v hv => hω.2.injective (hv.2.trans he.symm)⟩

end InterlacingDiffusions.Stochastic
