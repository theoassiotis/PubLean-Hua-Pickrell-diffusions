module

public import InterlacingDiffusions.Stochastic.HalfContactWeightItoLimit

/-! Pathwise zero contact occupation supplies the product-null premise of the
stopped stochastic weight limit, on the original probability space. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- Pass from the actual a.e.-time statement to a product-null statement.
Only an ambient measurable continuous modification is used; the filtration is unchanged. -/
theorem ae_prod_ne_zero_of_ae_time_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (D : ℝ≥0 → Ω → ℝ) (hm : ∀ t, StronglyMeasurable (D t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω))
    (ρ : Ω → ℝ≥0) (hρm : Measurable ρ) (T : ℝ≥0)
    (htime : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      ∀ᵐ ω ∂P, r ≤ (ρ ω : ℝ) → D r.toNNReal ω ≠ 0) :
    ∀ᵐ z : ℝ × Ω ∂volume.prod P, z.1 ∈ Ioc (0 : ℝ) (T : ℝ) →
      z.1.toNNReal ≤ ρ z.2 → D z.1.toNNReal z.2 ≠ 0 := by
  obtain ⟨W,hWc,hWm,hWe⟩ := LinearTraceOccupation.exists_joint_measurable_continuous_modification D hm hc
  have hI : MeasurableSet {z : ℝ × Ω | z.1 ∈ Ioc (0 : ℝ) (T : ℝ)} :=
    measurable_fst measurableSet_Ioc
  have hle : MeasurableSet {z : ℝ × Ω | z.1.toNNReal ≤ ρ z.2} :=
    measurableSet_le (measurable_real_toNNReal.comp measurable_fst) (hρm.comp measurable_snd)
  have hzero : MeasurableSet {z : ℝ × Ω | W z.1.toNNReal z.2 = 0} :=
    measurableSet_eq_fun (hWm.measurable.comp
      ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)) measurable_const
  have hset : MeasurableSet {z : ℝ × Ω | z.1 ∈ Ioc (0 : ℝ) (T : ℝ) →
      z.1.toNNReal ≤ ρ z.2 → W z.1.toNNReal z.2 ≠ 0} := by
    convert hI.compl.union (hle.compl.union hzero.compl) using 1
    ext z
    simp only [mem_ofPred_eq,mem_union,mem_compl_iff]
    tauto
  have hh : ∀ᵐ z : ℝ × Ω ∂volume.prod P, z.1 ∈ Ioc (0 : ℝ) (T : ℝ) →
      z.1.toNNReal ≤ ρ z.2 → W z.1.toNNReal z.2 ≠ 0 := by
    apply (Measure.ae_prod_iff_ae_ae hset).mpr
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp htime] with r hr
    by_cases ht : r ∈ Ioc (0 : ℝ) (T : ℝ)
    · filter_upwards [hr ht,hWe] with ω hω he
      intro _ hs
      rw [he]
      exact hω ((Real.le_coe_toNNReal r).trans (by exact_mod_cast hs))
    · exact ae_of_all _ fun _ h => (ht h).elim
  filter_upwards [hh,(Measure.quasiMeasurePreserving_snd (μ := volume) (ν := P)).ae hWe] with z hz he
  intro ht hs
  rw [← he]
  exact hz ht hs

section Ito
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}
  (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
  (hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
  (w : ℕ → ℝ → ℝ) (hw : ∀ n, Continuous (w n))
  (D K : ℝ≥0 → Ω → ℝ)
  (hDa : StronglyAdapted ℱ D) (hKa : StronglyAdapted ℱ K)
  (hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω))
  (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))

include hDa hKa hDc hKc in
/-- An actual stopped zero-occupation premise suffices for the smooth-weight
canonical integral limit; no fixed-time no-atom premise is needed. -/
theorem continuousWeight_localIto_stopped_tendsto_zero_of_zero_occupation
    (M T : ℝ≥0) (hwb : ∀ n x, ‖w n x‖ ≤ (M : ℝ))
    (hwl : ∀ x > 0, Tendsto (fun n => w n x) atTop (𝓝 0))
    (ρ : Ω → ℝ≥0) (hρm : Measurable ρ)
    (hρstop : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)))
    (hρ : ∀ᵐ ω ∂P, ρ ω ≤ T)
    (hNonneg : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, 0 ≤ D t ω)
    (hOccupation : ∀ᵐ ω ∂P,
      ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (ρ ω : ℝ)), D r.toNNReal ω ≠ 0) :
    TendstoInMeasure P (fun n ω => continuousLocalIto hB ℱ hBa hind
      (fun t ω => w n (D t ω) * K t ω)
      (adapted_continuousWeight_mul ℱ w hw D K hDa hKa n)
      (ae_continuous_continuousWeight_mul w hw D K hDc hKc n) (ρ ω) ω) atTop 0 := by
  apply continuousWeight_localIto_stopped_tendsto_zero hB ℱ hBa hind w hw D K hDa hKa hDc hKc
    M T hwb hwl ρ hρm hρstop hρ hNonneg
  exact ae_prod_ne_zero_of_ae_time_ae D (fun t => (hDa t).mono (ℱ.le t)) hDc ρ hρm T
    (LinearTraceOccupation.ae_time_ae_ne_zero_of_pathwise D
      (fun t => (hDa t).mono (ℱ.le t)) hDc ρ hρm T hOccupation)
end Ito
end InterlacingDiffusions.Stochastic
