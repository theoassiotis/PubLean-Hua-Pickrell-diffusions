module

public import InterlacingDiffusions.Stochastic.CompactReflectedStageConsistency

/-! Compare upper-dependent exits on the same basis before transporting laws. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {ι Ω : Type*} [Fintype ι] [Nonempty ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {a c : ℝ} {T : ℝ≥0}
  {lo hi lo' hi' : ι → Ω → C(ℝ≥0, ℝ)}

variable
  (q : ℝ≥0 → Ω → ℝ)
  (S : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
    σ b (lo i) (hi i) (fun _ => T))
  (R : ∀ i, ReflectedPrefixEquation P (B i) (hB i) ℱ (hBa i) (hind i)
    σ b (lo' i) (hi' i) (boundedClosedExitTime q T))

set_option quotPrecheck false
local notation "X" => (fun t v i => (S i).path t v)
local notation "Y" => (fun t v i => (R i).path t v)
local notation "τ" => compactReflectedClock q T a c X
local notation "υ" => compactReflectedClock q T a c Y

/-- Compare a bounded reference array and a supplied reflected array with
a distinct artificial wall. Equality through the actual intersection
identifies the two upper-dependent compact exits and both regulators.
The supplied equation is required only through the common lower clock. -/
theorem compactClock_path_push_eq_of_contact
    (hqa : StronglyAdapted ℱ q) (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    (hq₀ : ∀ᵐ ω ∂P, 0 ≤ q 0 ω)
    (hStart : ∀ᵐ ω ∂P, ∀ i, X 0 ω i ∈ Icc a c)
    (h₀ : ∀ i, (S i).path 0 =ᵐ[P] (R i).path 0)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K L : ℝ≥0)
    (hnoise : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c, x ≠ y →
      (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (hb : LipschitzOnWith L b (Icc a c))
    (hWalls : ∀ᵐ ω ∂P, ∀ t ≤ min (τ ω) (υ ω), ∀ i,
      lo' i ω t ≤ lo i ω t ∧ hi i ω t ≤ hi' i ω t ∧
      (lo i ω t = lo' i ω t ∨ lo i ω t < X t ω i) ∧
      (hi i ω t = hi' i ω t ∨ X t ω i < hi i ω t) ∧ lo' i ω t < hi' i ω t) :
    ∀ᵐ ω ∂P, τ ω = υ ω ∧ ∀ t ≤ υ ω, ∀ i,
      X t ω i = Y t ω i ∧
        (S i).lowerPush ω t = (R i).lowerPush ω t ∧
        (S i).upperPush ω t = (R i).upperPush ω t := by
  let s := fun t v => min (q t v) (compactVectorSensor a c (X t v))
  let r := fun t v => min (q t v) (compactVectorSensor a c (Y t v))
  let w := fun t v => min (s t v) (r t v)
  let η := boundedClosedExitTime w T
  have hη (ω : Ω) : η ω = min (τ ω) (υ ω) := by
    change boundedClosedExitTime (fun t v => min (s t v) (r t v)) T ω =
      min (boundedClosedExitTime s T ω) (boundedClosedExitTime r T ω)
    simpa only [min_self] using boundedClosedExitTime_min_sensor_horizon s r T T ω
  have hST (ω : Ω) : η ω ≤ T := boundedClosedExitTime_le w T ω
  have hRT (ω : Ω) : η ω ≤ boundedClosedExitTime q T ω := by
    rw [hη]
    exact (min_le_right _ _).trans (compactReflectedClock_le_wall q T a c Y ω)
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := by
    filter_upwards [ae_all_iff.mpr (fun i => (S i).continuous_path)] with ω h
    exact continuous_pi h
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := by
    filter_upwards [ae_all_iff.mpr (fun i => (R i).continuous_path)] with ω h
    exact continuous_pi h
  have hXa : StronglyAdapted ℱ X := fun t => by
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i => ((S i).adapted t).measurable).stronglyMeasurable
  have hYa : StronglyAdapted ℱ Y := fun t => by
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i => ((R i).adapted t).measurable).stronglyMeasurable
  have hwa : StronglyAdapted ℱ w := fun t =>
    (continuous_fst.min continuous_snd).comp_stronglyMeasurable
      (((continuous_fst.min continuous_snd).comp_stronglyMeasurable
        ((hqa t).prodMk ((compactVectorSensor_continuous a c).comp_stronglyMeasurable (hXa t)))).prodMk
        ((continuous_fst.min continuous_snd).comp_stronglyMeasurable
          ((hqa t).prodMk ((compactVectorSensor_continuous a c).comp_stronglyMeasurable (hYa t)))))
  have hwc : ∀ᵐ ω ∂P, Continuous (fun t => w t ω) := by
    filter_upwards [hqc,hXc,hYc] with ω hq hx hy
    exact (hq.min ((compactVectorSensor_continuous a c).comp hx)).min
      (hq.min ((compactVectorSensor_continuous a c).comp hy))
  have hStart' : ∀ᵐ ω ∂P, ∀ i, Y 0 ω i ∈ Icc a c := by
    filter_upwards [hStart,ae_all_iff.mpr h₀] with ω h he i
    exact (he i) ▸ (h i)
  have hDomainX : ∀ᵐ ω ∂P, ∀ t ≤ η ω, ∀ i, X t ω i ∈ Icc a c := by
    filter_upwards [hqc,hXc,hq₀,hStart] with ω hq hx hq₀ hStart t ht
    exact compactReflectedClock_within hq hx hq₀ hStart t
      ((ht.trans_eq (hη ω)).trans (min_le_left _ _))
  have hDomainY : ∀ᵐ ω ∂P, ∀ t ≤ η ω, ∀ i, Y t ω i ∈ Icc a c := by
    filter_upwards [hqc,hYc,hq₀,hStart'] with ω hq hy hq₀ hStart t ht
    exact compactReflectedClock_within hq hy hq₀ hStart t
      ((ht.trans_eq (hη ω)).trans (min_le_right _ _))
  have hw := hWalls.mono fun ω h t (ht : t ≤ η ω) => h t (ht.trans_eq (hη ω))
  have hBoth (i : ι) : ∀ᵐ ω ∂P, ∀ t ≤ η ω,
      X t ω i = Y t ω i ∧
        (S i).lowerPush ω t = (R i).lowerPush ω t ∧
        (S i).upperPush ω t = (R i).upperPush ω t := by
    let S' := (S i).restrictPrefixOfContact η (Eventually.of_forall hST) (lo' i) (hi' i)
      (by
        filter_upwards [hw,(S i).lower_bound] with ω hWall hB t ht
        exact (hWall t ht i).1.trans (hB t (ht.trans (hST ω))))
      (by
        filter_upwards [hw,(S i).upper_bound] with ω hWall hB t ht
        exact (hB t (ht.trans (hST ω))).trans (hWall t ht i).2.1)
      (hw.mono fun ω hWall t ht hc => by
        rcases (hWall t ht i).2.2.1 with he | hl
        · exact hc.trans he
        · exact (hl.ne hc.symm).elim)
      (hw.mono fun ω hWall t ht hc => by
        rcases (hWall t ht i).2.2.2.1 with he | hl
        · exact hc.trans he
        · exact (hl.ne hc).elim)
    let R' := (R i).restrictPrefix η (Eventually.of_forall hRT) (lo' i) (hi' i)
      (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
    exact S'.path_push_unique_of_contact R' hwa hwc hρ K hnoise
      (hDomainX.mono fun _ h t ht => h t ht i)
      (hDomainY.mono fun _ h t ht => h t ht i) L hb (h₀ i)
      (hw.mono fun _ h t ht => (h t ht i).2.2.2.2)
  filter_upwards [ae_all_iff.mpr hBoth,hqc,hXc,hYc,hStart,hStart'] with ω h hq hx hy hX₀ hY₀
  have hp : ∀ t ≤ min (τ ω) (υ ω), X t ω = Y t ω :=
    fun t ht => funext fun i => (h i t (ht.trans_eq (hη ω).symm)).1
  have hCycle : τ ω = υ ω := le_antisymm
    (compactReflectedClock_mono_of_prefix_agreement hq hy hY₀ le_rfl le_rfl le_rfl hp)
    (compactReflectedClock_mono_of_prefix_agreement hq hx hX₀ le_rfl le_rfl le_rfl
      (fun t ht => (hp t (ht.trans_eq (min_comm _ _))).symm))
  refine ⟨hCycle,fun t ht i => h i t ?_⟩
  rw [hη,hCycle,min_self]
  exact ht

end InterlacingDiffusions.Stochastic.ScalarStartLaw
