module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularRandomInitialFibre
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularContactNull
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBlockYDoob

/-! Strict joint states and their actual support at deterministic
restarts for two regular reflecting endpoints. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
open ScalarStartLaw ScalarTwoRegularSiegmundFamily

/-- The strict joint starts with both rows in the interior, within the
closed two-regular live carrier. -/
def twoRegularUnequalStrictStates (l u : ℝ) (n : ℕ) :
    Set (twoRegularUnequalBlockLiveSet l u (n+1)) :=
  {z | z.val.1 ∈ interiorStrictChamber (Ioo l u) (n+2) ∧ z.val.2 ∈ strictFibre z.val.1}

theorem measurableSet_twoRegularUnequalStrictStates (l u : ℝ) (n : ℕ) :
    MeasurableSet (twoRegularUnequalStrictStates l u n) := by
  let S := twoRegularUnequalBlockLiveSet l u (n+1)
  have hX (i : Fin (n+2)) : Measurable (fun z : S => z.val.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_subtype_coe)
  have hY (i : Fin (n+1)) : Measurable (fun z : S => z.val.2 i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_subtype_coe)
  have hf : MeasurableSet {z : S | z.val.2 ∈ strictFibre z.val.1} := by
    have he : {z : S | z.val.2 ∈ strictFibre z.val.1} =
        ⋂ i : Fin (n+1), {z | z.val.1 i.castSucc < z.val.2 i ∧ z.val.2 i < z.val.1 i.succ} := by
      ext z
      rw [mem_iInter]
      rfl
    rw [he]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_lt (hX i.castSucc) (hY i)).inter (measurableSet_lt (hY i) (hX i.succ))
  exact ((measurable_fst.comp measurable_subtype_coe)
    (isOpen_interiorStrictChamber isOpen_Ioo (n+2)).measurableSet).inter hf

/-- Every live strict joint state has the deterministic fibre
representation of the regular-wall restart theorem. -/
theorem exists_twoRegularStrictFibrePair_eq_of_mem {l u : ℝ} {n : ℕ}
    {z : twoRegularUnequalBlockLiveSet l u (n+1)}
    (hz : z ∈ twoRegularUnequalStrictStates l u n) :
    ∃ (x : interiorStrictChamber (Ioo l u) (n+2)) (y : StrictUnequalInitialFibre x),
      twoRegularStrictFibrePair x y = z := by
  let x : interiorStrictChamber (Ioo l u) (n+2) := ⟨z.val.1,hz.1⟩
  let y : StrictUnequalInitialFibre x := ⟨z.val.2,hz.2⟩
  exact ⟨x,y,Subtype.ext rfl⟩

/-- The actual normalized two-wall fibre is supported on strict joint
starts with the upper coordinates in the interior. -/
theorem ae_twoRegularUnequalNormalizedLink_strict {a b : ℝ → ℝ} {l u c : ℝ} {n : ℕ}
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hc : c ∈ Ioo l u)
    (h : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞) (hh : Measurable h)
    (x : interiorStrictChamber (Ioo l u) (n+2)) :
    ∀ᵐ z ∂actualTwoRegularUnequalNormalizedLink a b l u c n h x,
      z ∈ twoRegularUnequalStrictStates l u n := by
  rw [← map_twoRegularInitialFibreMeasure x R hc h hh]
  exact (ae_map_iff (measurableEmbedding_twoRegularStrictFibrePair x).measurable.aemeasurable
      (measurableSet_twoRegularUnequalStrictStates l u n)).2
    (ae_of_all _ fun y => ⟨x.property,y.property⟩)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {W : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind W) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c : ℝ} {E : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily W.diffusion W.dualDrift E hB ℱ hBa hind) (hc : c ∈ Ioo l u)
  {n : ℕ}
  (rate : ℝ) (h : interiorStrictChamber (Ioo l u) (n+1) → ℝ≥0∞) (hh : Measurable h)

local notation "Live" => twoRegularUnequalBlockLiveSet l u (n+1)
local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "Qh" => F.actualTwoRegularUnequalYDoobKernel (n := n+1) hlu hNull L hb R G hc
local notation "η" => fellerDoobEigenvalue rate

include hh in
/-- At positive times the two-regular joint determinant puts no mass on
moving contact hyperplanes. -/
theorem actualTwoRegularUnequalYDoobKernel_ae_unequalCrossCoordinates
    {t : ℝ≥0} (ht : 0 < t) (z : Live) (i : Fin (n+2)) (j : Fin (n+1)) :
    ∀ᵐ r ∂Qh t (η t) h z, r.val.1 i ≠ r.val.2 j := by
  rw [F.actualTwoRegularUnequalYDoobKernel_apply hlu hNull L hb R G hc t rate h hh]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  rw [F.actualTwoRegularUnequalSemigroupKernel_pos hlu hNull L hb R G hc t ht]
  apply ae_of_ae_map (f := (Subtype.val : Live → Pair))
    (p := fun r : Pair => r.1 i ≠ r.2 j) measurable_subtype_coe.aemeasurable
  rw [F.map_actualTwoRegularUnequalBlockKernel_apply hlu hNull L hb R G hc ⟨t,ht⟩ z]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  apply ae_restrict_of_ae
  simpa only [Measure.volume_eq_prod,volume_pi] using
    ae_volume_unequalCrossCoordinates (n+2) (n+1) i j

include hh in
/-- The actual two-regular Doob transition at positive elapsed time
places every starting law on the strict joint restart carrier. -/
theorem actualTwoRegularUnequalYDoobKernel_mixture_ae_strict_jointState
    {t : ℝ≥0} (ht : 0 < t) (ν : Measure Live) :
    ∀ᵐ z ∂Qh t (η t) h ∘ₘ ν, z ∈ twoRegularUnequalStrictStates l u n := by
  apply Measure.ae_comp_of_ae_ae (measurableSet_twoRegularUnequalStrictStates l u n)
  apply ae_of_all
  intro z
  have hTop := F.actualTwoRegularUnequalYDoobKernel_ae_upper_strictInterior hlu hNull L hb R G hc
    ht rate h hh z
  have hNo : ∀ᵐ r ∂Qh t (η t) h z, ∀ (i : Fin (n+2)) (j : Fin (n+1)), r.val.1 i ≠ r.val.2 j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      actualTwoRegularUnequalYDoobKernel_ae_unequalCrossCoordinates F hlu hNull L hb R G hc
        rate h hh ht z i j
  filter_upwards [hTop,hNo] with r hr hn
  exact ⟨hr,fun i => ⟨lt_of_le_of_ne (r.property.1 i).1 (hn i.castSucc i),
    lt_of_le_of_ne (r.property.1 i).2 (hn i.succ i).symm⟩⟩

end InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
