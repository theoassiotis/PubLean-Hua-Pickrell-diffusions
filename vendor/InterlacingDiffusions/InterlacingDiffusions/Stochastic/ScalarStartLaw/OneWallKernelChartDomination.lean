module

public import InterlacingDiffusions.Stochastic.FellerOneWallChart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallSpeedPairMeasure
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedDensity

/-! Domination of a compact killed chart by the fully reflected chart
with the same coefficients. This gives absolute continuity of a
one-wall killed kernel even when its opposite endpoint is regular. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
  (hlu : l < u) (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))

/-- The compact one-wall killed row is the restriction of the same-basis
fully reflecting row to paths surviving the opposite artificial wall. -/
theorem compactScalarOneWallKernel_le_ambientReflectedTimeKernel (isLower : Bool)
    (C : ∀ x : Icc l u, CompactScalarOneWallSolution P B hB ℱ hBa hind
      (fun z => Real.sqrt (2 * a z)) b isLower l u (fun _ => x.val))
    (x : Icc l u) (t : ℝ≥0) :
    compactScalarOneWallKernel C x t ≤ F.ambientReflectedTimeKernel hlu hNull L hb t x.val := by
  let σ (r : ℝ) := Real.sqrt (2 * a r)
  let σe := retractCoefficient σ l u hlu.le
  let be := retractCoefficient b l u hlu.le
  obtain ⟨Lσ,hσ,hbc⟩ := noise_and_drift_lipschitz hlu L hb E
  obtain ⟨Cσ,hσe,hσeq,hσb⟩ := bounded_lipschitz_drift_extension_Icc σ l u hlu.le Lσ hσ
  obtain ⟨Cb,hbe,hbeq,hbb⟩ := bounded_lipschitz_drift_extension_Icc b l u hlu.le L hbc
  let T := t+1
  have ht : t < T := lt_add_of_pos_right _ (by norm_num)
  obtain ⟨Z,hZ⟩ := F.exists_picardAgreement hlu hNull L Lσ Cσ Cb hσe hbe hσb hbb T
  rw [compactScalarOneWallKernel_eq_guarded C Z hlu.le Lσ L hσ hbc
    hσeq hbeq x t ht]
  calc
    _ ≤ P.map ((Z x).solution.path t) :=
      Measure.map_mono Measure.restrict_le_self (((Z x).solution.adapted t).mono (ℱ.le t)).measurable
    _ = F.ambientReflectedTimeKernel hlu hNull L hb t x.val := by
      change P.map ((Z x).solution.path t) =
        (F.reflectedTimeLaw hlu t (projIcc l u hlu.le x.val)).map Subtype.val
      rw [projIcc_of_mem hlu.le x.property,F.map_reflectedTimeLaw_coe]
      exact Measure.map_congr ((hZ x).mono fun _ h => h t ht.le)

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

include R D hNull hb hρ hNoise in
/-- Every genuine one-wall killed row at positive time is absolutely
continuous, without a Feller nonarrival hypothesis at the opposite end.
The fully reflecting comparison only uses the finite compact charts. -/
theorem law_absolutelyContinuous_volumeRestrict_of_positive {t : ℝ≥0} (ht : 0 < t)
    (x : ↑(insert wall I : Set ℝ)) : F.law x t ≪ (volume : Measure ℝ).restrict I := by
  apply Measure.AbsolutelyContinuous.mk
  intro U hU h0
  rw [F.law_apply_eq_iSup_chart R D L hb hρ hNoise x t hU]
  refine le_antisymm (iSup_le fun n => le_of_eq ?_) bot_le
  by_cases hCap : t < scalarInteriorHorizon n
  · by_cases hx : x.val ∈ Icc (W.lower n) (W.upper n)
    · rw [oneWallLifetimeChartLaw_eq_of_mem F.charts n (x.val,t) hx hCap]
      have hl := W.lower_lt_upper n
      have hInterior : Ioo (W.lower n) (W.upper n) ⊆ I := by
        intro r hr
        refine W.chart_subset n ⟨Ioo_subset_Icc_self hr,?_⟩
        rw [mem_singleton_iff]
        cases isLower
        · exact ne_of_lt hr.2
        · exact ne_of_gt hr.1
      let R₀ : ScalarDiffusionRegularOn a b (Ioo (W.lower n) (W.upper n)) :=
        ⟨isOpen_Ioo,ordConnected_Ioo,R.diffusion.mono hInterior,
          fun r hr => R.positive r (hInterior hr),R.drift.mono hInterior⟩
      obtain ⟨E⟩ := W.exists_twoRegularExtension_of_bcPlus R D n
      obtain ⟨G⟩ := exists_scalarTwoRegularSiegmundFamily hB ℱ hBa hind
        (fun N _ hN => hNull N hN) E hl
      have hDom := G.compactScalarOneWallKernel_le_ambientReflectedTimeKernel hl hNull L
        (hb.mono hInterior) isLower (F.charts n) ⟨x.val,hx⟩ t
      apply hDom.absolutelyContinuous
      rw [G.ambientReflectedTimeKernel_eq_reflectedLebesgueDensity hl hNull L
        (hb.mono hInterior) R₀ ht]
      exact withDensity_absolutelyContinuous _ _
        ((Measure.restrict_mono_set volume hInterior).absolutelyContinuous h0)
    · rw [oneWallLifetimeChartLaw_apply F.charts n (x.val,t) hU]
      simp only [oneWallLifetimeChartClock,dite_eq_right hx,not_lt_zero,and_false,ofPred_false,measure_empty]
  · rw [oneWallLifetimeChartLaw_apply F.charts n (x.val,t) hU]
    have he : {ω | oneWallLifetimeChartPath F.charts n x.val t ω ∈ U ∧
        t < oneWallLifetimeChartClock F.charts n x.val ω} = ∅ := by
      ext ω
      exact iff_false_intro fun hw => hCap
        (hw.2.trans_le (oneWallLifetimeChartClock_le_horizon F.charts n x.val ω))
    rw [he,measure_empty]

/-- Absolute continuity against physical speed holds at every positive-time
start, including the reflecting endpoint. -/
theorem realTimeKernel_absolutelyContinuous_speed_of_positive {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    F.realTimeKernel hNull R D L hb hρ hNoise t x ≪ scalarSpeedMeasure a b I c k := by
  change F.realStartKernel hNull R D L hb hρ hNoise (x,t) ≪ scalarSpeedMeasure a b I c k
  by_cases hx : x ∈ insert wall I
  · rw [F.realStartKernel_apply_of_mem hNull R D L hb hρ hNoise (x,t) hx]
    exact (F.law_absolutelyContinuous_volumeRestrict_of_positive R D hNull L hb hρ hNoise ht ⟨x,hx⟩).trans
      (volume_restrict_absolutelyContinuous_scalarSpeedMeasure R hc hk)
  · rw [F.realStartKernel_apply_of_notMem hNull R D L hb hρ hNoise (x,t) hx]
    exact fun _ _ => rfl


end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
