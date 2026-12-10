module

public import InterlacingDiffusions.Stochastic.StoppedClusterVandermonde
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactLampertiRankComparison

/-! The stopped Vandermonde estimate on the original compact physical
paths, transformed only up to their interior exits. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private def orderedClusterSensor {n : ℕ} (z : Fin (n+1) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun p : Fin (n+1) × Fin (n+1) => if p.1 < p.2 then z p.2-z p.1 else 1)

private theorem continuous_orderedClusterSensor (n : ℕ) :
    Continuous (orderedClusterSensor (n := n)) := by
  apply Continuous.finset_inf'_apply Finset.univ_nonempty
  intro p _
  by_cases hp : p.1 < p.2
  · have hsub : Continuous (fun z : Fin (n+1) → ℝ => z p.2-z p.1) := by fun_prop
    simpa only [ite_eq_left hp] using hsub
  · simpa only [ite_eq_right hp] using (continuous_const : Continuous (fun _ : Fin (n+1) → ℝ => (1 : ℝ)))

private theorem orderedClusterSensor_pos {n : ℕ} {z : Fin (n+1) → ℝ}
    (hz : StrictMono z) : 0 < orderedClusterSensor z := by
  unfold orderedClusterSensor
  rw [Finset.lt_inf'_iff]
  rintro ⟨i,j⟩ _
  by_cases hij : i < j
  · simpa [hij] using sub_pos.mpr (hz hij)
  · simp [hij]

private theorem monotone_of_orderedClusterSensor_nonneg {n : ℕ} {z : Fin (n+1) → ℝ}
    (hz : 0 ≤ orderedClusterSensor z) : Monotone z := by
  intro i j hij
  rcases hij.eq_or_lt with he | hlt
  · rw [he]
  unfold orderedClusterSensor at hz
  rw [Finset.le_inf'_iff] at hz
  have h := hz (i,j) (Finset.mem_univ _)
  exact sub_nonneg.mp (by simpa [hlt] using h)

/-- The Vandermonde of the original surviving compact cluster in
Lamperti coordinates grows in expectation by at most a bounded
exponential. The arbitrary continuation after an actual chart exit
does not enter the surviving payoff. -/
theorem compactLamperti_cluster_killed_vandermonde {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω, B j t ω-B j s ω))
        inferInstance) (ℱ s) P)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c l u : ℝ} (hc : c ∈ I) (hseg : Icc l u ⊆ I)
    {β : ℝ → ℝ} {C M : ℝ≥0} (hβ : LipschitzWith C β) (hM : ∀ x, |β x| ≤ (M : ℝ))
    (hβeq : ∀ z ∈ Icc l u, β (scalarLampertiPrimitive a c z) =
      scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) z)
    (x : interiorStrictChamber (Ioo l u) (n+1))
    {Tcap T : ℝ≥0} (hT : 0 < T) (hTC : T < Tcap)
    (S : ∀ i, ScalarStoppedPrefixSDE P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun z => Real.sqrt (2 * a z)) b l u (x.val i) Tcap)
    (D : ℝ≥0) (hD : ∀ i, ∀ᵐ ω ∂P, ∀ t, ‖(S i).noise t ω‖ ≤ (D : ℝ)) :
    let φ := scalarLampertiPrimitive a c
    let X (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := (S i).path t ω
    (∫⁻ ω, {ω | ∀ t ≤ T, X t ω ∈ interiorStrictChamber (Ioo l u) (n+1)}.indicator
      (fun ω => ENNReal.ofReal (vandermonde (fun i => φ (X T ω i)))) ω ∂P) ≤
      ENNReal.ofReal (Real.exp ((clusterPairCount (n+1) : ℝ)*C*(T : ℝ))) *
        ENNReal.ofReal (vandermonde (fun i => φ (x.val i))) := by
  intro φ X
  let y (i : Fin (n+1)) := φ (x.val i)
  have hφ := R.lampertiPrimitive_strictMonoOn hc
  have hx (i : Fin (n+1)) : x.val i ∈ I := hseg (Ioo_subset_Icc_self (x.property.2 i))
  have hlu := ((x.property.2 0).1.trans (x.property.2 0).2).le
  have hl := hseg ⟨le_rfl,hlu⟩
  have hu := hseg ⟨hlu,le_rfl⟩
  have hy : StrictMono y := fun i j hij => hφ (hx i) (hx j) (x.property.1 hij)
  have hyBox (i : Fin (n+1)) : y i ∈ Ioo (φ l) (φ u) :=
    ⟨hφ hl (hx i) (x.property.2 i).1,hφ (hx i) hu (x.property.2 i).2⟩
  obtain ⟨V,hVa,hVc,hVE⟩ := exists_bounded_brownian_additive_equation hB ℱ hBa hind hβ hM y
  obtain ⟨Y,hYa,hYc,hYeq⟩ := exists_everywhereContinuous_adapted_version
    (fun N _ => hNull N) hVa hVc y
  let sensor (z : Fin (n+1) → ℝ) : ℝ :=
    min (compactVectorSensor (φ l) (φ u) z) (orderedClusterSensor z)
  have hsC : Continuous sensor :=
    (compactVectorSensor_continuous _ _).min (continuous_orderedClusterSensor n)
  let q (t : ℝ≥0) (ω : Ω) := sensor (Y t ω)
  let ρ := boundedClosedExitTime q T
  have hqA : StronglyAdapted ℱ q := fun t => hsC.comp_stronglyMeasurable (hYa t)
  have hqC (ω : Ω) : Continuous (fun t => q t ω) := hsC.comp (hYc ω)
  have hρ := boundedClosedExitTime_isStoppingTime_of_continuous ℱ q hqA hqC T
  have hρT (ω : Ω) : ρ ω ≤ T := boundedClosedExitTime_le q T ω
  have hStart : ∀ᵐ ω ∂P, Y 0 ω = y := by
    filter_upwards [hYeq,hVE] with ω hY he
    exact (hY 0).trans he.1
  have hGeo : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω,
      (∀ i, Y t ω i ∈ Icc (φ l) (φ u)) ∧ Monotone (Y t ω) := by
    filter_upwards [hStart] with ω h0 t ht
    have hi : 0 ≤ q 0 ω := by
      change 0 ≤ sensor (Y 0 ω)
      rw [h0]
      exact le_min ((compactVectorSensor_pos_iff.mpr hyBox).le)
        ((orderedClusterSensor_pos hy).le)
    have hp := closedExit_sensor_nonneg_through q T ω (hqC ω) hi t ht
    exact ⟨compactVectorSensor_nonneg_iff.mp (le_min_iff.mp hp).1,
      monotone_of_orderedClusterSensor_nonneg (le_min_iff.mp hp).2⟩
  let d (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := β (Y t ω i)
  have hDI (i : Fin (n+1)) : ∀ᵐ ω ∂P,
      IntegrableOn (fun r : ℝ => d r.toNNReal ω i) (Ioc 0 (ρ ω : ℝ)) volume :=
    Eventually.of_forall fun ω => (hβ.continuous.comp
      (((continuous_apply i).comp (hYc ω)).comp continuous_real_toNNReal)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
  have hYE : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i, Y t ω i-Y 0 ω i -
      (∫ r in Ioc (0 : ℝ) (t : ℝ), d r.toNNReal ω i) = B i t ω-B i 0 ω := by
    filter_upwards [hYeq,hVE] with ω hY he t _ i
    have heq := he.2 i 0 t bot_le
    simp only [NNReal.coe_zero,intervalIntegral.integral_of_le t.coe_nonneg] at heq
    simp only [hY,d]
    linarith only [heq]
  have hPair : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i j, i < j →
      d t ω j-d t ω i ≤ (C : ℝ)*(Y t ω j-Y t ω i) := by
    filter_upwards [hGeo] with ω ho t ht i j hij
    have h := hβ.dist_le_mul (Y t ω j) (Y t ω i)
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ((ho t ht).2 hij.le))] at h
    exact (le_abs_self _).trans h
  have hBound := lintegral_vandermonde_le_exp_of_unit_prefix hNull B hB hBa hind hcross hjoint
    T ρ hρ hρT Y d hYa (Eventually.of_forall hYc) hDI hYE (φ l) (φ u)
    (hGeo.mono fun _ h t ht => (h t ht).1) (hGeo.mono fun _ h t ht => (h t ht).2)
    C hPair y hStart
  refine le_trans (lintegral_mono_ae ?_) hBound
  have hPrefix (i : Fin (n+1)) := lamperti_additive_prefix_match R hc (x.property.2 i).1
    (x.property.2 i).2 hseg (hT.trans hTC) (S i) D (hD i) hβ hβeq
    (fun t ω => V t ω i) (hVc.mono fun _ hh => (continuous_apply i).comp hh)
    (hVE.mono fun _ h => ⟨congrFun h.1 i,fun s t hst _ => h.2 i s t hst⟩)
  filter_upwards [hYeq,ae_all_iff.mpr hPrefix] with ω hRep hp
  let E : Set Ω := {v | ∀ t ≤ T, X t v ∈ interiorStrictChamber (Ioo l u) (n+1)}
  change E.indicator (fun v => ENNReal.ofReal (vandermonde (fun i => φ (X T v i)))) ω ≤
    ({v | ρ v = T} : Set Ω).indicator (fun v => ENNReal.ofReal (vandermonde (Y T v))) ω
  by_cases hStay : ω ∈ E
  · change ∀ t ≤ T, X t ω ∈ interiorStrictChamber (Ioo l u) (n+1) at hStay
    have hS (i : Fin (n+1)) : T < scalarInteriorExit (S i).path l u Tcap ω :=
      (scalarInteriorExit_survives_iff (S i).path l u hTC ω ((S i).continuous_path ω)).2
        (fun t ht => (hStay t ht).2 i)
    have hRead (t : ℝ≥0) (ht : t ≤ T) (i : Fin (n+1)) : Y t ω i = φ (X t ω i) :=
      (congrFun (hRep t) i).trans ((hp i).1 t (ht.trans (hS i).le))
    have hq (t : ℝ≥0) (ht : t ≤ T) : 0 < q t ω := by
      have hphys := hStay t ht
      have hi (i : Fin (n+1)) : X t ω i ∈ I := hseg (Ioo_subset_Icc_self (hphys.2 i))
      change 0 < sensor (Y t ω)
      refine lt_min (compactVectorSensor_pos_iff.mpr fun i => ?_) (orderedClusterSensor_pos ?_)
      · rw [hRead t ht i]
        exact ⟨hφ hl (hi i) (hphys.2 i).1,hφ (hi i) hu (hphys.2 i).2⟩
      · intro i j hij
        rw [hRead t ht i,hRead t ht j]
        exact hφ (hi i) (hi j) (hphys.1 hij)
    have hρeq : ρ ω = T := by
      apply le_antisymm (hρT ω)
      by_contra! h
      exact (not_le_of_gt (hq _ (hρT ω))) (boundedClosedExitTime_touch q T ω (hqC ω) h)
    rw [indicator_of_mem (show ω ∈ E from hStay),
      indicator_of_mem (show ω ∈ ({v | ρ v = T} : Set Ω) from hρeq)]
    rw [show Y T ω = fun i => φ (X T ω i) from funext (hRead T le_rfl)]
  · rw [indicator_of_notMem hStay]
    exact bot_le

end InterlacingDiffusions.Stochastic.ScalarStartLaw
