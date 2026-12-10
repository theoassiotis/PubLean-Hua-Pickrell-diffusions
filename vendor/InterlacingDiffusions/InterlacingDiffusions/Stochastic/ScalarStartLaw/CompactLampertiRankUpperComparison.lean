module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactLampertiRankComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianEulerUpperSurvival

/-! Upper measure comparison for the actual physical diffusion ranks killed
at their compact chart boundary or first collision. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions.Analysis
open scoped NNReal ENNReal BigOperators

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The unweighted physical chart-killed terminal law, pushed through Lamperti,
is bounded by a fixed multiple of the unweighted additive Brownian chart-killed law.
The multiplier is independent of the start within this chart. -/
theorem compactLamperti_rank_killed_terminalMeasure_upper {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hInd : iIndepFun (fun (j : Fin r) ω s => B j s ω) P)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c l u : ℝ} (hc : c ∈ I) (hlu : l ≤ u) (hseg : Icc l u ⊆ I)
    {β : ℝ → ℝ} {L M : ℝ≥0} (hβ : LipschitzWith L β) (hM : ∀ x, |β x| ≤ (M : ℝ))
    (hβeq : ∀ z ∈ Icc l u, β (scalarLampertiPrimitive a c z) =
      scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) z)
    (x : Fin r → ℝ) (hx : ∀ i, x i ∈ Ioo l u) {Tcap T : ℝ≥0} (hT : 0 < T) (hTC : T < Tcap)
    (S : ∀ i, ScalarStoppedPrefixSDE P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun z => Real.sqrt (2 * a z)) b l u (x i) Tcap)
    (D : ℝ≥0) (hD : ∀ i, ∀ᵐ ω ∂P, ∀ t, ‖(S i).noise t ω‖ ≤ (D : ℝ)) :
    let φ := scalarLampertiPrimitive a c
    let X (t : ℝ≥0) (ω : Ω) (i : Fin r) := (S i).path t ω
    let Z (t : ℝ≥0) (ω : Ω) (i : Fin r) := φ (x i) + B i t ω - B i 0 ω
    let Φ (z : Fin r → ℝ) (i : Fin r) := retractCoefficient φ l u hlu (z i)
    (openSurvivalTerminalMeasure P X (interiorStrictChamber (Ioo l u) r) T (fun _ => 1)).map Φ ≤
      ENNReal.ofReal (Real.exp ((r : ℝ) *
        ((M : ℝ) * (φ u - φ l) + (L : ℝ) * T + (M : ℝ)^2 / 2 * T))) •
        openSurvivalTerminalMeasure P Z (interiorStrictChamber (Ioo (φ l) (φ u)) r) T (fun _ => 1) := by
  classical
  let φ := scalarLampertiPrimitive a c
  let X (t : ℝ≥0) (ω : Ω) (i : Fin r) := (S i).path t ω
  let Φ (z : Fin r → ℝ) (i : Fin r) := retractCoefficient φ l u hlu (z i)
  let U := interiorStrictChamber (Ioo (φ l) (φ u)) r
  let V := interiorStrictChamber (Ioo l u) r
  have hXM (t : ℝ≥0) : AEMeasurable (X t) P := (Measurable.of_eval fun i =>
    (((S i).adapted t).mono (ℱ.le t)).measurable).aemeasurable
  have hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := ae_of_all _ fun ω =>
    continuous_pi fun i => (S i).continuous_path ω
  have hΦ : Continuous Φ := continuous_pi fun i =>
    (retractCoefficient_uniformContinuous hlu ((R.lampertiPrimitive_contDiffOn hc).continuousOn.mono hseg)).continuous.comp
      (continuous_apply i)
  obtain ⟨Y,hYa,hYc,hYeq⟩ := exists_bounded_brownian_additive_equation hB ℱ hBa hind hβ hM (fun i => φ (x i))
  have hYeq' : ∀ᵐ ω ∂P, Y 0 ω = (fun i => φ (x i)) ∧ ∀ i s t, s ≤ t → t ≤ T →
      Y t ω i - Y s ω i = B i t ω - B i s ω + ∫ q in (s : ℝ)..(t : ℝ), β (Y q.toNNReal ω i) :=
    hYeq.mono fun _ h => ⟨h.1, fun i s t hs _ => h.2 i s t hs⟩
  have hPrefix (i : Fin r) := lamperti_additive_prefix_match R hc (hx i).1 (hx i).2 hseg (hT.trans hTC)
    (S i) D (hD i) hβ hβeq (fun t ω => Y t ω i) (hYc.mono fun _ hh => (continuous_apply i).comp hh)
    (hYeq.mono fun _ h => ⟨congrFun h.1 i, fun s t hs _ => h.2 i s t hs⟩)
  have hMono : StrictMonoOn φ I := by
    apply strictMonoOn_of_deriv_pos R.ordConnected.convex (R.lampertiPrimitive_contDiffOn hc).continuousOn
    intro z hz
    rw [(R.hasDerivAt_lampertiPrimitive hc (interior_subset hz)).deriv]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) (R.positive z (interior_subset hz))))
  have hYM (t : ℝ≥0) : AEMeasurable (Y t) P := ((hYa t).mono (ℱ.le t)).aemeasurable
  have hDisplacement (y : Fin r → ℝ) (hy : y ∈ U) (i : Fin r) :
      |y i - φ (x i)| ≤ φ u - φ l := by
    have hl : l ∈ I := hseg ⟨le_rfl, hlu⟩
    have hu : u ∈ I := hseg ⟨hlu, le_rfl⟩
    have hi : x i ∈ I := hseg (Ioo_subset_Icc_self (hx i))
    have hiL := hMono hl hi (hx i).1
    have hiU := hMono hi hu (hx i).2
    have hyL := (hy.2 i).1
    have hyU := (hy.2 i).2
    exact abs_le.mpr ⟨by linarith only [hiU,hyL], by linarith only [hiL,hyU]⟩
  have hCompare := brownianEuler_open_survival_terminalMeasure_upper hB ℱ hBa hind hInd
    hβ hM (fun i => φ (x i)) hT Y hYM hYc hYeq'
    (isOpen_interiorStrictChamber isOpen_Ioo r : IsOpen U) (φ u - φ l) hDisplacement
  have hEqual : openSurvivalTerminalMeasure P Y U T (fun _ => 1) =
      (openSurvivalTerminalMeasure P X V T (fun _ => 1)).map Φ := by
    ext E hE
    let H : (Fin r → ℝ) → ℝ≥0∞ := E.indicator 1
    have hH : Measurable H := measurable_const.indicator hE
    rw [← lintegral_indicator_one hE, ← lintegral_indicator_one hE]
    change (∫⁻ z, H z ∂openSurvivalTerminalMeasure P Y U T (fun _ => 1)) =
      ∫⁻ z, H z ∂(openSurvivalTerminalMeasure P X V T (fun _ => 1)).map Φ
    rw [lintegral_openSurvivalTerminalMeasure P Y T hYM hYc
      (isOpen_interiorStrictChamber isOpen_Ioo r) _ aemeasurable_const H hH,
      lintegral_map hH hΦ.measurable]
    change _ = ∫⁻ z, (H ∘ Φ) z ∂openSurvivalTerminalMeasure P X V T (fun _ => 1)
    rw [lintegral_openSurvivalTerminalMeasure P X T hXM hX
      (isOpen_interiorStrictChamber isOpen_Ioo r) _ aemeasurable_const _ (hH.comp hΦ.measurable)]
    simp only [one_mul]
    apply lintegral_congr_ae
    filter_upwards [ae_all_iff.mpr hPrefix] with ω hp
    have hGeom : (∀ t ≤ T, Y t ω ∈ U) ↔ ∀ t ≤ T, X t ω ∈ V := by
      have hPhysical (i : Fin r) := scalarInteriorExit_survives_iff (S i).path l u hTC ω ((S i).continuous_path ω)
      have hConvert (h : ∀ i, T < scalarInteriorExit (S i).path l u Tcap ω) (t : ℝ≥0) (ht : t ≤ T) :
          (Y t ω ∈ U) ↔ X t ω ∈ V := by
        have hEq (i : Fin r) : Y t ω i = φ (X t ω i) := (hp i).1 t (ht.trans (h i).le)
        have hX (i : Fin r) : X t ω i ∈ Ioo l u := (hPhysical i).1 (h i) t ht
        have hY (i : Fin r) : Y t ω i ∈ Ioo (φ l) (φ u) := ((hp i).2 T hTC).2 (h i) t ht
        have hI (i : Fin r) : X t ω i ∈ I := hseg (Ioo_subset_Icc_self (hX i))
        change (StrictMono (Y t ω) ∧ _) ↔ (StrictMono (X t ω) ∧ _)
        constructor
        · rintro ⟨hm,_⟩
          refine ⟨fun i j hij => ?_,hX⟩
          have hc := hm hij
          rw [hEq i,hEq j] at hc
          exact lt_of_not_ge (fun hge => not_le_of_gt hc (hMono.monotoneOn (hI j) (hI i) hge))
        · rintro ⟨hm,_⟩
          refine ⟨fun i j hij => ?_,hY⟩
          rw [hEq i,hEq j]
          exact hMono (hI i) (hI j) (hm hij)
      constructor
      · intro h t ht
        have hSurv (i : Fin r) := ((hp i).2 T hTC).1 (fun s hs => (h s hs).2 i)
        exact (hConvert hSurv t ht).1 (h t ht)
      · intro h t ht
        have hSurv (i : Fin r) := (hPhysical i).2 (fun s hs => (h s hs).2 i)
        exact (hConvert hSurv t ht).2 (h t ht)
    let A : Set Ω := {ω | ∀ t ≤ T, X t ω ∈ V}
    let C : Set Ω := {ω | ∀ t ≤ T, Y t ω ∈ U}
    change C.indicator (fun p => H (Y T p)) ω = A.indicator (fun p => (H ∘ Φ) (X T p)) ω
    by_cases hLive : ω ∈ A
    · have hCLive : ω ∈ C := hGeom.mpr hLive
      rw [indicator_of_mem hCLive, indicator_of_mem hLive]
      congr 1
      funext i
      change Y T ω i = retractCoefficient φ l u hlu (X T ω i)
      rw [retractCoefficient_eq hlu (Ioo_subset_Icc_self ((hLive T le_rfl).2 i))]
      apply (hp i).1
      exact ((scalarInteriorExit_survives_iff (S i).path l u hTC ω ((S i).continuous_path ω)).2
        (fun t ht => (hLive t ht).2 i)).le
    · have hCDead : ω ∉ C := fun h => hLive (hGeom.mp h)
      rw [indicator_of_notMem hCDead, indicator_of_notMem hLive]
  rw [hEqual] at hCompare
  exact hCompare

end InterlacingDiffusions.Stochastic.ScalarStartLaw
