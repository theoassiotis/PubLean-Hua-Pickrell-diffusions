module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactLampertiRankUpperComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonCanonicalTerminalReference
public import InterlacingDiffusions.Kernel.LampertiChartTerminalTest
public import InterlacingDiffusions.Analysis.ConfluentLampertiWeight

/-! Bounds for terminal Doob weights on paths killed upon leaving an
interior Lamperti chart. -/

@[expose] public section
noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory InterlacingDiffusions.Analysis
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedBrownianDriverMeasure_probability

local notation:max "ΩB" n:max => ConstructedBrownianDriverSpace (Fin n)
local notation:max "PB" n:max => constructedBrownianDriverMeasure (Fin n)
local notation:max "BB" n:max => constructedBrownianDriver (Fin n)
local notation:max "ℱB" n:max => constructedBrownianDriverFiltration (Fin n)

private theorem openSurvivalTerminalMeasure_withDensity_map
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (X : ℝ≥0 → Ω → Fin n → ℝ) {V : Set (Fin n → ℝ)} (hV : IsOpen V) (T : ℝ≥0)
    (hX : ∀ t, Measurable (X t)) (hCont : ∀ ω, Continuous (fun t => X t ω))
    {Φ : (Fin n → ℝ) → Fin n → ℝ} (hΦ : Measurable Φ)
    {G : (Fin n → ℝ) → ℝ≥0∞} (hG : Measurable G)
    (w : Ω → ℝ≥0∞) (hw : ∀ ω ∈ openPathSurvival V X T, w ω = G (Φ (X T ω))) :
    (openSurvivalTerminalMeasure P X V T w).map Φ =
      ((openSurvivalTerminalMeasure P X V T (fun _ => 1)).map Φ).withDensity G := by
  let S := openPathSurvival V X T
  have hS : MeasurableSet S := measurableSet_openPathSurvival hV X T (fun t _ => hX t) hCont
  have hW : S.indicator w = (S.indicator (fun _ => 1)) * (G ∘ Φ ∘ X T) := by
    funext ω
    by_cases hω : ω ∈ S
    · simp only [Pi.mul_apply, indicator_of_mem hω, one_mul, comp_apply, hw ω hω]
    · simp only [Pi.mul_apply, indicator_of_notMem hω, zero_mul]
  unfold openSurvivalTerminalMeasure
  change ((P.withDensity (S.indicator w)).map (X T)).map Φ =
    (((P.withDensity (S.indicator (fun _ => 1))).map (X T)).map Φ).withDensity G
  rw [Measure.map_map hΦ (hX T), Measure.map_map hΦ (hX T), hW,
    withDensity_mul _ (measurable_const.indicator hS) (hG.comp (hΦ.comp (hX T))),
    map_withDensity_observable _ _ _ (hΦ.comp (hX T)) hG]

/-- A terminal Borel weight (G) on Brownian chart survivors is bounded
by the unrestricted Gaussian Dyson transition whenever (G) is bounded
there by a multiple of the exact Vandermonde Doob weight. -/
theorem canonicalBrownian_chart_terminalWeight_le_gaussianDyson
    {N : ℕ} (y : StrictY (N+1)) (T : ℝ≥0) {U : Set (Fin (N+1) → ℝ)}
    (hU : IsOpen U) (hStrict : U ⊆ strictChamber (N+1))
    (G : (Fin (N+1) → ℝ) → ℝ≥0∞) (hG : Measurable G) (C : ℝ≥0∞)
    (hBound : ∀ z ∈ U, G z ≤ C * ENNReal.ofReal (vandermonde z / vandermonde y.val)) :
    let Z (t : ℝ≥0) (ω : ΩB (N+1)) (i : Fin (N+1)) := y.val i + BB (N+1) i t ω - BB (N+1) i 0 ω
    (openSurvivalTerminalMeasure (PB (N+1)) Z U T (fun _ => 1)).withDensity G ≤
      C • (gaussianDyson (N+1) T y).map Subtype.val := by
  let n := N+1
  let P := PB n
  let Z (t : ℝ≥0) (ω : ΩB n) (i : Fin n) := y.val i + BB n i t ω - BB n i 0 ω
  let X := canonicalBrownianDysonRawPath y
  let S := openPathSurvival U Z T
  let S₀ := canonicalBrownianDysonSurvival y T
  let w (ω : ΩB n) := ENNReal.ofReal (vandermonde (X T ω) / vandermonde y.val)
  have hB (i : Fin n) := (constructedBrownianDrivers_contract (Fin n)).1 i
  have hBm (i : Fin n) (t : ℝ≥0) : Measurable (BB n i t) :=
    (((constructedBrownianDrivers_contract (Fin n)).2.1 i t).mono ((ℱB n).le t)).measurable
  have hZM (t : ℝ≥0) : AEMeasurable (Z t) P :=
    (Measurable.of_eval fun i => (measurable_const.add (hBm i t)).sub (hBm i 0)).aemeasurable
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
    filter_upwards [ae_all_iff.mpr fun i => (hB i).cont] with ω hω
    exact continuous_pi fun i => (continuous_const.add (hω i)).sub continuous_const
  have hXZ : ∀ᵐ ω ∂P, ∀ t, Z t ω = X t ω := by
    filter_upwards [ae_all_iff.mpr fun i => (hB i).eval_zero_ae_eq_zero] with ω h₀ t
    funext i
    change y.val i + BB n i t ω - BB n i 0 ω = y.val i + BB n i t ω
    rw [h₀,sub_zero]
  have hW : Measurable (S₀.indicator w) := measurable_canonicalBrownianDysonTerminalWeight y T
  have hX : Measurable (X T) := canonicalBrownianDysonRawPath_measurable y T
  change (openSurvivalTerminalMeasure P Z U T _).withDensity G ≤ _
  rw [← canonicalBrownianDysonTerminalReference_terminalMeasure y T]
  apply Measure.le_iff.mpr
  intro E hE
  let H : (Fin n → ℝ) → ℝ≥0∞ := E.indicator 1
  have hH : Measurable H := measurable_const.indicator hE
  rw [Measure.smul_apply,smul_eq_mul,← lintegral_indicator_one hE,← lintegral_indicator_one hE]
  change (∫⁻ z, H z ∂(openSurvivalTerminalMeasure P Z U T _).withDensity G) ≤
    C * ∫⁻ z, H z ∂(P.withDensity (S₀.indicator w)).map (X T)
  rw [lintegral_withDensity_eq_lintegral_mul _ hG hH,
    lintegral_openSurvivalTerminalMeasure P Z T hZM hZc hU _ aemeasurable_const _ (hG.mul hH),
    lintegral_map hH hX]
  change _ ≤ C * ∫⁻ a, (H ∘ X T) a ∂P.withDensity (S₀.indicator w)
  rw [lintegral_withDensity_eq_lintegral_mul _ hW (hH.comp hX),
    ← lintegral_const_mul C (hW.mul (hH.comp hX))]
  simp only [one_mul]
  apply lintegral_mono_ae
  filter_upwards [hXZ] with ω hω
  change S.indicator (fun p => G (Z T p) * H (Z T p)) ω ≤ C * (S₀.indicator w ω * H (X T ω))
  by_cases hs : ω ∈ S
  · have hS₀ : ω ∈ S₀ := by
      intro t ht
      change X t ω ∈ strictChamber n
      rw [← hω t]
      exact hStrict (hs t ht)
    have hEnd : X T ω ∈ U := by rw [← hω T]; exact hs T le_rfl
    rw [indicator_of_mem hs,indicator_of_mem hS₀, hω, ← mul_assoc]
    exact mul_le_mul' (hBound (X T ω) hEnd) le_rfl
  · rw [indicator_of_notMem hs]
    exact zero_le

/-- On a fixed compact chart, the literal Doob terminal tilt of the
physical process killed at first chart exit or first collision is
dominated by a multiple of the Gaussian Dyson transition. -/
theorem compactLamperti_rank_Doob_terminalMeasure_upper {N : ℕ}
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c l u : ℝ} (hc : c ∈ I) (hlu : l ≤ u) (hseg : Icc l u ⊆ I)
    {β : ℝ → ℝ} {L M : ℝ≥0} (hβ : LipschitzWith L β) (hM : ∀ z, |β z| ≤ (M : ℝ))
    (hβeq : ∀ z ∈ Icc l u, β (scalarLampertiPrimitive a c z) =
      scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) z)
    (x : interiorStrictChamber I (N+1)) (hx : ∀ i, x.val i ∈ Ioo l u)
    {Tcap T : ℝ≥0} (hT : 0 < T) (hTC : T < Tcap)
    (S : ∀ i, ScalarStoppedPrefixSDE (PB (N+1)) (BB (N+1) i)
      ((constructedBrownianDrivers_contract (Fin (N+1))).1 i) (ℱB (N+1))
      ((constructedBrownianDrivers_contract (Fin (N+1))).2.1 i)
      ((constructedBrownianDrivers_contract (Fin (N+1))).2.2.1 i)
      (fun z => Real.sqrt (2 * a z)) b l u (x.val i) Tcap)
    (D : ℝ≥0) (hD : ∀ i, ∀ᵐ ω ∂PB (N+1), ∀ t, ‖(S i).noise t ω‖ ≤ (D : ℝ))
    (h : Fin (N+1) → ℝ → ℝ) (rate : ℝ)
    (hMeas : Measurable (fun z : interiorStrictChamber I (N+1) => evaluationDeterminant h z.val))
    (C : ℝ≥0)
    (hResidual : ∀ z ∈ interiorStrictChamber (Ioo l u) (N+1),
      Real.exp (-rate * T) * (lampertiDeterminantWeight h (scalarLampertiPrimitive a c) z /
        lampertiDeterminantWeight h (scalarLampertiPrimitive a c) x.val) ≤ (C : ℝ)) :
    let φ := scalarLampertiPrimitive a c
    let X (t : ℝ≥0) (ω : ΩB (N+1)) (i : Fin (N+1)) := (S i).path t ω
    let Φ (z : Fin (N+1) → ℝ) (i : Fin (N+1)) := retractCoefficient φ l u hlu (z i)
    let w (ω : ΩB (N+1)) := ENNReal.ofReal (Real.exp (-rate * T) *
      (evaluationDeterminant h (X T ω) / evaluationDeterminant h x.val))
    (openSurvivalTerminalMeasure (PB (N+1)) X (interiorStrictChamber (Ioo l u) (N+1)) T w).map Φ ≤
      (ENNReal.ofReal (Real.exp (((N+1 : ℕ) : ℝ) *
        ((M : ℝ) * (φ u - φ l) + (L : ℝ) * T + (M : ℝ)^2 / 2 * T))) *
        (C : ℝ≥0∞)) • (gaussianDyson (N+1) T (lampertiChamber R hc x)).map Subtype.val := by
  classical
  let n := N+1
  let P := PB n
  let φ := scalarLampertiPrimitive a c
  let J := interiorStrictChamber I n
  let V := interiorStrictChamber (Ioo l u) n
  let U := interiorStrictChamber (Ioo (φ l) (φ u)) n
  let X (t : ℝ≥0) (ω : ΩB n) (i : Fin n) := (S i).path t ω
  let Φ (z : Fin n → ℝ) (i : Fin n) := retractCoefficient φ l u hlu (z i)
  let w (z : Fin n → ℝ) := ENNReal.ofReal (Real.exp (-rate * T) *
    (evaluationDeterminant h z / evaluationDeterminant h x.val))
  let y := lampertiChamber R hc x
  let Z (t : ℝ≥0) (ω : ΩB n) (i : Fin n) := y.val i + BB n i t ω - BB n i 0 ω
  let A := ENNReal.ofReal (Real.exp ((n : ℝ) *
    ((M : ℝ) * (φ u - φ l) + (L : ℝ) * T + (M : ℝ)^2 / 2 * T)))
  have hV : IsOpen V := isOpen_interiorStrictChamber isOpen_Ioo n
  have hU : IsOpen U := isOpen_interiorStrictChamber isOpen_Ioo n
  have hVI : V ⊆ J := fun z hz => ⟨hz.1,fun i => hseg (Ioo_subset_Icc_self (hz.2 i))⟩
  have hX (t : ℝ≥0) : Measurable (X t) := Measurable.of_eval fun i =>
    (((S i).adapted t).mono ((ℱB n).le t)).measurable
  have hCont (ω : ΩB n) : Continuous (fun t => X t ω) :=
    continuous_pi fun i => (S i).continuous_path ω
  have hΦ : Continuous Φ := continuous_pi fun i =>
    (retractCoefficient_uniformContinuous hlu ((R.lampertiPrimitive_contDiffOn hc).continuousOn.mono hseg)).continuous.comp
      (continuous_apply i)
  have hw : Measurable (fun z : V => w z.val) := by
    have he : Measurable (fun z : V => (⟨z.val,hVI z.property⟩ : J)) := measurable_subtype_coe.subtype_mk
    exact (((hMeas.comp he).div_const _).const_mul _).ennreal_ofReal
  obtain ⟨G,hG,hGΦ⟩ := exists_measurable_lampertiChart_terminal_test R hc hlu hseg hV.measurableSet
    (Subset.rfl : V ⊆ V) w hw
  have hBound (z : Fin n → ℝ) (hz : z ∈ U) :
      G z ≤ (C : ℝ≥0∞) * ENNReal.ofReal (vandermonde z / vandermonde y.val) := by
    have hi : z ∈ lampertiCoordinates a c '' V := by
      rwa [lampertiCoordinates_image_chart R hc hlu hseg]
    obtain ⟨q,hq,rfl⟩ := hi
    have hEq : Φ q = lampertiCoordinates a c q := funext fun i =>
      retractCoefficient_eq hlu (Ioo_subset_Icc_self (hq.2 i))
    have hQ : StrictMono (lampertiCoordinates a c q) := hz.1
    rw [← hEq,hGΦ,indicator_of_mem hq,hEq,← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg]
    apply ENNReal.ofReal_le_ofReal
    have hRatio := evaluationDeterminant_ratio_eq_lamperti (h := h) (φ := φ) y.property hQ
    change Real.exp (-rate * (T : ℝ)) * (evaluationDeterminant h q / evaluationDeterminant h x.val)
      ≤ (C : ℝ) * (vandermonde (lampertiCoordinates a c q) / vandermonde y.val)
    rw [hRatio,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hResidual q hq)
      (div_nonneg (vandermonde_pos hQ).le (vandermonde_pos y.property).le)
  obtain ⟨hB,hBa,hInd,_,_,_⟩ := constructedBrownianDrivers_contract (Fin n)
  have hRaw := compactLamperti_rank_killed_terminalMeasure_upper hB (ℱB n) hBa hInd
    (constructedBrownianDrivers_iIndepFun_paths (Fin n)) R hc hlu hseg hβ hM hβeq
    x.val hx hT hTC S D hD
  change (openSurvivalTerminalMeasure P X V T (fun ω => w (X T ω))).map Φ ≤
    (A * (C : ℝ≥0∞)) • (gaussianDyson n T y).map Subtype.val
  rw [openSurvivalTerminalMeasure_withDensity_map X hV T hX hCont hΦ.measurable hG
    (fun ω => w (X T ω)) (fun ω hω => by rw [hGΦ,indicator_of_mem (hω T le_rfl)])]
  have hMono : ((openSurvivalTerminalMeasure P X V T (fun _ => 1)).map Φ).withDensity G ≤
      (A • openSurvivalTerminalMeasure P Z U T (fun _ => 1)).withDensity G := by
    apply Measure.le_iff.mpr
    intro E hE
    rw [withDensity_apply _ hE,withDensity_apply _ hE]
    exact lintegral_mono' (Measure.restrict_mono_measure hRaw E) le_rfl
  refine hMono.trans ?_
  rw [withDensity_smul_measure, mul_smul]
  apply Measure.le_iff.mpr
  intro E hE
  simp only [Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul' le_rfl (Measure.le_iff.mp
    (canonicalBrownian_chart_terminalWeight_le_gaussianDyson y T hU (fun _ hz => hz.1)
      G hG (C : ℝ≥0∞) hBound) E hE)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
