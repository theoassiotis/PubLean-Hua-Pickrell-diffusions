module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeDoobChartSurvival

/-! A quantitative compact-prefix lower bound for strict Doob paths. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000

open Set Filter Function MeasureTheory ProbabilityTheory InterlacingDiffusions.Analysis
open scoped NNReal ENNReal BigOperators ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedBrownianDriverMeasure_probability

local notation:max "ΩB" n:max => ConstructedBrownianDriverSpace (Fin n)
local notation:max "PB" n:max => constructedBrownianDriverMeasure (Fin n)
local notation:max "BB" n:max => constructedBrownianDriver (Fin n)
local notation:max "ℱB" n:max => constructedBrownianDriverFiltration (Fin n)
local notation:max "CB" n:max => constructedBrownianDrivers_contract (Fin n)

/-- A Brownian Dyson tube certifies the weighted survival mass of the
actual original-coefficient compact paths. The real-valued weight is
extended measurably and agrees with the exact normalized determinant
on the entire physical strict chamber. -/
theorem compactLamperti_DysonTube_le_weighted_chart_survival
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c l u : ℝ} (hc : c ∈ I) (hlu : l ≤ u) (hseg : Icc l u ⊆ I)
    {β : ℝ → ℝ} {L M : ℝ≥0} (hβ : LipschitzWith L β) (hM : ∀ z, |β z| ≤ (M : ℝ))
    (hβeq : ∀ z ∈ Icc l u, β (scalarLampertiPrimitive a c z) =
      scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) z)
    {N : ℕ} (x : interiorStrictChamber I (N+1)) (hxChart : ∀ i, x.val i ∈ Ioo l u)
    {Tcap T : ℝ≥0} (hT : 0 < T) (hTC : T < Tcap)
    (S : ∀ i, ScalarStoppedPrefixSDE (PB (N+1)) (BB (N+1) i) ((CB (N+1)).1 i)
      (ℱB (N+1)) ((CB (N+1)).2.1 i) ((CB (N+1)).2.2.1 i)
      (fun z => Real.sqrt (2*a z)) b l u (x.val i) Tcap)
    (C : ℝ≥0) (hC : ∀ i, ∀ᵐ ω ∂PB (N+1), ∀ t, ‖(S i).noise t ω‖ ≤ (C : ℝ))
    (h : Fin (N+1) → ℝ → ℝ) (rate : ℝ)
    (hMeas : Measurable (fun z : interiorStrictChamber I (N+1) => evaluationDeterminant h z.val))
    {m r η : ℝ} (hr : 0 < r) (hη : 0 ≤ η)
    (hTube : Ioo (m-r) (m+r) ⊆ Ioo (scalarLampertiPrimitive a c l) (scalarLampertiPrimitive a c u))
    (hResidual : ∀ z : interiorStrictChamber (Ioo l u) (N+1),
      lampertiCoordinates a c z.val ∈ Metric.ball (fun _ => m) r →
      η ≤ Real.exp (-rate * T) *
        (lampertiDeterminantWeight h (scalarLampertiPrimitive a c) z.val /
          lampertiDeterminantWeight h (scalarLampertiPrimitive a c) x.val)) :
    let Y (t : ℝ≥0) (ω : ΩB (N+1)) (i : Fin (N+1)) := (S i).path t ω
    ∃ w : (Fin (N+1) → ℝ) → ℝ≥0∞, Measurable w ∧
      (∀ y : interiorStrictChamber I (N+1),
        w y.val = ENNReal.ofReal (Real.exp (-rate * T) *
          (evaluationDeterminant h y.val / evaluationDeterminant h x.val))) ∧
      ENNReal.ofReal η *
        ENNReal.ofReal (Real.exp (((N+1 : ℕ) : ℝ) *
          (-(M : ℝ)*(2*r) - (L : ℝ)*(T : ℝ) - (M : ℝ)^2/2*(T : ℝ)))) *
        canonicalBrownianDysonTubeTerminalMeasure (lampertiChamber R hc x) m r T univ ≤
      ∫⁻ z, w z ∂openSurvivalTerminalMeasure (PB (N+1)) Y
        (interiorStrictChamber (Ioo l u) (N+1)) T (fun _ => 1) := by
  intro Y
  let n := N+1
  let P := PB n
  let φ := scalarLampertiPrimitive a c
  let Φ (z : Fin n → ℝ) (i : Fin n) := retractCoefficient φ l u hlu (z i)
  let V := interiorStrictChamber (Ioo l u) n
  let U := interiorStrictChamber (Ioo (φ l) (φ u)) n
  let J := interiorStrictChamber I n
  have hV : IsOpen V := isOpen_interiorStrictChamber isOpen_Ioo n
  have hJ : IsOpen J := isOpen_interiorStrictChamber R.isOpen n
  have hEmb : MeasurableEmbedding (Subtype.val : J → Fin n → ℝ) :=
    MeasurableEmbedding.subtype_coe hJ.measurableSet
  let hExt := Function.extend (Subtype.val : J → Fin n → ℝ)
    (fun y : J => evaluationDeterminant h y.val) (fun _ => 0)
  have hext : Measurable hExt := hEmb.measurable_extend hMeas measurable_const
  have hVal (z : J) : hExt z.val = evaluationDeterminant h z.val :=
    hEmb.injective.extend_apply _ _ _
  let w (z : Fin n → ℝ) := ENNReal.ofReal
    (Real.exp (-rate * T) * (hExt z / evaluationDeterminant h x.val))
  have hw : Measurable w := ((hext.div_const _).const_mul _).ennreal_ofReal
  have hwVal (z : J) : w z.val = ENNReal.ofReal (Real.exp (-rate * T) *
      (evaluationDeterminant h z.val / evaluationDeterminant h x.val)) := by
    dsimp only [w]
    rw [hVal]
  obtain ⟨G,hG,hPull⟩ := exists_measurable_lampertiChart_terminal_test R hc hlu hseg
    hV.measurableSet (show V ⊆ V from subset_rfl) w (hw.comp measurable_subtype_coe)
  have hΦ : Continuous Φ := continuous_pi fun i =>
    (retractCoefficient_uniformContinuous hlu ((R.lampertiPrimitive_contDiffOn hc).continuousOn.mono hseg)).continuous.comp
      (continuous_apply i)
  let q := lampertiChamber R hc x
  have hTest : ∀ z ∈ (univ : Set (Fin n → ℝ)), z ∈ Metric.ball (fun _ => m) r → StrictMono z →
      ENNReal.ofReal η * ENNReal.ofReal (vandermonde z / vandermonde q.val) ≤ G z := by
    intro z _ hz hStrict
    have hzU : z ∈ U := by
      refine ⟨hStrict, fun i => hTube ?_⟩
      have hi := (dist_pi_lt_iff hr).mp hz i
      rw [Real.dist_eq,abs_lt] at hi
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    have heU := lampertiCoordinates_image_chart (n := n) R hc hlu hseg
    change lampertiCoordinates a c '' V = U at heU
    rw [← heU] at hzU
    obtain ⟨y,hy,rfl⟩ := hzU
    let yI : J := ⟨y,hy.1,fun i => hseg (Ioo_subset_Icc_self (hy.2 i))⟩
    have hLiteral : Φ y = lampertiCoordinates a c y := funext fun i =>
      retractCoefficient_eq hlu (Ioo_subset_Icc_self (hy.2 i))
    have he : G (lampertiCoordinates a c y) = w y := by
      rw [← hLiteral,hPull,indicator_of_mem hy]
    rw [he,hwVal yI,← ENNReal.ofReal_mul hη]
    apply ENNReal.ofReal_le_ofReal
    have hWeight := evaluationDeterminant_ratio_eq_lamperti (h := h) (φ := φ)
      (u := x.val) (v := y) q.property (lampertiChamber R hc yI).property
    rw [hWeight,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hResidual ⟨y,hy⟩ hz)
      (div_nonneg (vandermonde_pos hStrict).le (vandermonde_pos q.property).le)
  have hIndep := constructedBrownianDrivers_iIndepFun_paths (Fin n)
  have hComparison := compactLamperti_rank_killed_terminalMeasure_le (CB n).1 (ℱB n) (CB n).2.1
    (CB n).2.2.1 hIndep R hc hlu hseg hβ hM hβeq x.val hxChart hT hTC S C hC
  have hBrown := canonicalBrownianDysonTubeTerminalMeasure_mul_le_lintegral_openSurvival
    q m hr T L M hTube MeasurableSet.univ hG (ENNReal.ofReal η) hTest
  refine ⟨w,hw,hwVal,hBrown.trans ((lintegral_mono' hComparison le_rfl).trans_eq ?_)⟩
  rw [lintegral_map hG hΦ.measurable]
  have hMY (t) : Measurable (Y t) := Measurable.of_eval fun i =>
    (((S i).adapted t).mono ((ℱB n).le t)).measurable
  have hCY (ω) : Continuous (fun t => Y t ω) := continuous_pi fun i => (S i).continuous_path ω
  change (∫⁻ z, (G ∘ Φ) z ∂openSurvivalTerminalMeasure P Y V T (fun _ => 1)) =
    ∫⁻ z, w z ∂openSurvivalTerminalMeasure P Y V T (fun _ => 1)
  rw [lintegral_openSurvivalTerminalMeasure P Y T (fun t => (hMY t).aemeasurable)
    (ae_of_all _ hCY) hV _ aemeasurable_const _ (hG.comp hΦ.measurable),
    lintegral_openSurvivalTerminalMeasure P Y T (fun t => (hMY t).aemeasurable)
      (ae_of_all _ hCY) hV _ aemeasurable_const _ hw]
  simp only [one_mul]
  apply lintegral_congr
  intro ω
  let A : Set (ΩB n) := {ω | ∀ s ≤ T, Y s ω ∈ V}
  change A.indicator _ ω = A.indicator _ ω
  by_cases hA : ω ∈ A
  · rw [indicator_of_mem hA,indicator_of_mem hA]
    change G (Φ (Y T ω)) = w (Y T ω)
    rw [hPull,indicator_of_mem (hA T le_rfl)]
  · rw [indicator_of_notMem hA,indicator_of_notMem hA]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
