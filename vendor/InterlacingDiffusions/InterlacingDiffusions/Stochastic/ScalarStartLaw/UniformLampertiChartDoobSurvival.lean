module

public import InterlacingDiffusions.Analysis.ConfluentLampertiTubeScale
public import InterlacingDiffusions.Analysis.ScalarLampertiLipschitz
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactLampertiDoobSurvival

/-! Uniform short-time mass of the weighted physical chart survivors, before
choosing the continuation at the physical endpoints. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions.Analysis
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedBrownianDriverMeasure_probability

local notation:max "Pdrv" n:max => constructedBrownianDriverMeasure (Fin n)
local notation:max "Bdrv" n:max => constructedBrownianDriver (Fin n)
local notation:max "Fdrv" n:max => constructedBrownianDriverFiltration (Fin n)
local notation:max "Cdrv" n:max => constructedBrownianDrivers_contract (Fin n)
local notation:max "Odrv" n:max => ConstructedBrownianDriverSpace (Fin n)

private theorem exists_small_fourth_power {q : ℝ≥0∞} (hq : q < 1) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ q < ENNReal.ofReal ((1-e)^4) := by
  have hF : Continuous (fun e : ℝ => (1-e)^4) := by fun_prop
  have hLim : Tendsto (fun e : ℝ => ENNReal.ofReal ((1-e)^4)) (𝓝 0) (𝓝 1) := by
    simpa using ENNReal.tendsto_ofReal (hF.continuousAt (x := 0)).tendsto
  obtain ⟨d,hd,hBall⟩ := Metric.mem_nhds_iff.mp (hLim.eventually (lt_mem_nhds hq))
  let e := min (d/2) (1/2)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have he' : e < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hNear : e ∈ Metric.ball (0 : ℝ) d := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos he]
    exact (min_le_left _ _).trans_lt (by linarith)
  exact ⟨e,he,he',hBall hNear⟩

/-- For all nearby strict starts and sufficiently short horizons, the
weighted survival in an interior chart exceeds a prescribed probability.
The chart and the bound precede the choice of compact scalar prefixes. -/
theorem exists_uniformLampertiChartDoobSurvival
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c : ℝ} (hc : c ∈ I) {Cb Cd : ℝ≥0} (hb : LipschitzOnWith Cb b I)
    (hdual : LipschitzOnWith Cd (fun z => deriv a z-b z) I)
    {N : ℕ} {x₀ : ℝ} (hx₀ : x₀ ∈ I) (h : Fin (N+1) → ℝ → ℝ) (rate : ℝ)
    (hh : ∀ j, ContDiffAt ℝ ((N+1)-1 : ℕ) (h j) x₀) (hW : derivativeDeterminant h x₀ ≠ 0)
    (hMeas : Measurable (fun z : interiorStrictChamber I (N+1) => evaluationDeterminant h z.val))
    {ε : ℝ} (hε : 0 < ε) {q : ℝ≥0∞} (hq : q < 1) :
    let n := N+1
    let J := interiorStrictChamber I n
    ∃ l u : ℝ, x₀ ∈ Ioo l u ∧ Icc l u ⊆ I ∧
      interiorStrictChamber (Ioo l u) n ⊆ Metric.ball (fun _ => x₀) ε ∧
      ∃ δ > 0, ∃ T : ℝ≥0, 0 < T ∧
        ∀ (x : J), (∀ i, dist (x.val i) x₀ < δ) → ∀ t : ℝ≥0, 0 < t → t ≤ T →
          (∀ i, x.val i ∈ Ioo l u) ∧ t < scalarInteriorHorizon 0 ∧
          ∀ (S : ∀ i, ScalarStoppedPrefixSDE (Pdrv n) (Bdrv n i) ((Cdrv n).1 i)
            (Fdrv n) ((Cdrv n).2.1 i) ((Cdrv n).2.2.1 i)
            (fun z => Real.sqrt (2*a z)) b l u (x.val i) (scalarInteriorHorizon 0))
            (C : ℝ≥0), (∀ i, ∀ᵐ ω ∂Pdrv n, ∀ s, ‖(S i).noise s ω‖ ≤ (C : ℝ)) →
            ∃ w : (Fin n → ℝ) → ℝ≥0∞, Measurable w ∧
              (∀ y : J, w y.val = ENNReal.ofReal (Real.exp (-rate * t) *
                (evaluationDeterminant h y.val / evaluationDeterminant h x.val))) ∧
              q < ∫⁻ z, w z ∂openSurvivalTerminalMeasure (Pdrv n)
                (fun s (ω : Odrv n) i => (S i).path s ω)
                (interiorStrictChamber (Ioo l u) n) t (fun _ => 1) := by
  intro n J
  let φ := scalarLampertiPrimitive a c
  obtain ⟨e,he,he₁,hSmall⟩ := exists_small_fourth_power hq
  let θ := ENNReal.ofReal (1-e)
  have hθ : θ < 1 := by
    change ENNReal.ofReal _ < _
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  have hΘ : q < θ^4 := by
    rw [← ENNReal.ofReal_pow (show 0 ≤ 1-e by linarith)]
    exact hSmall
  obtain ⟨l,u,hl,hu,hSmallChart⟩ := scalar_open_interval_margin (Metric.isOpen_ball.inter R.isOpen)
    (show x₀ ∈ Metric.ball x₀ ε ∩ I from ⟨Metric.mem_ball_self hε,hx₀⟩)
  have hChart : x₀ ∈ Ioo l u := ⟨hl,hu⟩
  have hseg : Icc l u ⊆ I := hSmallChart.trans inter_subset_right
  have hlu : l ≤ u := (hl.trans hu).le
  have hV : interiorStrictChamber (Ioo l u) n ⊆ Metric.ball (fun _ => x₀) ε := by
    intro y hy
    exact (dist_pi_lt_iff hε).mpr fun i => (hSmallChart (Ioo_subset_Icc_self (hy.2 i))).1
  obtain ⟨β,L,M,hβ,hM,hβeq⟩ := R.exists_bounded_lipschitz_lamperti_drift hb hdual hc hlu hseg
  obtain ⟨d,hd,_,hRatio⟩ := R.exists_lampertiDeterminantWeight_ratio_near_source hc hx₀ hh hW he
  obtain ⟨r,hr,T₁,hT₁,hTube,hNear,hLike⟩ :=
    exists_lampertiTube_short_likelihood_near_one R hc hChart hseg n L M hd he
  obtain ⟨d',hd',T₂,hT₂,hTubeMass⟩ := exists_canonicalBrownianDysonTerminalReference_tube_probability_gt N (φ x₀) hr hθ
  have hRate : Tendsto (fun t : ℝ≥0 => Real.exp (-rate * (t : ℝ))) (𝓝 0) (𝓝 1) := by
    have hF : Continuous (fun t : ℝ≥0 => Real.exp (-rate * (t : ℝ))) := by fun_prop
    simpa using (hF.continuousAt (x := 0)).tendsto
  obtain ⟨dT,hdT,hSmallT⟩ := Metric.mem_nhds_iff.mp
    (hRate.eventually (lt_mem_nhds (show 1-e < (1 : ℝ) by linarith)))
  let T₃ : ℝ≥0 := ⟨dT/2,by positivity⟩
  have hT₃ : 0 < T₃ := by change 0 < dT/2; positivity
  let T := min (1/2) (min T₁ (min T₂ T₃))
  have hT : 0 < T := lt_min (by norm_num) (lt_min hT₁ (lt_min hT₂ hT₃))
  have hφ : ContinuousAt φ x₀ :=
    ((R.lampertiPrimitive_contDiffOn hc).continuousOn x₀ hx₀).continuousAt (R.isOpen.mem_nhds hx₀)
  have hLocal : ∀ᶠ v : ℝ in 𝓝 x₀, v ∈ Ioo l u := isOpen_Ioo.mem_nhds hChart
  have hDistance : ∀ᶠ v : ℝ in 𝓝 x₀, dist v x₀ < d := Metric.ball_mem_nhds x₀ hd
  have hNearAll : ∀ᶠ v : ℝ in 𝓝 x₀,
      v ∈ Ioo l u ∧ dist v x₀ < d ∧ dist (φ v) (φ x₀) < d' :=
    hLocal.and (hDistance.and (hφ.tendsto.eventually (Metric.ball_mem_nhds (φ x₀) hd')))
  obtain ⟨δ,hδ,hLoc⟩ := Metric.mem_nhds_iff.mp hNearAll
  refine ⟨l,u,hChart,hseg,hV,δ,hδ,T,hT,?_⟩
  intro x hxNear t ht htT
  have hxChart (i : Fin n) : x.val i ∈ Ioo l u := (hLoc (hxNear i)).1
  have hxPhysical (i : Fin n) : dist (x.val i) x₀ < d := (hLoc (hxNear i)).2.1
  have hxTube (i : Fin n) : |(lampertiChamber R hc x).val i - φ x₀| ≤ d' := by
    exact (by simpa only [lampertiChamber_val,lampertiCoordinates,Real.dist_eq] using
      (hLoc (hxNear i)).2.2 : |(lampertiChamber R hc x).val i - φ x₀| < d').le
  have ht₁ : t ≤ T₁ := htT.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht₂ : t ≤ T₂ := htT.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ht₃ : t ≤ T₃ := htT.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hTimeWeight : 1-e ≤ Real.exp (-rate * (t : ℝ)) := by
    apply le_of_lt
    have htBall : t ∈ Metric.ball (0 : ℝ≥0) dT := by
      rw [Metric.mem_ball, NNReal.dist_eq,NNReal.coe_zero,sub_zero,abs_of_nonneg t.coe_nonneg]
      exact (NNReal.coe_le_coe.mpr ht₃).trans_lt (by change dT/2 < dT; linarith)
    exact hSmallT htBall
  have hCap : t < scalarInteriorHorizon 0 := by
    have htHalf : t ≤ (1/2 : ℝ≥0) := htT.trans (min_le_left _ _)
    exact htHalf.trans_lt (by norm_num [scalarInteriorHorizon])
  refine ⟨hxChart,hCap,?_⟩
  intro S C hC
  have hResidual (y : interiorStrictChamber (Ioo l u) n)
      (hyTube : lampertiCoordinates a c y.val ∈ Metric.ball (fun _ => φ x₀) r) :
      (1-e)^2 ≤ Real.exp (-rate * t) *
        (lampertiDeterminantWeight h φ y.val / lampertiDeterminantWeight h φ x.val) := by
    have hY (i : Fin n) : dist (y.val i) x₀ < d := by
      apply hNear (y.val i) (y.property.2 i)
      have hi := (dist_pi_lt_iff hr).mp hyTube i
      change dist (φ (y.val i)) (φ x₀) < r at hi
      rw [Real.dist_eq,abs_lt] at hi
      exact ⟨by linarith [hi.1],by linarith [hi.2]⟩
    have heval := (hRatio x.val y.val x.property.1 y.property.1 hxPhysical hY).2.2.2.2
    have hLow : 1-e ≤ lampertiDeterminantWeight h φ y.val / lampertiDeterminantWeight h φ x.val := by
      have := (abs_lt.mp heval).1
      linarith
    rw [pow_two]
    exact mul_le_mul hTimeWeight hLow (by linarith) (Real.exp_pos _).le
  obtain ⟨w,hw,hwVal,hWeight⟩ := compactLamperti_DysonTube_le_weighted_chart_survival R hc hlu hseg
    hβ hM hβeq x hxChart ht hCap S C hC h rate hMeas hr (sq_nonneg (1-e)) hTube hResidual
  have hMass : θ ≤ canonicalBrownianDysonTubeTerminalMeasure (lampertiChamber R hc x) (φ x₀) r t univ := by
    rw [canonicalBrownianDysonTubeTerminalMeasure_univ]
    exact (hTubeMass (lampertiChamber R hc x) hxTube t ht₂).le
  have hη : θ^2 = ENNReal.ofReal ((1-e)^2) := (ENNReal.ofReal_pow (by linarith) 2).symm
  refine ⟨w,hw,hwVal,hΘ.trans_le (le_trans ?_ hWeight)⟩
  rw [show θ^4 = θ^2 * θ * θ by ring, hη]
  exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hLike t ht₁))) hMass

end InterlacingDiffusions.Stochastic.ScalarStartLaw
