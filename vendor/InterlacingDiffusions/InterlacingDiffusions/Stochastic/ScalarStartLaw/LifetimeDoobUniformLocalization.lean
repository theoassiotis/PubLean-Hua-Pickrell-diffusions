module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactLampertiDoobSurvival
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactChartInteriorPrefix
public import InterlacingDiffusions.Analysis.ConfluentLampertiTubeScale
public import InterlacingDiffusions.Analysis.ScalarLampertiLipschitz

/-! Uniform short-prefix survival for the actual determinant Doob source
started near an interior coincidence configuration. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1800000

open Set Filter Function MeasureTheory ProbabilityTheory InterlacingDiffusions.Analysis
open scoped NNReal ENNReal BigOperators ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

attribute [local instance] constructedBrownianDriverMeasure_probability

private theorem exists_small_fourth_power_gt {q : ℝ≥0∞} (hq : q < 1) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ q < ENNReal.ofReal ((1-e)^4) := by
  have hF : Continuous (fun e : ℝ => (1-e)^4) := by fun_prop
  have hLim : Tendsto (fun e : ℝ => ENNReal.ofReal ((1-e)^4)) (𝓝 0) (𝓝 1) := by
    simpa using ENNReal.tendsto_ofReal (hF.continuousAt (x := 0)).tendsto
  obtain ⟨d,hd,hBall⟩ := Metric.mem_nhds_iff.mp (hLim.eventually (lt_mem_nhds hq))
  let e := min (d/2) (1/2)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have he' : e < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have heBall : e ∈ Metric.ball (0 : ℝ) d := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos he]
    exact (min_le_left _ _).trans_lt (by linarith)
  exact ⟨e,he,he',hBall heBall⟩

/-- Strict original-coefficient Doob paths started sufficiently near
coincidence remain in a prescribed physical neighborhood with probability
arbitrarily close to one on one common short time window. The reference has
the actual determinant Doob transition through the observation horizon. -/
theorem exists_lifetimeDoob_uniform_short_prefix_survival
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
    {hBa₀ : StronglyAdapted ℱ₀ B₀}
    {hind₀ : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
    (R : ScalarDiffusionRegularOn a b I)
    (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
    {Cb Cd : ℝ≥0} (hb : LipschitzOnWith Cb b I)
    (hdual : LipschitzOnWith Cd (fun z => deriv a z-b z) I)
    {N : ℕ} {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (h : Fin (N+1) → ℝ → ℝ) (rate : ℝ)
    (hh : ∀ j, ContDiffAt ℝ ((N+1)-1 : ℕ) (h j) x₀)
    (hW : derivativeDeterminant h x₀ ≠ 0)
    (hMeas : Measurable (fun y : interiorStrictChamber I (N+1) => evaluationDeterminant h y.val))
    (hPos : ∀ y : interiorStrictChamber I (N+1), 0 < evaluationDeterminant h y.val)
    (hEig : ∀ (t : ℝ≥0) (y : interiorStrictChamber I (N+1)),
      ∫⁻ z, ENNReal.ofReal (evaluationDeterminant h z.val) ∂actualFellerKMKernel F₀ R hNull₀ hc hk t y =
        fellerDoobEigenvalue rate t * ENNReal.ofReal (evaluationDeterminant h y.val))
    {ε : ℝ} (hε : 0 < ε) {q : ℝ≥0∞} (hq : q < 1) :
    let J := interiorStrictChamber I (N+1)
    let Ω := ConstructedBrownianDriverSpace (Fin (N+1))
    let K (t : ℝ≥0) := actualFellerKMDoobKernel F₀ R hNull₀ hc hk t (fellerDoobEigenvalue rate t)
      (fun y : J => ENNReal.ofReal (evaluationDeterminant h y.val))
    ∃ δ > 0, ∃ T : ℝ≥0, 0 < T ∧
      ∀ x : J, (∀ i, dist (x.val i) x₀ < δ) → ∀ t : ℝ≥0, 0 < t → t ≤ T →
        ∃ (Q : Measure Ω) (Z : ℝ≥0 → Ω → J) (M : MarkovTransitionFamily J)
          (hZ : ∀ s, StronglyMeasurable (Z s)),
          IsProbabilityMeasure Q ∧ Q.map (Z 0) = Measure.dirac x ∧
          (∀ r s, M.kernel r s = K (min s t-min r t)) ∧
          HasNaturalMarkovProperty Q Z hZ M ∧
          (∀ᵐ ω ∂Q, Continuous (fun s => (Z s ω).val)) ∧
          q < Q (openPathSurvival (Metric.ball (fun _ => x₀) ε) (fun s ω => (Z s ω).val) t) := by
  intro J Ω K
  classical
  let n := N+1
  let φ := scalarLampertiPrimitive a c
  obtain ⟨e,he,he₁,hSmall⟩ := exists_small_fourth_power_gt hq
  let θ := ENNReal.ofReal (1-e)
  have hθ : θ < 1 := by
    change ENNReal.ofReal (1-e) < 1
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
    hLocal.and (hDistance.and
      (hφ.tendsto.eventually (Metric.ball_mem_nhds (φ x₀) hd')))
  obtain ⟨δ,hδ,hLoc⟩ := Metric.mem_nhds_iff.mp hNearAll
  refine ⟨δ,hδ,T,hT,?_⟩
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
  let P := constructedBrownianDriverMeasure (Fin n)
  let D := constructedBrownianDriver (Fin n)
  let ℱ := constructedBrownianDriverFiltration (Fin n)
  let : P.IsComplete := constructedBrownianDriverMeasure_complete _
  let contract := constructedBrownianDrivers_contract (Fin n)
  have hNull := contract.2.2.2.2.2
  let X (i : Fin n) : I := ⟨x.val i,x.property.2 i⟩
  let E₁ (i : Fin n) := exhaustionAtStart E (startingStage E (X i)) (mem_startingStage E (X i))
  let E₂ (i : Fin n) := (E₁ i).withFirst R.ordConnected (hxChart i) hseg
  let G (i : Fin n) := (exists_regular_family_for_exhaustion (contract.1 i) ℱ (contract.2.1 i)
    (contract.2.2.1 i) (fun _ _ hN => hNull _ hN) R (E₁ i)).some
  let G₀ (i : Fin n) := (exists_regular_family_for_exhaustion (contract.1 i) ℱ (contract.2.1 i)
    (contract.2.2.1 i) (fun _ _ hN => hNull _ hN) R (E₂ i)).some
  let S (i : Fin n) : ScalarStoppedPrefixSDE P (D i) (contract.1 i) ℱ (contract.2.1 i) (contract.2.2.1 i)
      (fun z => Real.sqrt (2*a z)) b l u (x.val i) (scalarInteriorHorizon 0) := (G₀ i).prefix_data 0
  let C (i : Fin n) := (G₀ i).noise_cap 0
  have hC (i : Fin n) : ∀ᵐ ω ∂P, ∀ s, ‖(S i).noise s ω‖ ≤ (C i : ℝ) := (G₀ i).noise_bound 0
  let Dcap := Finset.univ.sup C
  have hDcap (i : Fin n) : ∀ᵐ ω ∂P, ∀ s, ‖(S i).noise s ω‖ ≤ (Dcap : ℝ) :=
    (hC i).mono fun _ hw s => (hw s).trans
      (NNReal.coe_le_coe.mpr (Finset.le_sup (f := C) (Finset.mem_univ i)))
  let H (y : J) := ENNReal.ofReal (evaluationDeterminant h y.val)
  let χ := fellerDoobEigenvalue rate
  obtain ⟨τ,_,hIff,MK,hZ,hQ,hStart,hK,hMark,hCont⟩ :=
    fellerKMDoob_strictReference_of_interiorFamilies F₀ R hNull₀ hc hk P D contract.1 ℱ
      contract.2.1 contract.2.2.1 hNull (constructedBrownianDrivers_iIndepFun_paths (Fin n))
      (constructedBrownianDrivers_vector_increment_indep (Fin n)) x G H hMeas.ennreal_ofReal
      (fun y => ⟨ENNReal.ofReal_pos.mpr (hPos y),ENNReal.ofReal_lt_top⟩) χ
      (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_pos_finite rate)
      (fellerDoobEigenvalue_add rate) hEig t
  let Path := DualInterlacingClock.path G
  let Y (s : ℝ≥0) (ω : Ω) (i : Fin n) := (S i).path s ω
  let Q := nnrealKilledRandomInitialDoobMeasure P x Path τ H χ t
  let Z (s : ℝ≥0) (ω : Ω) := liveCarrierPath x Path (min s t : ℝ≥0) ω
  have hYm (s : ℝ≥0) : Measurable (Y s) := Measurable.of_eval fun i =>
    (((S i).adapted s).mono (ℱ.le s)).measurable
  have hYc (ω : Ω) : Continuous (fun s => Y s ω) := continuous_pi fun i => (S i).continuous_path ω
  have hInit (ω : Ω) : Path 0 ω = x.val := funext fun i => (G i).path_initial ω
  have hPath : ∀ᵐ ω ∂P, ω ∈ openPathSurvival (interiorStrictChamber (Ioo l u) n) Y t →
      (t : WithTop ℝ≥0) < τ ω ∧ ∀ s ≤ t, Path s ω = Y s ω := by
    have hEq := compactChartPrefix_pi_ae R hseg hxChart (scalarInteriorHorizon_pos 0) S C hC G
    filter_upwards [hIff,hEq] with ω hw he hSurv
    have hInside (i : Fin n) (s : ℝ≥0) (hs : s ≤ t) : (S i).path s ω ∈ Ioo l u :=
      (hSurv s hs).2 i
    have hMatch := (he t hCap).2 hInside
    refine ⟨(hw t).mpr ⟨?_, ((he t hCap).1.mp hInside).1⟩, hMatch⟩
    rintro ⟨s,hs,hColl⟩
    change ¬Injective (Path s ω) at hColl
    rw [show Path s ω = Y s ω from hMatch s hs] at hColl
    exact hColl (hSurv s hs).1.injective
  obtain ⟨w,hw,hwVal,hWeight⟩ := compactLamperti_DysonTube_le_weighted_chart_survival R hc hlu hseg
    hβ hM hβeq x hxChart ht hCap S Dcap hDcap h rate hMeas hr (sq_nonneg (1-e)) hTube hResidual
  have hwNorm (y) (hy : y ∈ interiorStrictChamber (Ioo l u) n) :
      w y = (χ t)⁻¹ / H x * H ⟨y,hy.1,fun i => hseg (Ioo_subset_Icc_self (hy.2 i))⟩ := by
    let z : J := ⟨y,hy.1,fun i => hseg (Ioo_subset_Icc_self (hy.2 i))⟩
    have he := hwVal z
    change w z.val = _
    rw [he,fellerDoobEigenvalue_inv]
    change _ = ENNReal.ofReal (Real.exp (-rate * (t : ℝ))) /
      ENNReal.ofReal (evaluationDeterminant h x.val) * ENNReal.ofReal (evaluationDeterminant h z.val)
    rw [← ENNReal.ofReal_div_of_pos (hPos x), ← ENNReal.ofReal_mul
      (div_nonneg (Real.exp_pos _).le (hPos x).le)]
    congr 1
    ring
  have hSurvival := lintegral_compact_chart_le_lifetimeDoob_prefix_survival P
    (fun _ hy => hseg (Ioo_subset_Icc_self hy)) x Y Path hYm hYc hInit τ t hPath H χ w hw hwNorm hV
  let reference := canonicalBrownianDysonTubeTerminalMeasure (lampertiChamber R hc x) (φ x₀) r t
  have hMass : θ ≤ reference univ := by
    rw [show reference univ = _ from canonicalBrownianDysonTubeTerminalMeasure_univ _ _ _ _]
    exact (hTubeMass (lampertiChamber R hc x) hxTube t ht₂).le
  have hη : θ^2 = ENNReal.ofReal ((1-e)^2) := (ENNReal.ofReal_pow (by linarith) 2).symm
  have hTotal : θ^4 ≤ Q (openPathSurvival (Metric.ball (fun _ => x₀) ε)
      (fun s ω => (Z s ω).val) t) := by
    refine (le_trans ?_ hWeight).trans hSurvival
    rw [show θ^4 = θ^2 * θ * θ by ring, hη]
    exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hLike t ht₁))) hMass
  exact ⟨Q,Z,MK,hZ,hQ,hStart,hK,hMark,hCont,hΘ.trans_le hTotal⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
