module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactChartInteriorPrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeDoobChartSurvival
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularConfluentPathReference
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.UniformLampertiChartDoobSurvival

/-! Uniform short-time survival of the actual raw reflected two-wall Doob
paths near a common interior start. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily

attribute [local instance] constructedBrownianDriverMeasure_probability

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {ℱ₀ : Filtration ℝ≥0 mΩ₀} {hB₀ : IsBrownianReal B₀ P₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hBa₀ hind₀ E)
  (hlu : l < u) (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))

local notation "J" N:max => interiorStrictChamber (Ioo l u) (N+1)
local notation "W" N:max => interiorStrictChamber (Icc l u) (N+1)

/-- The actual two-wall reference from nearby strict starts remains in an
interior neighborhood with probability arbitrarily close to one on a
uniform short horizon. Its raw positions retain both physical walls. -/
theorem exists_twoRegularDoob_uniform_short_raw_prefix_survival
    {Cd : ℝ≥0} (hDual : LipschitzOnWith Cd (fun z => deriv a z-b z) (Ioo l u))
    {N : ℕ} {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo l u)
    (h : Fin (N+1) → ℝ → ℝ) (rate : ℝ)
    (hh : ∀ j, ContDiffAt ℝ ((N+1)-1 : ℕ) (h j) x₀) (hW : derivativeDeterminant h x₀ ≠ 0)
    (hMeas : Measurable (fun y : J N => evaluationDeterminant h y.val))
    (hPos : ∀ y : J N, 0 < evaluationDeterminant h y.val)
    (hEig : ∀ (t : ℝ≥0) (y : J N),
      ∫⁻ z, ENNReal.ofReal (evaluationDeterminant h z.val)
        ∂(F.twoRegularConfluentKilledKernel hlu hNull₀ L hb R t y) =
      fellerDoobEigenvalue rate t * ENNReal.ofReal (evaluationDeterminant h y.val))
    {ε : ℝ} (hε : 0 < ε) {q : ℝ≥0∞} (hq : q < 1) :
    let Ω := ConstructedBrownianDriverSpace (Fin (N+1))
    let K (t : ℝ≥0) := F.twoRegularConfluentDoobKernel hlu hNull₀ L hb R t
      (fellerDoobEigenvalue rate t) (fun y : J N => ENNReal.ofReal (evaluationDeterminant h y.val))
    ∃ δ > 0, ∃ T : ℝ≥0, 0 < T ∧
      ∀ x : J N, (∀ i, dist (x.val i) x₀ < δ) → ∀ t : ℝ≥0, 0 < t → t ≤ T →
        ∃ (Q : Measure Ω) (Z : ℝ≥0 → Ω → J N) (raw : ℝ≥0 → Ω → Fin (N+1) → ℝ)
          (M : MarkovTransitionFamily (J N)) (hZ : ∀ s, StronglyMeasurable (Z s)),
          IsProbabilityMeasure Q ∧ Q.map (Z 0) = Measure.dirac x ∧
          (∀ r s, M.kernel r s = K (min s t-min r t)) ∧ HasNaturalMarkovProperty Q Z hZ M ∧
          (∀ s, Measurable (raw s)) ∧ (∀ s, raw s =ᵐ[Q] fun ω => (Z s ω).val) ∧
          (∀ᵐ ω ∂Q, Continuous (fun s => raw s ω) ∧ ∀ s, raw s ω ∈ W N) ∧
          q < Q (openPathSurvival (Metric.ball (fun _ => x₀) ε) raw t) := by
  intro Ω K
  classical
  let n := N+1
  have hε₂ : 0 < ε/2 := by positivity
  obtain ⟨a₀,b₀,_,hseg,hBall,δ,hδ,T,hT,hReady⟩ := exists_uniformLampertiChartDoobSurvival
    R hx₀ hb hDual hx₀ h rate hh hW hMeas hε₂ hq
  refine ⟨δ,hδ,T,hT,?_⟩
  intro x hxNear t ht htT
  obtain ⟨hxChart,hCap,hWeight⟩ := hReady x hxNear t ht htT
  let P := constructedBrownianDriverMeasure (Fin n)
  let D := constructedBrownianDriver (Fin n)
  let ℱ := constructedBrownianDriverFiltration (Fin n)
  let contract := constructedBrownianDrivers_contract (Fin n)
  have hNull := contract.2.2.2.2.2
  have hPaths := constructedBrownianDrivers_iIndepFun_paths (Fin n)
  have hVector := constructedBrownianDrivers_vector_increment_indep (Fin n)
  let V (i : Fin n) := (exists_scalarTwoRegularSiegmundFamily (contract.1 i) ℱ (contract.2.1 i)
    (contract.2.2.1 i) (fun A _ hA => hNull A hA) E hlu).some
  let X (i : Fin n) : Ioo l u := ⟨x.val i,x.property.2 i⟩
  let F₀ := (exists_scalarInteriorExhaustion R.isOpen R.ordConnected hx₀).some
  let G (i : Fin n) := (exists_lifetimeScalarKernelFamily_of_regular (contract.1 i) ℱ
    (contract.2.1 i) (contract.2.2.1 i) (fun A _ hA => hNull A hA) R hx₀ F₀).some
  let E₀ (i : Fin n) := (exhaustionAtStart F₀ (startingStage F₀ (X i))
    (mem_startingStage F₀ (X i))).withFirst R.ordConnected (hxChart i) hseg
  let G₀ (i : Fin n) := (ScalarWeakLaw.exists_regular_family_for_exhaustion (contract.1 i) ℱ (contract.2.1 i)
    (contract.2.2.1 i) (fun A _ hA => hNull A hA) R (E₀ i)).some
  let S (i : Fin n) : ScalarStoppedPrefixSDE P (D i) (contract.1 i) ℱ (contract.2.1 i)
      (contract.2.2.1 i) (fun z => Real.sqrt (2*a z)) b a₀ b₀ (x.val i) (scalarInteriorHorizon 0) :=
    (G₀ i).prefix_data 0
  let C (i : Fin n) := (G₀ i).noise_cap 0
  have hC (i : Fin n) : ∀ᵐ ω ∂P, ∀ s, ‖(S i).noise s ω‖ ≤ (C i : ℝ) := (G₀ i).noise_bound 0
  let Cmax := Finset.univ.sup C
  have hMax (i : Fin n) : ∀ᵐ ω ∂P, ∀ s, ‖(S i).noise s ω‖ ≤ (Cmax : ℝ) :=
    (hC i).mono fun _ h s => (h s).trans
      (NNReal.coe_le_coe.mpr (Finset.le_sup (f := C) (Finset.mem_univ i)))
  obtain ⟨w,hw,hwVal,hwMass⟩ := hWeight S Cmax hMax
  let H (y : J N) := ENNReal.ofReal (evaluationDeterminant h y.val)
  let χ := fellerDoobEigenvalue rate
  let z (i : Fin n) : Icc l u := ⟨x.val i,Ioo_subset_Icc_self (x.property.2 i)⟩
  let U := twoRegularUpperPath V z
  let τ := reflectedFirstCollisionTime U
  let Q := nnrealKilledRandomInitialDoobMeasure P x U τ H χ t
  let Z (s : ℝ≥0) (ω : Ω) := liveCarrierPath x U (min s t : ℝ≥0) ω
  let raw (s : ℝ≥0) (ω : Ω) := U (min s t) ω
  have hReference := F.twoRegularUpperKilledCarrierReference_of_reflectedFamilies hlu hNull₀ L hb R
    V hNull hPaths hVector x
  obtain ⟨MK,hZ,hQ,hInit,hK,hMark,hRm,hRead,hRc⟩ :=
    F.twoRegularKMDoob_strictReference_of_reflectedFamilies hlu hNull₀ L hb R V hNull hPaths hVector x
      H hMeas.ennreal_ofReal (fun y => ⟨ENNReal.ofReal_pos.mpr (hPos y),ENNReal.ofReal_lt_top⟩)
      χ (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_pos_finite rate)
      (fellerDoobEigenvalue_add rate) hEig t
  let Y (s : ℝ≥0) (ω : Ω) (i : Fin n) := (S i).path s ω
  have hYm (s : ℝ≥0) : Measurable (Y s) := Measurable.of_eval fun i =>
    (((S i).adapted s).mono (ℱ.le s)).measurable
  have hYc (ω : Ω) : Continuous (fun s => Y s ω) := continuous_pi fun i => (S i).continuous_path ω
  have hLife : ∀ᵐ ω ∂P, ω ∈ openPathSurvival (interiorStrictChamber (Ioo a₀ b₀) n) Y t →
      (t : WithTop ℝ≥0) < τ ω ∧ ∀ s ≤ t, U s ω = Y s ω := by
    have hPrefix := compactChartPrefix_pi_ae R hseg hxChart (scalarInteriorHorizon_pos 0)
      S C hC (fun i => (G i).interior (X i))
    have hReflect (i : Fin n) := (V i).reflectedPath_agrees_before_interior_lifetime
      hlu hNull R (G i) (X i)
    filter_upwards [hPrefix,ae_all_iff.mpr hReflect,hReference.survival_iff] with ω hP hR hτ hY
    have hInside (i : Fin n) (s : ℝ≥0) (hs : s ≤ t) : (S i).path s ω ∈ Ioo a₀ b₀ := (hY s hs).2 i
    have hMatch : ∀ s ≤ t, U s ω = Y s ω := by
      intro s hs
      have hI := (hP t hCap).2 hInside s hs
      have hLive := ((hP t hCap).1.mp hInside).1
      funext i
      have hRi := hR i s (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs) (hLive i))
      exact hRi.trans (congrFun hI i)
    refine ⟨(hτ t).mpr ?_,hMatch⟩
    rintro ⟨s,hs,hColl⟩
    change ¬ Function.Injective (U s ω) at hColl
    rw [hMatch s hs] at hColl
    exact hColl (hY s hs).1.injective
  have hwNorm (y) (hy : y ∈ interiorStrictChamber (Ioo a₀ b₀) n) :
      w y = (χ t)⁻¹ / H x * H ⟨y,hy.1,fun i => hseg (Ioo_subset_Icc_self (hy.2 i))⟩ := by
    let y' : J N := ⟨y,hy.1,fun i => hseg (Ioo_subset_Icc_self (hy.2 i))⟩
    have he := hwVal y'
    change w y'.val = _
    rw [he,fellerDoobEigenvalue_inv]
    change _ = ENNReal.ofReal (Real.exp (-rate * (t : ℝ))) /
      ENNReal.ofReal (evaluationDeterminant h x.val) * ENNReal.ofReal (evaluationDeterminant h y'.val)
    rw [← ENNReal.ofReal_div_of_pos (hPos x), ← ENNReal.ofReal_mul
      (div_nonneg (Real.exp_pos _).le (hPos x).le)]
    congr 1
    ring
  have hMass := lintegral_compact_chart_le_lifetimeDoob_prefix_survival P
    (fun _ hy => hseg (Ioo_subset_Icc_self hy)) x Y U hYm hYc hReference.path_initial τ t hLife
    H χ w hw hwNorm hBall
  have hSmall : q < Q (openPathSurvival (Metric.ball (fun _ => x₀) (ε/2))
      (fun s ω => (Z s ω).val) t) := hwMass.trans_le hMass
  have hBig : Q (openPathSurvival (Metric.ball (fun _ => x₀) (ε/2)) (fun s ω => (Z s ω).val) t) ≤
      Q (openPathSurvival (Metric.ball (fun _ => x₀) ε) raw t) := by
    obtain ⟨d,hd⟩ := exists_dense_seq ℝ≥0
    apply measure_mono_ae
    filter_upwards [ae_all_iff.mpr (fun k => hRead (d k)),hRc] with ω hEq hC hIn s _hs
    let S := (fun r => raw r ω) ⁻¹' Metric.closedBall (fun _ => x₀) (ε/2)
    have hClosed : IsClosed S := Metric.isClosed_closedBall.preimage hC.1
    have hRange : range d ⊆ S := by
      rintro _ ⟨k,rfl⟩
      change raw (d k) ω ∈ Metric.closedBall (fun _ => x₀) (ε/2)
      have hk : raw (d k) ω = (Z (d k) ω).val := hEq k
      rw [hk]
      apply Metric.ball_subset_closedBall
      have he := hIn (min (d k) t) (min_le_right _ _)
      change (liveCarrierPath x U ((min (min (d k) t) t : ℝ≥0) : ℝ) ω).val ∈ _ at he
      rw [min_eq_left (min_le_right (d k) t)] at he
      exact he
    have hS := closure_minimal hRange hClosed (hd s)
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hS).trans_lt (by linarith [hε]))
  exact ⟨Q,Z,raw,MK,hZ,hQ,hInit,hK,hMark,hRm,hRead,hRc,hSmall.trans_le hBig⟩

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
