module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactChartInteriorPrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeDoobChartSurvival
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallUpperKilledCarrierReference
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.UniformLampertiChartDoobSurvival

/-! A uniform interior chart bound for the actual independent one-wall
Doob paths. The same argument permits either type of opposite endpoint. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2500000
set_option Elab.async false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open OneWallLifetimeKernelFamily

attribute [local instance] constructedBrownianDriverMeasure_probability

variable {a b : ℝ → ℝ} {I : Set ℝ} {wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion I isLower wall} {n : ℕ}
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "Ids" => Fin (n+1)
local notation "Ωdrv" => ConstructedBrownianDriverSpace Ids
local notation "Pdrv" => constructedBrownianDriverMeasure Ids
local notation "Bdrv" => constructedBrownianDriver Ids
local notation "Fdrv" => constructedBrownianDriverFiltration Ids
local notation "Cdrv" => constructedBrownianDrivers_contract Ids
local notation "Xi" => interiorStrictChamber I (n+1)
local notation "Xw" => interiorStrictChamber (insert wall I) (n+1)

/-- Independent actual scalar one-wall families on the standard vector
Brownian basis, oriented by the input exhaustion. -/
def constructedOneWallUpperFamilies :
    ∀ i : Ids, OneWallLifetimeKernelFamily a b W
      (Cdrv.1 i) Fdrv (Cdrv.2.1 i) (Cdrv.2.2.1 i) :=
  fun i => (exists_oneWallLifetimeKernelFamily_of_bcPlus (E := W)
    (hB := Cdrv.1 i) (hBa := Cdrv.2.1 i) (hind := Cdrv.2.2.1 i)
    Cdrv.2.2.2.2.2 R D L hb hρ hNoise
    (physicalWall_mem_closure (W := W))
    (fun _ hy => W.strict_side_of_mem R.ordConnected D.endpoint_outside hy)).some

local notation "V" => constructedOneWallUpperFamilies (W := W) (n := n) R D L hb hρ hNoise

/-- Uniform short-time survival for the raw, stopped physical Doob
observations, with their exact deterministic-time interior transitions. -/
def OneWallUniformShortDoobPrefix
    (paths : ∀ i : Ids, OneWallLifetimeKernelFamily a b W
      (Cdrv.1 i) Fdrv (Cdrv.2.1 i) (Cdrv.2.2.1 i))
    (K : ℝ≥0 → Kernel Xi Xi) [∀ t, IsSFiniteKernel (K t)]
    (x₀ : ℝ) (g : Ids → ℝ → ℝ) (rate ε : ℝ) (q : ℝ≥0∞) : Prop :=
    let H (y : Xi) := ENNReal.ofReal (evaluationDeterminant g y.val)
    let χ := fellerDoobEigenvalue rate
    ∃ δ > 0, ∃ T : ℝ≥0, 0 < T ∧
      ∀ x : Xi, (∀ i, dist (x.val i) x₀ < δ) → ∀ t : ℝ≥0, 0 < t → t ≤ T →
        let z (i : Ids) : ↑(insert wall I : Set ℝ) := ⟨x.val i,mem_insert_of_mem _ (x.property.2 i)⟩
        let U := oneWallUpperVectorPath paths z
        let τ := oneWallUpperJointClock paths z
        let Q := nnrealKilledRandomInitialDoobMeasure Pdrv x U τ H χ t
        let Z (s : ℝ≥0) (ω : Ωdrv) := liveCarrierPath x U (min s t : ℝ≥0) ω
        let raw (s : ℝ≥0) (ω : Ωdrv) := U (min s t) ω
        ∃ (M : MarkovTransitionFamily Xi) (hZ : ∀ s, StronglyMeasurable (Z s)),
          IsProbabilityMeasure Q ∧ Q.map (Z 0) = Measure.dirac x ∧
          (∀ r s, M.kernel r s = hTransform (K (min s t-min r t)) (χ (min s t-min r t)) H) ∧
          HasNaturalMarkovProperty Q Z hZ M ∧
          (∀ s, Measurable (raw s)) ∧ (∀ s, raw s =ᵐ[Q] fun ω => (Z s ω).val) ∧
          (∀ᵐ ω ∂Q, Continuous (fun s => raw s ω) ∧ ∀ s, raw s ω ∈ Xw) ∧
          q < Q (openPathSurvival (Metric.ball (fun _ => x₀) ε) raw t)

/-- The actual one-wall terminal Doob tilt survives a short interior
prefix with probability tending uniformly to one near coincidence.
The supplied killed reference is verified separately for each model
of the opposite physical endpoint. -/
theorem exists_oneWallDoob_uniform_short_raw_prefix_survival_of_reference
    (K : ℝ≥0 → Kernel Xi Xi) [∀ t, IsSFiniteKernel (K t)]
    (hK0 : K 0 = Kernel.id)
    (hRef : ∀ x : Xi,
      let z (i : Ids) : ↑(insert wall I : Set ℝ) := ⟨x.val i,mem_insert_of_mem _ (x.property.2 i)⟩
      OneWallUpperKilledCarrierReference Pdrv Fdrv wall x K
        (oneWallUpperVectorPath V z) (oneWallUpperJointClock V z))
    {Cd : ℝ≥0} (hDual : LipschitzOnWith Cd (fun z => deriv a z-b z) I)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (g : Ids → ℝ → ℝ) (rate : ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (g j) x₀) (hW : derivativeDeterminant g x₀ ≠ 0)
    (hMeas : Measurable (fun y : Xi => evaluationDeterminant g y.val))
    (hPos : ∀ y : Xi, 0 < evaluationDeterminant g y.val)
    (hEig : ∀ (t : ℝ≥0) (y : Xi), ∫⁻ z, ENNReal.ofReal (evaluationDeterminant g z.val) ∂K t y =
      fellerDoobEigenvalue rate t * ENNReal.ofReal (evaluationDeterminant g y.val))
    {ε : ℝ} (hε : 0 < ε) {q : ℝ≥0∞} (hq : q < 1) :
    OneWallUniformShortDoobPrefix V K x₀ g rate ε q := by
  unfold OneWallUniformShortDoobPrefix
  intro H χ
  have hAdd (s t : ℝ≥0) : K (s+t) = K t ∘ₖ K s := by
    rcases eq_zero_or_pos t with rfl | ht
    · rw [add_zero,hK0,Kernel.id_comp]
    ext1 x
    have C := hRef x
    have he := C.transitions s (s+t) (lt_add_of_pos_right _ ht) univ MeasurableSet.univ
    rw [Measure.restrict_univ,C.rows (s+t),C.rows s,add_tsub_cancel_left] at he
    exact he.trans (Kernel.comp_apply _ _ _).symm
  have hε₂ : 0 < ε/2 := by positivity
  obtain ⟨l,u,_,hseg,hBall,δ,hδ,T,hT,hReady⟩ :=
    exists_uniformLampertiChartDoobSurvival R hx₀ hb hDual hx₀ g rate hg hW hMeas hε₂ hq
  refine ⟨δ,hδ,T,hT,?_⟩
  intro x hxNear t ht htT z U τ Q Z raw
  obtain ⟨hxChart,hCap,hWeight⟩ := hReady x hxNear t ht htT
  let X (i : Ids) : I := ⟨x.val i,x.property.2 i⟩
  let F₀ := (exists_scalarInteriorExhaustion R.isOpen R.ordConnected hx₀).some
  let G (i : Ids) := (exists_lifetimeScalarKernelFamily_of_regular (Cdrv.1 i) Fdrv
    (Cdrv.2.1 i) (Cdrv.2.2.1 i) (fun A _ hA => Cdrv.2.2.2.2.2 A hA) R hx₀ F₀).some
  let E₀ (i : Ids) := (exhaustionAtStart F₀ (startingStage F₀ (X i))
    (mem_startingStage F₀ (X i))).withFirst R.ordConnected (hxChart i) hseg
  let G₀ (i : Ids) := (ScalarWeakLaw.exists_regular_family_for_exhaustion (Cdrv.1 i) Fdrv
    (Cdrv.2.1 i) (Cdrv.2.2.1 i) (fun A _ hA => Cdrv.2.2.2.2.2 A hA) R (E₀ i)).some
  let S (i : Ids) : ScalarStoppedPrefixSDE Pdrv (Bdrv i) (Cdrv.1 i) Fdrv
      (Cdrv.2.1 i) (Cdrv.2.2.1 i) (fun y => Real.sqrt (2*a y)) b l u (x.val i) (scalarInteriorHorizon 0) :=
    (G₀ i).prefix_data 0
  let C (i : Ids) := (G₀ i).noise_cap 0
  have hC (i : Ids) : ∀ᵐ ω ∂Pdrv, ∀ s, ‖(S i).noise s ω‖ ≤ (C i : ℝ) := (G₀ i).noise_bound 0
  let Cmax := Finset.univ.sup C
  have hMax (i : Ids) : ∀ᵐ ω ∂Pdrv, ∀ s, ‖(S i).noise s ω‖ ≤ (Cmax : ℝ) :=
    (hC i).mono fun _ h s => (h s).trans
      (NNReal.coe_le_coe.mpr (Finset.le_sup (f := C) (Finset.mem_univ i)))
  obtain ⟨w,hw,hwVal,hwMass⟩ := hWeight S Cmax hMax
  have Cref : OneWallUpperKilledCarrierReference Pdrv Fdrv wall x K U τ := hRef x
  have hInit (ω : Ωdrv) : U 0 ω = x.val := funext fun i => ((V i).actual (z i)).path_initial ω
  have hAlive : ∀ᵐ ω ∂Pdrv, 0 < τ ω := by
    filter_upwards [ae_lt_oneWallUpperJointClock_iff V z R D L hb hρ hNoise 0] with ω hω
    rw [← WithTop.coe_zero]
    apply hω.mpr
    refine ⟨?_,fun i => ?_⟩
    · rintro ⟨s,hs,hColl⟩
      change ¬ Function.Injective (U s ω) at hColl
      rw [le_antisymm hs bot_le,hInit] at hColl
      exact hColl x.property.1.injective
    · simpa only [WithTop.coe_zero] using ((V i).actual (z i)).lifetime_pos ω
  obtain ⟨hQ,hStart,M,hZ,hMK,hMark⟩ := nnrealKilledRandomInitialDoobMeasure_joint_natural_markov
    Pdrv x U τ Fdrv Cref.survival_measurable Cref.observation_adapted K hK0 hAdd H
    hMeas.ennreal_ofReal (fun y => ⟨ENNReal.ofReal_pos.mpr (hPos y),ENNReal.ofReal_lt_top⟩)
    χ (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_pos_finite rate)
    (fellerDoobEigenvalue_add rate) hEig Cref.transitions hAlive t
  have hObs₀ (ω : Ωdrv) : liveCarrierPath x U 0 ω = x := by
    apply Subtype.ext
    have he := liveCarrierPath_coe_of_mem x U 0 ω (by simpa only [Real.toNNReal_zero,hInit] using x.property)
    simpa only [Real.toNNReal_zero,hInit] using he
  have hInitial : Q.map (Z 0) = Measure.dirac x := by
    rw [show Q.map (Z 0) = Measure.map (liveCarrierPath x U 0) Pdrv from hStart,
      show liveCarrierPath x U 0 = fun _ => x from funext hObs₀]
    simp only [Measure.map_const, measure_univ, one_smul]
  have hAC : Q ≪ Pdrv := withDensity_absolutelyContinuous _ _
  have hSurv := ae_survives_under_nnrealKilledRandomInitialDoobMeasure
    Pdrv x U τ H χ t (Cref.survival_measurable t)
  have hRead (s : ℝ≥0) : raw s =ᵐ[Q] fun ω => (Z s ω).val := by
    filter_upwards [hSurv,hAC.ae_le (Cref.fixedTime_interior (min s t))] with ω hω hI
    have he := liveCarrierPath_coe_of_mem x U (min s t : ℝ≥0) ω (by
      simpa only [Real.toNNReal_coe] using hI (hω _ (min_le_right _ _)))
    simpa only [raw,Z,Real.toNNReal_coe] using he.symm
  have hRaw : ∀ᵐ ω ∂Q, Continuous (fun s => raw s ω) ∧ ∀ s, raw s ω ∈ Xw := by
    filter_upwards [hSurv,hAC.ae_le (Cref.continuous_physical t)] with ω hω hPath
    exact ⟨(hPath (hω t le_rfl)).1,fun s => (hPath (hω t le_rfl)).2 _ (min_le_right _ _)⟩
  let Y (s : ℝ≥0) (ω : Ωdrv) (i : Ids) := (S i).path s ω
  have hYm (s : ℝ≥0) : Measurable (Y s) := Measurable.of_eval fun i =>
    (((S i).adapted s).mono ((Fdrv).le s)).measurable
  have hYc (ω : Ωdrv) : Continuous (fun s => Y s ω) := continuous_pi fun i => (S i).continuous_path ω
  have hLife : ∀ᵐ ω ∂Pdrv, ω ∈ openPathSurvival (interiorStrictChamber (Ioo l u) (n+1)) Y t →
      (t : WithTop ℝ≥0) < τ ω ∧ ∀ s ≤ t, U s ω = Y s ω := by
    have hPrefix := compactChartPrefix_pi_ae R hseg hxChart (scalarInteriorHorizon_pos 0)
      S C hC (fun i => (G i).interior (X i))
    have hReflect (i : Ids) := ((V i).actual (z i)).agrees_before_interior_lifetime
      ((G i).interior (X i)) R D
    filter_upwards [hPrefix,ae_all_iff.mpr hReflect,
      ae_lt_oneWallUpperJointClock_iff V z R D L hb hρ hNoise t] with ω hP hR hτ hY
    have hInside (i : Ids) (s : ℝ≥0) (hs : s ≤ t) : (S i).path s ω ∈ Ioo l u := (hY s hs).2 i
    have hLive := ((hP t hCap).1.mp hInside).1
    have hMatch : ∀ s ≤ t, U s ω = Y s ω := by
      intro s hs
      have hI := (hP t hCap).2 hInside s hs
      funext i
      exact (hR i s (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs) (hLive i))).2.trans (congrFun hI i)
    refine ⟨hτ.mpr ⟨?_,fun i => (hR i t (hLive i)).1⟩,hMatch⟩
    rintro ⟨s,hs,hColl⟩
    change ¬ Function.Injective (U s ω) at hColl
    rw [hMatch s hs] at hColl
    exact hColl (hY s hs).1.injective
  have hwNorm (y) (hy : y ∈ interiorStrictChamber (Ioo l u) (n+1)) :
      w y = (χ t)⁻¹ / H x * H ⟨y,hy.1,fun i => hseg (Ioo_subset_Icc_self (hy.2 i))⟩ := by
    let y' : Xi := ⟨y,hy.1,fun i => hseg (Ioo_subset_Icc_self (hy.2 i))⟩
    have he := hwVal y'
    change w y'.val = _
    rw [he,show χ t = fellerDoobEigenvalue rate t from rfl,fellerDoobEigenvalue_inv]
    change _ = ENNReal.ofReal (Real.exp (-rate * (t : ℝ))) /
      ENNReal.ofReal (evaluationDeterminant g x.val) * ENNReal.ofReal (evaluationDeterminant g y'.val)
    rw [← ENNReal.ofReal_div_of_pos (hPos x), ← ENNReal.ofReal_mul
      (div_nonneg (Real.exp_pos _).le (hPos x).le)]
    congr 1
    ring
  have hMass := lintegral_compact_chart_le_lifetimeDoob_prefix_survival Pdrv
    (fun _ hy => hseg (Ioo_subset_Icc_self hy)) x Y U hYm hYc hInit τ t hLife H χ w hw hwNorm hBall
  have hSmall : q < Q (openPathSurvival (Metric.ball (fun _ => x₀) (ε/2))
      (fun s ω => (Z s ω).val) t) := hwMass.trans_le hMass
  have hBig : Q (openPathSurvival (Metric.ball (fun _ => x₀) (ε/2)) (fun s ω => (Z s ω).val) t) ≤
      Q (openPathSurvival (Metric.ball (fun _ => x₀) ε) raw t) := by
    obtain ⟨d,hd⟩ := exists_dense_seq ℝ≥0
    apply measure_mono_ae
    filter_upwards [ae_all_iff.mpr (fun k => hRead (d k)),hRaw] with ω hEq hC hIn s _hs
    let B := (fun r => raw r ω) ⁻¹' Metric.closedBall (fun _ => x₀) (ε/2)
    have hClosed : IsClosed B := Metric.isClosed_closedBall.preimage hC.1
    have hRange : range d ⊆ B := by
      rintro _ ⟨k,rfl⟩
      change raw (d k) ω ∈ Metric.closedBall (fun _ => x₀) (ε/2)
      rw [hEq k]
      apply Metric.ball_subset_closedBall
      have he := hIn (min (d k) t) (min_le_right _ _)
      change (liveCarrierPath x U ((min (min (d k) t) t : ℝ≥0) : ℝ) ω).val ∈ _ at he
      rw [min_eq_left (min_le_right (d k) t)] at he
      exact he
    have hB := closure_minimal hRange hClosed (hd s)
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hB).trans_lt (by linarith [hε]))
  exact ⟨M,hZ,hQ,hInitial,hMK,hMark,fun s => Cref.path_measurable (min s t),
    hRead,hRaw,hSmall.trans_le hBig⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
