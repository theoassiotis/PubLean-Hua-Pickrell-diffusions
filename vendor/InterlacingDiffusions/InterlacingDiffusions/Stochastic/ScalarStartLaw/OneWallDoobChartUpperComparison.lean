module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallDoobChartPrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactLampertiDoobUpperComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeDoobChartSurvival
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallUpperKilledCarrierReference
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.UniformLampertiChartDoobSurvival

/-! Upper chart domination for the actual one-wall killed carrier. -/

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


local notation "V" => constructedOneWallUpperFamilies (W := W) (n := n) R D L hb hρ hNoise


/-- Finite-horizon actual Doob reference, restricted to its physical
compact chart, is dominated by the Gaussian Dyson terminal law. -/
theorem exists_oneWallDoob_chart_terminalMeasure_le_gaussianDyson
    (K : ℝ≥0 → Kernel Xi Xi) [∀ t, IsSFiniteKernel (K t)]
  (hK0 : K 0 = Kernel.id)
  (hRef : ∀ x : Xi,
    let z (i : Ids) : ↑(insert wall I : Set ℝ) := ⟨x.val i,mem_insert_of_mem _ (x.property.2 i)⟩
    OneWallUpperKilledCarrierReference Pdrv Fdrv wall x K
      (oneWallUpperVectorPath V z) (oneWallUpperJointClock V z))
  {c : ℝ} (hc : c ∈ I)

    {l u : ℝ} (hlu : l ≤ u) (hseg : Icc l u ⊆ I)
    {β : ℝ → ℝ} {Lβ Mβ : ℝ≥0} (hβ : LipschitzWith Lβ β) (hM : ∀ z, |β z| ≤ (Mβ : ℝ))
    (hβeq : ∀ z ∈ Icc l u, β (scalarLampertiPrimitive a c z) =
      scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) z)
    (x : Xi) (hx : ∀ i, x.val i ∈ Ioo l u) {T : ℝ≥0} (hT : 0 < T) (hTC : T < 1)
    (g : Ids → ℝ → ℝ) (rate : ℝ)
    (hMeas : Measurable (fun z : Xi => evaluationDeterminant g z.val))
    (hPos : ∀ z : Xi, 0 < evaluationDeterminant g z.val)
    (hEig : ∀ t y, ∫⁻ z, ENNReal.ofReal (evaluationDeterminant g z.val) ∂K t y =
      fellerDoobEigenvalue rate t * ENNReal.ofReal (evaluationDeterminant g y.val))
    (C₀ : ℝ≥0)
    (hResidual : ∀ z ∈ interiorStrictChamber (Ioo l u) (n+1),
      Real.exp (-rate * T) * (lampertiDeterminantWeight g (scalarLampertiPrimitive a c) z /
        lampertiDeterminantWeight g (scalarLampertiPrimitive a c) x.val) ≤ (C₀ : ℝ)) :
    let φ := scalarLampertiPrimitive a c
    let H (z : Xi) := ENNReal.ofReal (evaluationDeterminant g z.val)
    let z (i : Ids) : ↑(insert wall I : Set ℝ) := ⟨x.val i,mem_insert_of_mem _ (x.property.2 i)⟩
    let U := oneWallUpperVectorPath V z
    let τ := oneWallUpperJointClock V z
    let Q := nnrealKilledRandomInitialDoobMeasure Pdrv x U τ H (fellerDoobEigenvalue rate) T
    let Z (s : ℝ≥0) (ω : Ωdrv) := liveCarrierPath x U (min s T : ℝ≥0) ω
    let raw (s : ℝ≥0) (ω : Ωdrv) := U (min s T) ω
    ∃ F : MarkovTransitionFamily Xi, ∃ hZ : ∀ s, StronglyMeasurable (Z s),
      IsProbabilityMeasure Q ∧ Q.map (Z 0) = Measure.dirac x ∧
      (∀ s t, F.kernel s t = hTransform (K (min t T-min s T))
        (fellerDoobEigenvalue rate (min t T-min s T)) H) ∧
      HasNaturalMarkovProperty Q Z hZ F ∧
      (∀ s, Measurable (raw s)) ∧ (∀ s, raw s =ᵐ[Q] fun ω => (Z s ω).val) ∧
      (∀ᵐ ω ∂Q, Continuous (fun s => raw s ω)) ∧
      ((Q.restrict (openPathSurvival (interiorStrictChamber (Ioo l u) (n+1)) raw T)).map
        (lampertiCoordinates a c ∘ raw T)) ≤
        (ENNReal.ofReal (Real.exp (((n+1 : ℕ) : ℝ) *
          ((Mβ : ℝ) * (φ u - φ l) + (Lβ : ℝ) * T + (Mβ : ℝ)^2 / 2 * T))) *
          (C₀ : ℝ≥0∞)) • (gaussianDyson (n+1) T (lampertiChamber R hc x)).map Subtype.val := by
  classical
  intro φ H z U τ Q Z raw
  let χ := fellerDoobEigenvalue rate
  have hAdd (s t : ℝ≥0) : K (s+t) = K t ∘ₖ K s := by
    rcases eq_zero_or_pos t with rfl | ht
    · rw [add_zero,hK0,Kernel.id_comp]
    ext1 x
    have C := hRef x
    have he := C.transitions s (s+t) (lt_add_of_pos_right _ ht) univ MeasurableSet.univ
    rw [Measure.restrict_univ,C.rows (s+t),C.rows s,add_tsub_cancel_left] at he
    exact he.trans (Kernel.comp_apply _ _ _).symm
  have hCap : T < scalarInteriorHorizon 0 := by simpa [scalarInteriorHorizon] using hTC
  let X (i : Ids) : I := ⟨x.val i,x.property.2 i⟩
  let F₀ := (exists_scalarInteriorExhaustion R.isOpen R.ordConnected hc).some
  let G (i : Ids) := (exists_lifetimeScalarKernelFamily_of_regular (Cdrv.1 i) Fdrv
    (Cdrv.2.1 i) (Cdrv.2.2.1 i) (fun A _ hA => Cdrv.2.2.2.2.2 A hA) R hc F₀).some
  let E₀ (i : Ids) := (exhaustionAtStart F₀ (startingStage F₀ (X i))
    (mem_startingStage F₀ (X i))).withFirst R.ordConnected (hx i) hseg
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
  have hJoint := nnrealKilledRandomInitialDoobMeasure_joint_natural_markov
    Pdrv x U τ Fdrv Cref.survival_measurable Cref.observation_adapted K hK0 hAdd H
    hMeas.ennreal_ofReal (fun y => ⟨ENNReal.ofReal_pos.mpr (hPos y),ENNReal.ofReal_lt_top⟩)
    χ (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_pos_finite rate)
    (fellerDoobEigenvalue_add rate) hEig Cref.transitions hAlive T
  dsimp only at hJoint
  obtain ⟨hQ,hStart,M,hZ,hMK,hMark⟩ := hJoint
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
    Pdrv x U τ H χ T (Cref.survival_measurable T)
  have hRead (s : ℝ≥0) : raw s =ᵐ[Q] fun ω => (Z s ω).val := by
    filter_upwards [hSurv,hAC.ae_le (Cref.fixedTime_interior (min s T))] with ω hω hI
    have he := liveCarrierPath_coe_of_mem x U (min s T : ℝ≥0) ω (by
      simpa only [Real.toNNReal_coe] using hI (hω _ (min_le_right _ _)))
    simpa only [raw,Z,Real.toNNReal_coe] using he.symm
  have hRaw : ∀ᵐ ω ∂Q, Continuous (fun s => raw s ω) ∧ ∀ s, raw s ω ∈ Xw := by
    filter_upwards [hSurv,hAC.ae_le (Cref.continuous_physical T)] with ω hω hPath
    exact ⟨(hPath (hω T le_rfl)).1,fun s => (hPath (hω T le_rfl)).2 _ (min_le_right _ _)⟩
  refine ⟨M,hZ,hQ,hInitial,hMK,hMark,(fun s => Cref.path_measurable (min s T)),hRead,
    hRaw.mono (fun _ hw => hw.1),?_⟩
  let Y (s : ℝ≥0) (ω : Ωdrv) (i : Ids) := (S i).path s ω
  have hYm (s : ℝ≥0) : Measurable (Y s) := Measurable.of_eval fun i =>
    (((S i).adapted s).mono ((Fdrv).le s)).measurable
  have hYc (ω : Ωdrv) : Continuous (fun s => Y s ω) := continuous_pi fun i => (S i).continuous_path ω
  have hPrefix (i : Ids) := oneWall_compactChartPrefix_ae R D hseg (hx i)
    (scalarInteriorHorizon_pos 0) (S i) (C i) (hC i) ((G i).interior (X i)) ((V i).actual (z i))
  have hLife : ∀ᵐ ω ∂Pdrv,
      (ω ∈ openPathSurvival (interiorStrictChamber (Ioo l u) (n+1)) Y T →
        (T : WithTop ℝ≥0) < τ ω ∧ ∀ s ≤ T, U s ω = Y s ω) ∧
      (ω ∈ openPathSurvival (interiorStrictChamber (Ioo l u) (n+1)) U T →
        ω ∈ openPathSurvival (interiorStrictChamber (Ioo l u) (n+1)) Y T) := by
    filter_upwards [ae_all_iff.mpr hPrefix,
      ae_lt_oneWallUpperJointClock_iff V z R D L hb hρ hNoise T] with ω hP hτ
    have hMatch (hY : ω ∈ openPathSurvival (interiorStrictChamber (Ioo l u) (n+1)) Y T) :
        ∀ s ≤ T, U s ω = Y s ω := by
      intro s hs
      funext i
      exact ((hP i T hCap).2 (fun q hq => (hY q hq).2 i)).2 s hs
    constructor
    · intro hY
      refine ⟨hτ.mpr ⟨?_,fun i => ((hP i T hCap).2 (fun q hq => (hY q hq).2 i)).1⟩,hMatch hY⟩
      rintro ⟨s,hs,hColl⟩
      change ¬ Function.Injective (U s ω) at hColl
      rw [hMatch hY s hs] at hColl
      exact hColl (hY s hs).1.injective
    · intro hU
      have hY (i : Ids) := (hP i T hCap).1.mpr (fun q hq => (hU q hq).2 i)
      intro s hs
      have he : U s ω = Y s ω := by
        funext i
        exact ((hP i T hCap).2 (hY i)).2 s hs
      rw [← he]
      exact hU s hs
  let w (y : Ids → ℝ) := ENNReal.ofReal (Real.exp (-rate * T) *
    (evaluationDeterminant g y / evaluationDeterminant g x.val))
  have hwNorm (y) (hy : y ∈ interiorStrictChamber (Ioo l u) (n+1)) :
      w y = (fellerDoobEigenvalue rate T)⁻¹ / H x * H ⟨y,hy.1,fun i => hseg (Ioo_subset_Icc_self (hy.2 i))⟩ := by
    dsimp [w,H]
    rw [fellerDoobEigenvalue_inv,ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_div_of_pos (hPos x)]
    simp only [div_eq_mul_inv]
    ac_rfl
  let Φ (y : Ids → ℝ) (i : Ids) := retractCoefficient φ l u hlu (y i)
  have hΦ : Continuous Φ := continuous_pi fun i =>
    (retractCoefficient_uniformContinuous hlu ((R.lampertiPrimitive_contDiffOn hc).continuousOn.mono hseg)).continuous.comp
      (continuous_apply i)
  have hObs : ∀ y ∈ interiorStrictChamber (Ioo l u) (n+1), lampertiCoordinates a c y = Φ y := fun y hy =>
    funext fun i => (retractCoefficient_eq hlu (Ioo_subset_Icc_self (hy.2 i))).symm
  have he := oneWallDoob_chart_terminalMeasure_eq Pdrv
    (fun _ hy => hseg (Ioo_subset_Icc_self hy)) x Y U hYm hYc hInit τ T
    (Cref.survival_measurable T) hLife H (fellerDoobEigenvalue rate) w hwNorm
    (lampertiCoordinates a c) Φ hΦ.measurable hObs
  change ((Q.restrict (openPathSurvival (interiorStrictChamber (Ioo l u) (n+1)) raw T)).map
    (lampertiCoordinates a c ∘ raw T)) ≤ _
  rw [he]
  exact compactLamperti_rank_Doob_terminalMeasure_upper R hc hlu hseg hβ hM hβeq
    x hx hT hCap S Cmax hMax g rate hMeas C₀ hResidual

/-- One common interior chart and finite Gaussian constant, uniform in
strict starts in that chart and horizons less than one. -/
theorem exists_oneWallDoob_uniform_chart_terminalMeasure_le_gaussianDyson
    (K : ℝ≥0 → Kernel Xi Xi) [∀ t, IsSFiniteKernel (K t)]
  (hK0 : K 0 = Kernel.id)
  (hRef : ∀ x : Xi,
    let z (i : Ids) : ↑(insert wall I : Set ℝ) := ⟨x.val i,mem_insert_of_mem _ (x.property.2 i)⟩
    OneWallUpperKilledCarrierReference Pdrv Fdrv wall x K
      (oneWallUpperVectorPath V z) (oneWallUpperJointClock V z))
  {c : ℝ} (hc : c ∈ I)

    {Cd : ℝ≥0} (hdual : LipschitzOnWith Cd (fun z => deriv a z-b z) I)
    {z₀ : ℝ} (hz₀ : z₀ ∈ I)
    (g : Ids → ℝ → ℝ) (rate : ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (g j) z₀)
    (hW : derivativeDeterminant g z₀ ≠ 0)
    (hMeas : Measurable (fun z : Xi => evaluationDeterminant g z.val))
    (hPos : ∀ z : Xi, 0 < evaluationDeterminant g z.val)
    (hEig : ∀ t y, ∫⁻ z, ENNReal.ofReal (evaluationDeterminant g z.val) ∂K t y =
      fellerDoobEigenvalue rate t * ENNReal.ofReal (evaluationDeterminant g y.val)) :
    ∃ l u : ℝ, z₀ ∈ Ioo l u ∧ Icc l u ⊆ I ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ (x : Xi), (∀ i, x.val i ∈ Ioo l u) → ∀ T : ℝ≥0, 0 < T → T < 1 →
      let H (z : Xi) := ENNReal.ofReal (evaluationDeterminant g z.val)
      let z (i : Ids) : ↑(insert wall I : Set ℝ) := ⟨x.val i,mem_insert_of_mem _ (x.property.2 i)⟩
      let U := oneWallUpperVectorPath V z
      let τ := oneWallUpperJointClock V z
      let Q := nnrealKilledRandomInitialDoobMeasure Pdrv x U τ H (fellerDoobEigenvalue rate) T
      let Z (s : ℝ≥0) (ω : Ωdrv) := liveCarrierPath x U (min s T : ℝ≥0) ω
      let raw (s : ℝ≥0) (ω : Ωdrv) := U (min s T) ω
      ∃ F : MarkovTransitionFamily Xi, ∃ hZ : ∀ s, StronglyMeasurable (Z s),
        IsProbabilityMeasure Q ∧ Q.map (Z 0) = Measure.dirac x ∧
        (∀ s t, F.kernel s t = hTransform (K (min t T-min s T))
          (fellerDoobEigenvalue rate (min t T-min s T)) H) ∧
        HasNaturalMarkovProperty Q Z hZ F ∧
        (∀ s, Measurable (raw s)) ∧ (∀ s, raw s =ᵐ[Q] fun ω => (Z s ω).val) ∧
        (∀ᵐ ω ∂Q, Continuous (fun s => raw s ω)) ∧
        ((Q.restrict (openPathSurvival (interiorStrictChamber (Ioo l u) (n+1)) raw T)).map
          (lampertiCoordinates a c ∘ raw T)) ≤
          C • (gaussianDyson (n+1) T (lampertiChamber R hc x)).map Subtype.val := by
  let φ := scalarLampertiPrimitive a c
  obtain ⟨δ,hδ,hBall,hRatio⟩ := R.exists_lampertiDeterminantWeight_ratio_near_source hc hz₀ hg hW
    (show (0 : ℝ) < 1 from zero_lt_one)
  let l := z₀-δ/2
  let u := z₀+δ/2
  have hzChart : z₀ ∈ Ioo l u := ⟨by dsimp [l]; linarith,by dsimp [u]; linarith⟩
  have hlu := (hzChart.1.trans hzChart.2).le
  have hNear (z : ℝ) (hz : z ∈ Icc l u) : dist z z₀ < δ := by
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith only [show z₀-δ/2 ≤ z from hz.1,hδ],
      by linarith only [show z ≤ z₀+δ/2 from hz.2,hδ]⟩
  have hseg : Icc l u ⊆ I := fun z hz => hBall (Metric.mem_ball.mpr (hNear z hz))
  obtain ⟨β,Lβ,M,hβ,hM,hβeq⟩ := R.exists_bounded_lipschitz_lamperti_drift hb hdual hc hlu hseg
  let C₀ : ℝ≥0 := ⟨2 * Real.exp |rate|,by positivity⟩
  let A := ENNReal.ofReal (Real.exp (((n+1 : ℕ) : ℝ) *
    ((M : ℝ) * (φ u - φ l) + (Lβ : ℝ) + (M : ℝ)^2/2)))
  refine ⟨l,u,hzChart,hseg,A * (C₀ : ℝ≥0∞),ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top,?_⟩
  intro x hx T hT hTC
  have hTr : (T : ℝ) ≤ 1 := by exact_mod_cast hTC.le
  have hResidual (z : Fin (n+1) → ℝ) (hz : z ∈ interiorStrictChamber (Ioo l u) (n+1)) :
      Real.exp (-rate * T) *
        (lampertiDeterminantWeight g φ z / lampertiDeterminantWeight g φ x.val) ≤ (C₀ : ℝ) := by
    have hr := (hRatio x.val z x.property.1 hz.1
      (fun i => hNear _ (Ioo_subset_Icc_self (hx i)))
      (fun i => hNear _ (Ioo_subset_Icc_self (hz.2 i)))).2.2.2.2
    have hr₂ : lampertiDeterminantWeight g φ z / lampertiDeterminantWeight g φ x.val ≤ 2 := by
      change |lampertiDeterminantWeight g φ z / lampertiDeterminantWeight g φ x.val - 1| < 1 at hr
      linarith only [(abs_lt.mp hr).2]
    have hExp : Real.exp (-rate*(T : ℝ)) ≤ Real.exp |rate| := Real.exp_le_exp.mpr (calc
      -rate * (T : ℝ) ≤ |rate| * (T : ℝ) := mul_le_mul_of_nonneg_right (neg_le_abs rate) T.coe_nonneg
      _ ≤ |rate| * 1 := mul_le_mul_of_nonneg_left hTr (abs_nonneg _)
      _ = |rate| := mul_one _)
    change _ ≤ 2 * Real.exp |rate|
    calc
      _ ≤ Real.exp (-rate*(T : ℝ)) * 2 := mul_le_mul_of_nonneg_left hr₂ (Real.exp_pos _).le
      _ ≤ Real.exp |rate| * 2 := mul_le_mul_of_nonneg_right hExp (by norm_num)
      _ = _ := mul_comm _ _
  obtain ⟨F,hZ,hP,hInit,hKF,hMark,hRm,hReq,hCont,hComp⟩ :=
    exists_oneWallDoob_chart_terminalMeasure_le_gaussianDyson R D L hb hρ hNoise K hK0 hRef hc hlu hseg
      hβ hM hβeq x hx hT hTC g rate hMeas hPos hEig C₀ hResidual
  refine ⟨F,hZ,hP,hInit,hKF,hMark,hRm,hReq,hCont,hComp.trans ?_⟩
  apply Measure.le_iff.mpr
  intro S hS
  simp only [Measure.smul_apply,smul_eq_mul]
  apply mul_le_mul' _ le_rfl
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hTr Lβ.coe_nonneg
  have h₂ := mul_le_mul_of_nonneg_left hTr (show 0 ≤ (M : ℝ)^2/2 by positivity)
  linarith only [h₁,h₂]


end InterlacingDiffusions.Stochastic.ScalarStartLaw
