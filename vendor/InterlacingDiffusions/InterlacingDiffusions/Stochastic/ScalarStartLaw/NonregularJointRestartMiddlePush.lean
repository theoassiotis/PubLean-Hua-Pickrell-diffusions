module

public import InterlacingDiffusions.Stochastic.WeightedIntervalPushOriginalChart
public import InterlacingDiffusions.Stochastic.WeightedIntervalPushCanonical
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularMiddleChartWeight
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularChartDensityProgressive
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularJointStateRestartKernel

/-! The interior stopped physical regulators on the actual Borel
strict joint restart rows. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1400000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon PositiveTimePathLaw

variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k) {n : ℕ}

local notation "S" => UnequalInitialLive I (n+1)
local notation "V" => ReflectedPathValues (Fin (n+2)) (Fin (n+1))

variable (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞)

variable {v : ℝ} (hv : v ∈ I)
  (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
  (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
  (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
  (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
    (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
  (hh : Measurable h) (hPos : ∀ y, 0 < h y ∧ h y < ∞)
  (hEigen : ∀ t y, ∫⁻ y', h y' ∂actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc
      (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) t y = fellerDoobEigenvalue rate t * h y)
local notation "M" =>
  actualNonregularJointDoobTransitionFamily F₀ G₀ R hNull hc hk rate h hv hLower hUpper
    Lb K hb hρ hNoise hh hPos hEigen

local notation "φ" => scalarLampertiPrimitive a c
local notation "d" => (fun z => deriv a z-b z)
local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)

include hyb in
/-- Each physical moving-wall regulator of the interior coordinate is
bounded on the common stopped chart of the genuine strict joint row. -/
theorem nonregularJointRestartRow_lintegral_stoppedMiddlePush_le
    (z₀ : S) (z : NonregularUnequalStrictState I (n+1)) (ν : Measure C(ℝ≥0,V))
    (hRow : NonregularJointRestartRow a b z₀ z.val M ν)
    (T : ℝ≥0) (l u : ℝ) (hlu : l ≤ u) (hSeg : Icc l u ⊆ I)
    (hInit : 0 ≤ jointIntervalChartSensor l u z.val.val)
    (H : (Fin (n+1) → ℝ) → ℝ) (hH : ContDiff ℝ 2 H)
    (O : Set (Fin (n+1) → ℝ)) (hO : IsOpen O)
    (hBox : ∀ v : Fin (n+1) → ℝ, (∀ j, v j ∈ Icc l u) → v ∈ O)
    (hRep : ∀ v : interiorStrictChamber I (n+1), v.val ∈ O → (h v).toReal = H v.val)
    (hGen : ∀ v : interiorStrictChamber I (n+1), (∀ j, v.val j ∈ Icc l u) →
      (∑ j, (a (v.val j)*vectorSecondPartial H j j v.val + d (v.val j)*vectorPartial H j v.val)) =
        rate*H v.val)
    (Dx Dy Kg m : ℝ≥0)
    (hDx : ∀ z ∈ Icc l u, |scalarDiffusionGenerator a b φ z| ≤ (Dx : ℝ))
    (hDy : ∀ z ∈ Icc l u, |scalarDiffusionGenerator a d φ z| ≤ (Dy : ℝ))
    (hKg : ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, x < y → (φ y-φ x)⁻¹ ≤ (Kg : ℝ)*(y-x)⁻¹)
    (hm : 0 < m) (hSlope : ∀ x ∈ Icc l u, (m : ℝ) ≤ scalarLampertiSlope a x)
    (i : Fin (n+2)) (j : Fin n)
    (hLowerWall : (InterlacingWallIndices.unequal (n+1)).lower i = some j.castSucc)
    (hUpperWall : (InterlacingWallIndices.unequal (n+1)).upper i = some j.succ)
    (lower : Bool) :
    (∫⁻ p, coincidenceStoppedPushPayoff (jointIntervalChartSensor l u) T lower i
      (canonicalReflectedPositionPushPaths p) ∂ν) ≤
        ENNReal.ofReal ((↑(m⁻¹) : ℝ)*((φ u-φ l)/4)) +
        ∫⁻ p, coincidenceStoppedOccupationPayoff (jointIntervalChartSensor l u) T
          (fun z : Pair => ENNReal.ofReal ((↑(m⁻¹) : ℝ)*physicalChartPushCost a l u H (Dx+2*Dy) Kg z.2))
          (canonicalReflectedPositionPushPaths p) ∂ν := by
  obtain ⟨C,ν',F,hRow',hStart,_,_,hF,hFPath,hLaw,hHorizon,hB,hBa,hInd,⟨A⟩⟩ :=
    exists_actualNonregularUnequalJointStartFullLaw_withPrefixes F₀ G₀ R hNull hc hk
      rate h hv hLower hUpper Lb Ly K hb hyb hρ hNoise hh hPos hEigen z₀ z
  rw [hRow.law_eq R hRow']
  let q := ⌈T⌉₊
  have hTq : T ≤ (q : ℝ≥0) := Nat.le_ceil _
  let _ := (hHorizon q).1
  let x : interiorStrictChamber I (n+2) := ⟨z.val.val.1,z.property.1,z.val.property.2.2.1⟩
  let y : StrictUnequalInitialFibre x := ⟨z.val.val.2,z.property.2⟩
  let μ := Measure.dirac y
  let IX := Fin (n+2) ⊕ Fin (n+1)
  let P₁ := constructedBrownianDriverMeasure IX
  let B₁ := constructedBrownianDriver IX
  let _ : IsProbabilityMeasure P₁ := constructedBrownianDriverMeasure_probability IX
  let _ : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  let Pj := (μ.prod P₁).completion
  let _ : IsProbabilityMeasure Pj := completion_probability _
  let Ω := InitialProductSpace μ P₁
  let ℱj := initialProductCompleteFiltration μ P₁
    (driverVectorNaturalFiltration B₁ (constructedCouplingDriver_measurable IX))
  let y₀ := liveYProjection z.val
  let Q := nnrealKilledRandomInitialDoobMeasure Pj z₀ C.observation C.lifetime
    (h ∘ liveYProjection) (fellerDoobEigenvalue rate) (q : ℝ≥0)
  let _ : IsProbabilityMeasure Q := (hHorizon q).1
  have htB := (hHorizon q).2.1
  have hAlive := (hHorizon q).2.2
  have hFRead := Filter.Eventually.mono
    (Filter.Eventually.and (htB.absolutelyContinuous.ae_le hFPath) hAlive) fun _ he => he.1 q he.2
  have hFm := (hF q).mono (Filtration.le _ _) le_rfl
  let p (ω : Ω) := canonicalReflectedPositions (extendByConstant (q : ℝ≥0) (F q ω))
  have hp : Measurable p := measurable_canonicalReflectedPositions.comp
    ((measurable_extendByConstant _).comp hFm)
  have hpRead : ∀ᵐ ω ∂Q, ∀ t ≤ T, p ω t = C.observation t ω := by
    filter_upwards [hFRead] with ω hf t ht
    have he := hf ⟨t,ht.trans hTq⟩
    change (extendByConstant (q : ℝ≥0) (F q ω) t).1 = _
    rw [extendByConstant_apply_of_le _ (ht.trans hTq)]
    exact congrArg Prod.fst he
  have hInitY : ∀ᵐ ω ∂Pj, (C.observation 0 ω).2 = y₀.val :=
    hStart.mono fun _ he => congrArg Prod.snd he
  have hInitChart : ∀ᵐ ω ∂Pj, 0 ≤ jointIntervalChartSensor l u (C.observation 0 ω) :=
    hStart.mono fun _ he => he.symm ▸ hInit
  have hNullJ (N : Set Ω) (hN : Pj N = 0) : MeasurableSet[ℱj 0] N :=
    initialProductCompleteFiltration_null_initial μ P₁ _ N hN
  let pKilled := actualUnequalFellerBlockKernel (n := n+1) F₀ G₀ R hNull hc hk
  let _ (t : ℝ≥0) : IsFiniteKernel (pKilled t) :=
    actualUnequalFellerBlockKernel_isFinite F₀ G₀ R hNull hc hk hv hLower hUpper t
  have hPair (t : ℝ≥0) (w : S) : (∫⁻ u, h (liveYProjection u) ∂pKilled t w) =
      fellerDoobEigenvalue rate t * h (liveYProjection w) :=
    eigen_comp_projection measurable_liveYProjection (pKilled t)
      (actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) t)
      (actualUnequalFellerBlockKernel_project_y F₀ G₀ R hNull hc hk hv hLower hUpper t) hh (hEigen t) w
  obtain ⟨D,hDp,hDM,hDA,hDMeasure⟩ := exists_progressive_lowerDoobDensity C A hNullJ z₀
    R.isOpen rate h hh hPos hPair
  have hQ : Q = Pj.withDensity (fun ω => ENNReal.ofReal (D (q : ℝ≥0) ω)) := (hDMeasure q).symm
  have hDA0 := (UnequalCouplingBasis.lowerDoobDensity_martingale C z₀ rate h R.isOpen hh hPos hPair).2.1
  have hD0 : D 0 =ᵐ[Pj] 1 := by
    filter_upwards [hDA,hDA0] with ω hω h₀
    exact (hω 0).trans h₀
  have hDNonneg : 0 ≤ᵐ[Pj] D (q : ℝ≥0) := by
    filter_upwards [hDA] with ω he
    rw [he]
    exact nnrealKilledRandomInitialDoobDensity_nonneg z₀ C.observation C.lifetime
      (h ∘ liveYProjection) (fellerDoobEigenvalue rate) q ω
  have hAliveT := hAlive.mono fun _ he => (WithTop.coe_le_coe.mpr hTq).trans_lt he
  obtain ⟨g,hg,_,hgEq⟩ := R.exists_lampertiInverse_C2_extension hc hlu hSeg
  let cost (p : Pair) := physicalChartPushCost a l u H (Dx+2*Dy) Kg p.2
  have hCost : Measurable cost := (measurable_physicalChartPushCost R hlu hSeg H hH (Dx+2*Dy) Kg).comp measurable_snd
  have hCost₀ (p : Pair) : 0 ≤ cost p := physicalChartPushCost_nonneg a l u H _ _ p.2
  have hGap₀ : 0 < φ (y₀.val j.succ) - φ (y₀.val j.castSucc) :=
    sub_pos.mpr (R.lampertiPrimitive_strictMonoOn hc (y₀.property.2 _) (y₀.property.2 _)
      (y₀.property.1 j.castSucc_lt_succ))
  let ε := min (φ (y₀.val j.succ)-φ (y₀.val j.castSucc)) 1
  have hε : 0 < ε := lt_min hGap₀ zero_lt_one
  have hInitialGap : ∀ᵐ ω ∂Pj, ε ≤ φ ((C.observation 0 ω).2 j.succ)-φ ((C.observation 0 ω).2 j.castSucc) :=
    hInitY.mono fun ω he => by rw [he]; exact min_le_left _ _
  obtain ⟨_,_,_,hcross,hjoint⟩ := initialProductComplete_driverVector_contract μ P₁ B₁
    (constructedBrownianDrivers_contract IX).1 (constructedCouplingDriver_measurable IX)
    (constructedBrownianDrivers_iIndepFun_paths IX)
  have hOriginal := A.lintegral_middle_stoppedChartPush_le R hc hNullJ
    (by intro i j hij s t hst; cases i <;> cases j <;> exact hcross _ _ hij s t hst)
    (by intro i j hij s t hst; cases i <;> cases j <;> exact hjoint _ _ hij s t hst)
    D hDM hDp hD0 T q hTq hDNonneg Q hQ hAliveT p hp hpRead l u hlu hSeg hInitChart
    i j.castSucc_lt_succ hLowerWall hUpperWall g H hg hH rate (h y₀).toReal
    ε hε (min_le_right _ _) hInitialGap (m : ℝ) (by exact_mod_cast hm) hSlope cost hCost hCost₀
    (actualMiddleChartWeight_prefix_spec C R hc z₀ y₀ rate h hPos hInitY D hDA
      g hg H hH O hO hRep hSeg hBox hgEq hGen Dx Dy Kg hDx hDy hKg i j) lower
  have hZero : ∀ᵐ ω ∂Q, C.lowerPush 0 ω i = 0 ∧ C.upperPush 0 ω i = 0 := by
    apply htB.absolutelyContinuous.ae_le
    filter_upwards [A.upper_eq,(A.upperEquation 0 i).lower_zero,(A.upperEquation 0 i).upper_zero]
      with ω he hL hU
    exact ⟨((he 0 0 bot_le i).2.1).symm.trans hL,((he 0 0 bot_le i).2.2).symm.trans hU⟩
  have hCanonical := lintegral_canonicalChartMiddlePush_le_of_horizonLaw ν' Q q (F q) hFm (hLaw q)
    T hTq (jointIntervalChartSensor l u) C.observation C.lowerPush C.upperPush _
    hFRead lower i hZero (fun p => ENNReal.ofReal (cost p)) hCost.ennreal_ofReal
    (ENNReal.ofReal ((m : ℝ)⁻¹*((φ u-φ l)/4))) (ENNReal.ofReal (m : ℝ)⁻¹) hOriginal
  have hScale (p : Pair) : ENNReal.ofReal (m : ℝ)⁻¹ * ENNReal.ofReal (cost p) =
      ENNReal.ofReal ((↑(m⁻¹) : ℝ)*physicalChartPushCost a l u H (Dx+2*Dy) Kg p.2) := by
    rw [NNReal.coe_inv,ENNReal.ofReal_mul (inv_nonneg.mpr m.coe_nonneg)]
  simp only [NNReal.coe_inv, hScale] at hCanonical ⊢
  exact hCanonical

end InterlacingDiffusions.Stochastic.ScalarStartLaw
