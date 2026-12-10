module

public import InterlacingDiffusions.Stochastic.LampertiInitialGenerator
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularLampertiChartWeight

/-! A locally C² lower representative satisfies its pointwise source
eigen-equation on the original nonregular joint start. The differential
equation follows from the all-time killed semigroup eigenrelation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ} {I : Set ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ ℱL : Filtration ℝ≥0 mΩ}
  {XB : Fin (n+2) → ℝ≥0 → Ω → ℝ} {a b : ℝ → ℝ}
  {x : interiorStrictChamber I (n+2)} {y : Ω → Fin (n+1) → ℝ}
  {K : ℝ≥0 → Kernel (UnequalInitialLive I (n+1)) (UnequalInitialLive I (n+1))}
  (C : UnequalCouplingBasis P ℱ ℱL XB a b x y K)
  {hXB : ∀ i, IsBrownianReal (XB i) P} {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {c : ℝ}
  (A : TwoLevelInteriorPrefixData P ℱ XB hXB hXBa hindX YB hYB hYBa hindY a b I c
    (InterlacingWallIndices.unequal (n+1)) C.observation C.lowerPush C.upperPush C.lifetime)

local notation "J" => (Fin (n+2) ⊕ Fin (n+1))
local notation "B" => Sum.elim XB YB
local notation "ϕ" => scalarLampertiPrimitive a c
local notation "dualDrift" => (fun r => deriv a r-b r)

include A in
/-- The physical generator at a strict lower start has the rate from
the source semigroup. Only local C² regularity of its representative is
used, so no scalar eigenfunction premise is needed for the determinant. -/
theorem lowerPhysicalGenerator_eq_eigen_of_killed_eigenrelation
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hcross : ∀ i j : J, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j : J, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω, B j t ω-B j s ω))
        inferInstance) (ℱ s) P)
    (z₀ : UnequalInitialLive I (n+1)) (y₀ : interiorStrictChamber I (n+1)) (rate : ℝ)
    (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
    (hh : Measurable h) (hPosFin : ∀ z, 0 < h z ∧ h z < ∞)
    (hEigen : ∀ d z, ∫⁻ z', h (liveYProjection z') ∂K d z =
      fellerDoobEigenvalue rate d * h (liveYProjection z))
    (hInit : ∀ᵐ ω ∂P, (C.observation 0 ω).2 = y₀.val)
    (H : (Fin (n+1) → ℝ) → ℝ) (hH : ContDiff ℝ 2 H)
    (O : Set (Fin (n+1) → ℝ)) (hO : IsOpen O)
    (hRep : ∀ v : interiorStrictChamber I (n+1), v.val ∈ O → (h v).toReal = H v.val)
    {l u : ℝ} (hlu : l ≤ u) (hSeg : Icc l u ⊆ I)
    (hBox : ∀ v : Fin (n+1) → ℝ, (∀ i, v i ∈ Icc l u) → v ∈ O)
    (hy₀ : ∀ i, y₀.val i ∈ Ioo l u) :
    (∑ i, (a (y₀.val i)*vectorSecondPartial H i i y₀.val +
      (deriv a (y₀.val i)-b (y₀.val i))*vectorPartial H i y₀.val)) = rate*H y₀.val := by
  let d (ω : Ω) := A.clock 0 ω
  let S := (A.exists_lampertiPrefixData 0 R hc (fun N _ => hNull N)).some
  let yLam (t : ℝ≥0) (ω : Ω) (i : Fin (n+1)) := S.path t ω (Sum.inr i)
  let q (t : ℝ≥0) (ω : Ω) := compactVectorSensor (ϕ l) (ϕ u) (yLam t ω)
  let ρ (ω : Ω) := min (d ω) (boundedClosedExitTime q 1 ω)
  have hqa : StronglyAdapted ℱ q := by
    intro t
    letI : MeasurableSpace Ω := ℱ t
    have he : Measurable (yLam t) := Measurable.of_eval fun i =>
      (measurable_pi_apply (Sum.inr i)).comp (S.path_adapted t).measurable
    exact ((compactVectorSensor_continuous _ _).comp_stronglyMeasurable he.stronglyMeasurable)
  have hqc (ω : Ω) : Continuous (fun t => q t ω) :=
    (compactVectorSensor_continuous _ _).comp (continuous_pi fun i =>
      (continuous_apply _).comp (S.path_continuous ω))
  have hρ : IsStoppingTime ℱ (fun ω => (ρ ω : WithTop ℝ≥0)) := by
    simpa only [ρ,d,WithTop.coe_min] using (A.clock_isStoppingTime 0).min
      (boundedClosedExitTime_isStoppingTime_of_continuous ℱ q hqa hqc 1)
  have hCut : ∀ ω, ρ ω ≤ A.clock 0 ω := fun _ => min_le_left _ _
  have hT : ∀ ω, ρ ω ≤ 1 := fun ω => (min_le_right _ _).trans (boundedClosedExitTime_le q 1 ω)
  have hm := R.lampertiPrimitive_strictMonoOn hc
  have hl := hSeg ⟨le_rfl,hlu⟩
  have hu := hSeg ⟨hlu,le_rfl⟩
  have hPos : ∀ᵐ ω ∂P, 0 < q 0 ω := by
    filter_upwards [S.physical_path,hInit] with ω hp he
    apply compactVectorSensor_pos_iff.mpr
    intro i
    change yLam 0 ω i ∈ Ioo (ϕ l) (ϕ u)
    have h := congrFun (hp 0 bot_le) (Sum.inr i)
    change yLam 0 ω i = ϕ ((C.observation 0 ω).2 i) at h
    rw [h,he]
    exact ⟨hm hl (y₀.property.2 i) (hy₀ i).1,hm (y₀.property.2 i) hu (hy₀ i).2⟩
  have hρpos : ∀ᵐ ω ∂P, 0 < ρ ω := by
    filter_upwards [hPos] with ω hp
    exact lt_min (A.clock_pos 0 ω)
      (boundedClosedExitTime_pos_of_positive_initial q 1 ω (hqc ω) hp zero_lt_one)
  have hYRange : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i, (C.observation t ω).2 i ∈ Icc l u := by
    filter_upwards [hPos,S.physical_path,A.lower_range] with ω hInitQ hPath hY t ht i
    have htκ := ht.trans (hCut ω)
    have hiI : (C.observation t ω).2 i ∈ I := A.chart.inside 0 (hY 0 t htκ i)
    have htq : t ≤ boundedClosedExitTime q 1 ω := ht.trans (min_le_right _ _)
    have hSensor := closedExit_sensor_nonneg_through q 1 ω (hqc ω) hInitQ.le t htq
    have hC := compactVectorSensor_nonneg_iff.mp hSensor i
    have he := congrFun (hPath t htκ) (Sum.inr i)
    change yLam t ω i = ϕ ((C.observation t ω).2 i) at he
    change yLam t ω i ∈ Icc (ϕ l) (ϕ u) at hC
    rw [he] at hC
    exact ⟨(hm.le_iff_le hl hiI).mp hC.1,(hm.le_iff_le hiI hu).mp hC.2⟩
  obtain ⟨g,hg,_,hgEq⟩ := R.exists_lampertiInverse_C2_extension hc hlu hSeg
  let D := nnrealKilledRandomInitialDoobDensity z₀ C.observation C.lifetime
    (h ∘ liveYProjection) (fellerDoobEigenvalue rate)
  obtain ⟨hD,hD0,hProb⟩ := UnequalCouplingBasis.lowerDoobDensity_martingale
    C z₀ rate h R.isOpen hh hPosFin hEigen
  let W := lowerDiscountWeight (X := Fin (n+2)) g H rate (h y₀).toReal
  have hW := contDiff_lowerDiscountWeight (X := Fin (n+2)) hg hH rate (h y₀).toReal
  have hRange : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, (C.observation t ω).2 ∈ O ∧
      ∀ i, g (ϕ ((C.observation t ω).2 i)) = (C.observation t ω).2 i := by
    filter_upwards [hYRange] with ω he t ht
    refine ⟨hBox _ (he t ht),fun i => ?_⟩
    exact (hgEq _ (he t ht i)).self_of_nhds.trans (R.lampertiInverse_lamperti hc (hSeg (he t ht i)))
  have hWRep := lowerDoobDensity_eq_lowerDiscountWeight_on_prefix C S R hc z₀ y₀ rate h hInit
    g H O hO hH.continuous.continuousOn hRep ρ (Eventually.of_forall hCut) hRange D
    (Eventually.of_forall fun _ _ => rfl)
  let l' := A.chart.lower 0
  let u' := A.chart.upper 0
  obtain ⟨M,hM⟩ := exists_unitTimeSpace_partial_bound_on_box W hW 1 (ϕ l') (ϕ u')
  have hBound : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, ∀ i,
      ‖vectorPartial W (Sum.inr i) (timeSpaceState S.path t ω)‖ ≤ (M : ℝ) := by
    filter_upwards [S.physical_path,A.upper_range,A.lower_range] with ω hPath hX hY t ht i
    have htκ := ht.trans (hCut ω)
    have hMap (w : ℝ) (hw : w ∈ Icc l' u') : ϕ w ∈ Icc (ϕ l') (ϕ u') := by
      have hL := A.chart.inside 0 (show l' ∈ Icc l' u' from ⟨le_rfl,hw.1.trans hw.2⟩)
      have hR := A.chart.inside 0 (show u' ∈ Icc l' u' from ⟨hw.1.trans hw.2,le_rfl⟩)
      exact ⟨hm.monotoneOn hL (A.chart.inside 0 hw) hw.1,
        hm.monotoneOn (A.chart.inside 0 hw) hR hw.2⟩
    apply hM _ ⟨t.coe_nonneg,show (t:ℝ) ≤ 1 from by exact_mod_cast ht.trans (hT ω)⟩
    intro q
    change S.path t ω q ∈ Icc (ϕ l') (ϕ u')
    rw [hPath t htκ]
    cases q with
    | inl i => exact hMap _ (hX 0 t htκ i)
    | inr i => exact hMap _ (hY 0 t htκ i)
  let G := (∑ i, (a (y₀.val i)*vectorSecondPartial H i i y₀.val +
    dualDrift (y₀.val i)*vectorPartial H i y₀.val)) - rate*H y₀.val
  have hGen : ∀ᵐ ω ∂P, unitItoGenerator (S.drift 0 ω) W (timeSpaceState S.path 0 ω) =
      G / (h y₀).toReal := by
    filter_upwards [S.physical_path,S.physical_drift,hInit] with ω hPath hDr he
    have hv (i : Fin (n+1)) : timeSpaceState S.path 0 ω (Sum.inr (Sum.inr i)) = ϕ (y₀.val i) := by
      change S.path 0 ω (Sum.inr i) = _
      rw [hPath 0 bot_le,he]
      rfl
    have hβ (i : Fin (n+1)) : S.drift 0 ω (Sum.inr i) = scalarDiffusionGenerator a dualDrift ϕ (y₀.val i) := by
      rw [hDr 0 bot_le,he]
      rfl
    rw [lowerDiscountWeight_unitItoGenerator_eq_physical R.dual hc hg hH rate (h y₀).toReal
      (timeSpaceState S.path 0 ω) y₀.val y₀.property.2 hv (fun i => hgEq _ (Ioo_subset_Icc_self (hy₀ i)))
      (S.drift 0 ω) hβ]
    change Real.exp (-rate*(↑(0:ℝ≥0) : ℝ)) / (h y₀).toReal * G = _
    simp only [NNReal.coe_zero,mul_zero,Real.exp_zero,div_eq_mul_inv,mul_comm,mul_one]
  have hZero := S.initialWeightGenerator_eq_zero hNull hcross hjoint ρ hρ hρpos
    (Eventually.of_forall hCut) 1 zero_lt_one W hW M hBound
    (fun i v => (lowerDiscountWeight_upper_partials hg hH rate (h y₀).toReal v i).1)
    D hD hD0 (Eventually.of_forall fun ω => nnrealKilledRandomInitialDoobDensity_nonneg
      z₀ C.observation C.lifetime (h ∘ liveYProjection) (fellerDoobEigenvalue rate) 1 ω)
    (hProb 1) (hWRep.mono fun ω he t ht => (he t ht).2)
    (hWRep.mono fun ω he t ht => (he t ht).1) _ hGen
  have hh₀ : (h y₀).toReal ≠ 0 := (ENNReal.toReal_pos (hPosFin y₀).1.ne' (hPosFin y₀).2.ne).ne'
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hZero).resolve_right hh₀)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
