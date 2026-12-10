module

public import InterlacingDiffusions.Stochastic.WeightedIntervalPushActualPrefix
public import InterlacingDiffusions.Stochastic.DeterminantChartPushCost
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularKilledChartDensity
public import InterlacingDiffusions.Stochastic.LowerDiscountWeight

/-! The smooth chart weight on an actual unequal two-regular restart agrees
with its true lower likelihood on a compact interior prefix. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage

open ScalarStartLaw ScalarTwoRegularSiegmundFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ} {lo hi : ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ ℱL : Filtration ℝ≥0 mΩ}
  {XB : Fin (n+2) → ℝ≥0 → Ω → ℝ} {a b : ℝ → ℝ}
  {x : interiorStrictChamber (Ioo lo hi) (n+2)} {y : Ω → Fin (n+1) → ℝ}
  {K : ℝ≥0 → Kernel (twoRegularUnequalBlockLiveSet lo hi (n+1))
    (twoRegularUnequalBlockLiveSet lo hi (n+1))}
  (C : TwoRegularUnequalCouplingBasis P ℱ ℱL XB a b lo hi x y K)
  {c : ℝ}

local notation "I" => Ioo lo hi
local notation "Y" => interiorStrictChamber I (n+1)
local notation "φ" => scalarLampertiPrimitive a c
local notation "d" => (fun z => deriv a z-b z)

/-- Identify the actual lower likelihood with its smooth Lamperti test
on any genuine interior prefix and bound the corresponding shifted push cost. -/
theorem actualTwoRegularMiddleChartWeight_prefix_spec
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (z₀ : twoRegularUnequalBlockLiveSet lo hi (n+1)) (y₀ : Y) (rate : ℝ) (h : Y → ℝ≥0∞)
    (hPos : ∀ z, 0 < h z ∧ h z < ∞)
    (hInit : ∀ᵐ ω ∂P, (C.observation 0 ω).2 = y₀.val)
    (D : ℝ≥0 → Ω → ℝ)
    (hD : ∀ᵐ ω ∂P, ∀ t, D t ω = nnrealKilledRandomInitialDoobDensity z₀ C.observation C.lifetime
      (fun z : twoRegularUnequalBlockLiveSet lo hi (n+1) => h (liveYProjection z))
      (fellerDoobEigenvalue rate) t ω)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (H : (Fin (n+1) → ℝ) → ℝ) (hH : ContDiff ℝ 2 H)
    (O : Set (Fin (n+1) → ℝ)) (hO : IsOpen O)
    (hRep : ∀ v : Y, v.val ∈ O → (h v).toReal = H v.val)
    {l u : ℝ} (hSeg : Icc l u ⊆ I)
    (hBox : ∀ v : Fin (n+1) → ℝ, (∀ j, v j ∈ Icc l u) → v ∈ O)
    (hgEq : ∀ x ∈ Icc l u, g =ᶠ[𝓝 (φ x)] scalarLampertiInverse a I c)
    (hGen : ∀ v : Y, (∀ j, v.val j ∈ Icc l u) →
      (∑ j, (a (v.val j)*vectorSecondPartial H j j v.val + d (v.val j)*vectorPartial H j v.val)) =
        rate*H v.val)
    (Dx Dy Kg : ℝ≥0)
    (hDx : ∀ z ∈ Icc l u, |scalarDiffusionGenerator a b φ z| ≤ (Dx : ℝ))
    (hDy : ∀ z ∈ Icc l u, |scalarDiffusionGenerator a d φ z| ≤ (Dy : ℝ))
    (hKg : ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, x < y → (φ y-φ x)⁻¹ ≤ (Kg : ℝ)*(y-x)⁻¹)
    (i : Fin (n+2)) (k : Fin n)
    (path drift : ℝ≥0 → Ω → (Fin (n+2) ⊕ Fin (n+1)) → ℝ)
    (s : Ω → ℝ≥0)
    (hLiveClock : ∀ᵐ ω ∂P, (s ω : WithTop ℝ≥0) < C.lifetime ω)
    (hPath : ∀ᵐ ω ∂P, ∀ t ≤ s ω, path t ω =
      Sum.elim (fun i => φ ((C.observation t ω).1 i)) (fun j => φ ((C.observation t ω).2 j)))
    (hDrift : ∀ᵐ ω ∂P, ∀ t ≤ s ω, drift t ω =
      Sum.elim (fun i => scalarDiffusionGenerator a b φ ((C.observation t ω).1 i))
        (fun j => scalarDiffusionGenerator a d φ ((C.observation t ω).2 j)))
    (hChart : ∀ᵐ ω ∂P, ∀ t ≤ s ω, 0 ≤ jointIntervalChartSensor l u (C.observation t ω)) :
    ∀ᵐ ω ∂P, ∀ t ≤ s ω,
      let W := lowerDiscountWeight (X := Fin (n+2)) g H rate (h y₀).toReal
      let v := timeSpaceState path t ω
      W v = D t ω ∧ 0 < W v ∧ unitItoGenerator (drift t ω) W v = 0 ∧
        ContinuousAt (fun u => D u ω) t ∧
        unitMiddlePushCost i k.castSucc k.succ path (unitDensityShiftedDrift W drift path) t ω ≤
          physicalChartPushCost a l u H (Dx+2*Dy) Kg (C.observation t ω).2 := by
  have hBounds : ∀ᵐ ω ∂P, ∀ t ≤ s ω,
      (∀ i, (C.observation t ω).1 i ∈ Icc l u) ∧ (∀ i, (C.observation t ω).2 i ∈ Icc l u) :=
    hChart.mono fun ω he t ht => (jointIntervalChartSensor_nonneg_iff l u _).mp (he t ht)
  have hRange : ∀ᵐ ω ∂P, ∀ t ≤ s ω, (C.observation t ω).2 ∈ O ∧
      ∀ i, g (φ ((C.observation t ω).2 i)) = (C.observation t ω).2 i := by
    filter_upwards [hBounds] with ω he t ht
    refine ⟨hBox _ (he t ht).2,fun i => ?_⟩
    exact (hgEq _ ((he t ht).2 i)).self_of_nhds.trans
      (R.lampertiInverse_lamperti hc (hSeg ((he t ht).2 i)))
  have hContinuity := C.lowerDoobDensity_continuousAt_of_chart z₀ rate h O hO H
    hH.continuous.continuousOn hRep
  filter_upwards [hBounds, hRange, hD, hInit, hPath, hDrift, hLiveClock, C.live, hContinuity] with
    ω hb hR hRead hInit' hPath' hDrift' hClock hLive hCont t ht
  let W := lowerDiscountWeight (X := Fin (n+2)) g H rate (h y₀).toReal
  let v := timeSpaceState path t ω
  let X := (C.observation t ω).1
  let Yphys := (C.observation t ω).2
  have hτ := (WithTop.coe_le_coe.mpr ht).trans_lt hClock
  have hτ₀ : ((0 : ℝ≥0) : WithTop ℝ≥0) < C.lifetime ω :=
    (WithTop.coe_le_coe.mpr (show 0 ≤ t from bot_le)).trans_lt hτ
  have hLive₀ := hLive 0 hτ₀
  have hEq₀ : (⟨(C.observation 0 ω).2, hLive₀.2.1, hLive₀.2.2.2⟩ : Y) = y₀ :=
    Subtype.ext hInit'
  have hY : ∀ i, Yphys i ∈ I := fun i => hSeg ((hb t ht).2 i)
  have hPhysY : Yphys ∈ Y := ⟨(hLive t hτ).2.1,hY⟩
  let y' : Y := ⟨Yphys,hPhysY⟩
  have h0 := ENNReal.toReal_pos (hPos y₀).1.ne' (hPos y₀).2.ne
  have hHPos : 0 < H Yphys :=
    (hRep y' (hR t ht).1) ▸ ENNReal.toReal_pos (hPos y').1.ne' (hPos y').2.ne
  have hV (r : Fin (n+1)) : v (Sum.inr (Sum.inr r)) = φ (Yphys r) :=
    congrFun (hPath' t ht) (Sum.inr r)
  have hβ (r : Fin (n+1)) : drift t ω (Sum.inr r) = scalarDiffusionGenerator a d φ (Yphys r) :=
    congrFun (hDrift' t ht) (Sum.inr r)
  have hInv (r : Fin (n+1)) := hgEq _ ((hb t ht).2 r)
  have hEqY : (fun r => g (v (Sum.inr (Sum.inr r)))) = Yphys := by
    funext r
    rw [hV]
    exact (hR t ht).2 r
  have hPositive : 0 < W v := by
    rw [show W = lowerDiscountWeight g H rate (h y₀).toReal from rfl,lowerDiscountWeight,hEqY]
    exact mul_pos (div_pos (Real.exp_pos _) h0) hHPos
  have hGenerator : unitItoGenerator (drift t ω) W v = 0 := by
    rw [lowerDiscountWeight_unitItoGenerator_eq_physical R.dual hc hg hH rate (h y₀).toReal
      v Yphys hY hV hInv (drift t ω) hβ,hGen y' (hb t ht).2,sub_self,mul_zero]
  let βx := scalarDiffusionGenerator a b φ (X i)
  let βl := scalarDiffusionGenerator a d φ (Yphys k.castSucc)
  let βr := scalarDiffusionGenerator a d φ (Yphys k.succ)
  let γ := unitDensityShiftedDrift W drift path t ω
  have hXg : γ (Sum.inl i) = βx := by
    change drift t ω (Sum.inl i) + vectorPartial W (Sum.inr (Sum.inl i)) v / W v = _
    rw [(lowerDiscountWeight_upper_partials hg hH rate (h y₀).toReal v i).1,zero_div,add_zero]
    exact congrFun (hDrift' t ht) (Sum.inl i)
  have hYg (r : Fin (n+1)) : γ (Sum.inr r) =
      scalarDiffusionGenerator a d φ (Yphys r) + compactChartLowerLogShift a l u H r Yphys := by
    change drift t ω (Sum.inr r) + vectorPartial W (Sum.inr (Sum.inr r)) v / W v = _
    rw [hβ,lowerDiscountWeight_logDerivative_eq_physical R.dual hc hg hH rate (h y₀).toReal
      h0.ne' v Yphys hY hV hInv hHPos.ne' r,compactChartLowerLogShift,compactChartNoise_eq ((hb t ht).2 r)]
    ring
  have hCost : unitMiddlePushCost i k.castSucc k.succ path (unitDensityShiftedDrift W drift path) t ω ≤
      physicalChartPushCost a l u H (Dx+2*Dy) Kg Yphys := by
    unfold unitMiddlePushCost
    change 3/(v (Sum.inr (Sum.inr k.succ))-v (Sum.inr (Sum.inr k.castSucc))) +
      (|γ (Sum.inr k.castSucc)|+|γ (Sum.inl i)|+|γ (Sum.inr k.succ)|) ≤ _
    rw [hV,hV,hXg,hYg,hYg]
    apply intervalChartCost_le_physicalChartPushCost H (Dx+2*Dy) Kg Yphys hPhysY.1 k βx βl βr
    · have hx := hDx _ ((hb t ht).1 i)
      have hl := hDy _ ((hb t ht).2 k.castSucc)
      have hr := hDy _ ((hb t ht).2 k.succ)
      push_cast
      linarith only [hx,hl,hr]
    · exact hKg _ ((hb t ht).2 k.castSucc) _ ((hb t ht).2 k.succ) (hPhysY.1 k.castSucc_lt_succ)
  have hWeight : W v = D t ω := by
    rw [hRead t, C.lowerDoobDensity_eq_of_live z₀ rate h hτ hLive₀ (hLive t hτ), hEq₀,
      hRep _ (hR t ht).1]
    change Real.exp (-rate*(t:ℝ)) / (h y₀).toReal * H
      (fun r => g (v (Sum.inr (Sum.inr r)))) = _
    rw [hEqY]
    exact div_mul_eq_mul_div _ _ _
  have hDCont : ContinuousAt (fun r => D r ω) t :=
    (hCont t hτ (hR t ht).1).congr_of_eventuallyEq (Eventually.of_forall hRead)
  exact ⟨hWeight,hPositive,hGenerator,hDCont,hCost⟩

end InterlacingDiffusions.Stochastic.TwoRegularJointRandomStage
