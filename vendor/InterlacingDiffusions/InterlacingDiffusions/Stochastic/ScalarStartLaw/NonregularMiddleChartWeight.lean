module

public import InterlacingDiffusions.Stochastic.WeightedIntervalPushActualPrefix
public import InterlacingDiffusions.Stochastic.DeterminantChartPushCost
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularLampertiChartWeight

/-! The exact unit-noise test on an actual unequal compact prefix,
with the true lower likelihood and the fixed physical running cost. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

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
  {A : TwoLevelInteriorPrefixData P ℱ XB hXB hXBa hindX YB hYB hYBa hindY a b I c
    (InterlacingWallIndices.unequal (n+1)) C.observation C.lowerPush C.upperPush C.lifetime}

local notation "Y" => interiorStrictChamber I (n+1)
local notation "φ" => scalarLampertiPrimitive a c
local notation "d" => (fun z => deriv a z-b z)

theorem actualMiddleChartWeight_prefix_spec
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (z₀ : UnequalInitialLive I (n+1)) (y₀ : Y) (rate : ℝ) (h : Y → ℝ≥0∞)
    (hPos : ∀ z, 0 < h z ∧ h z < ∞)
    (hInit : ∀ᵐ ω ∂P, (C.observation 0 ω).2 = y₀.val)
    (D : ℝ≥0 → Ω → ℝ)
    (hD : ∀ᵐ ω ∂P, ∀ t, D t ω = nnrealKilledRandomInitialDoobDensity z₀ C.observation C.lifetime
      (h ∘ liveYProjection) (fellerDoobEigenvalue rate) t ω)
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
    (i : Fin (n+2)) (k : Fin n) (j : ℕ) (S : TwoLevelLampertiPrefixData A j)
    (s : Ω → ℝ≥0) (hCut : ∀ ω, s ω ≤ A.clock j ω)
    (hChart : ∀ᵐ ω ∂P, ∀ t ≤ s ω, 0 ≤ jointIntervalChartSensor l u (C.observation t ω)) :
    ∀ᵐ ω ∂P, ∀ t ≤ s ω,
      let W := lowerDiscountWeight (X := Fin (n+2)) g H rate (h y₀).toReal
      let v := timeSpaceState S.path t ω
      W v = D t ω ∧ 0 < W v ∧ unitItoGenerator (S.drift t ω) W v = 0 ∧
        ContinuousAt (fun u => D u ω) t ∧
        unitMiddlePushCost i k.castSucc k.succ S.path (unitDensityShiftedDrift W S.drift S.path) t ω ≤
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
  have hWeight := lowerDoobDensity_eq_lowerDiscountWeight_on_prefix C S R hc z₀ y₀ rate h hInit
    g H O hO hH.continuous.continuousOn hRep s (Eventually.of_forall hCut) hRange D hD
  filter_upwards [hBounds,hRange,hWeight,S.physical_path,S.physical_drift,A.clock_lt_lifetime,C.live] with
    ω hb hR hW hPath hDr hClock hLive t ht
  let W := lowerDiscountWeight (X := Fin (n+2)) g H rate (h y₀).toReal
  let v := timeSpaceState S.path t ω
  let X := (C.observation t ω).1
  let Yphys := (C.observation t ω).2
  have htκ := ht.trans (hCut ω)
  have hτ := (WithTop.coe_le_coe.mpr htκ).trans_lt (hClock j)
  have hY : ∀ i, Yphys i ∈ I := fun i => hSeg ((hb t ht).2 i)
  have hPhysY : Yphys ∈ Y := ⟨(hLive t hτ).2.1,hY⟩
  let y' : Y := ⟨Yphys,hPhysY⟩
  have h0 := ENNReal.toReal_pos (hPos y₀).1.ne' (hPos y₀).2.ne
  have hHPos : 0 < H Yphys :=
    (hRep y' (hR t ht).1) ▸ ENNReal.toReal_pos (hPos y').1.ne' (hPos y').2.ne
  have hV (r : Fin (n+1)) : v (Sum.inr (Sum.inr r)) = φ (Yphys r) :=
    congrFun (hPath t htκ) (Sum.inr r)
  have hβ (r : Fin (n+1)) : S.drift t ω (Sum.inr r) = scalarDiffusionGenerator a d φ (Yphys r) :=
    congrFun (hDr t htκ) (Sum.inr r)
  have hInv (r : Fin (n+1)) := hgEq _ ((hb t ht).2 r)
  have hEqY : (fun r => g (v (Sum.inr (Sum.inr r)))) = Yphys := by
    funext r
    rw [hV]
    exact (hR t ht).2 r
  have hPositive : 0 < W v := by
    rw [show W = lowerDiscountWeight g H rate (h y₀).toReal from rfl,lowerDiscountWeight,hEqY]
    exact mul_pos (div_pos (Real.exp_pos _) h0) hHPos
  have hGenerator : unitItoGenerator (S.drift t ω) W v = 0 := by
    rw [lowerDiscountWeight_unitItoGenerator_eq_physical R.dual hc hg hH rate (h y₀).toReal
      v Yphys hY hV hInv (S.drift t ω) hβ,hGen y' (hb t ht).2,sub_self,mul_zero]
  let βx := scalarDiffusionGenerator a b φ (X i)
  let βl := scalarDiffusionGenerator a d φ (Yphys k.castSucc)
  let βr := scalarDiffusionGenerator a d φ (Yphys k.succ)
  let γ := unitDensityShiftedDrift W S.drift S.path t ω
  have hXg : γ (Sum.inl i) = βx := by
    change S.drift t ω (Sum.inl i) + vectorPartial W (Sum.inr (Sum.inl i)) v / W v = _
    rw [(lowerDiscountWeight_upper_partials hg hH rate (h y₀).toReal v i).1,zero_div,add_zero]
    exact congrFun (hDr t htκ) (Sum.inl i)
  have hYg (r : Fin (n+1)) : γ (Sum.inr r) =
      scalarDiffusionGenerator a d φ (Yphys r) + compactChartLowerLogShift a l u H r Yphys := by
    change S.drift t ω (Sum.inr r) + vectorPartial W (Sum.inr (Sum.inr r)) v / W v = _
    rw [hβ,lowerDiscountWeight_logDerivative_eq_physical R.dual hc hg hH rate (h y₀).toReal
      h0.ne' v Yphys hY hV hInv hHPos.ne' r,compactChartLowerLogShift,compactChartNoise_eq ((hb t ht).2 r)]
    ring
  have hCost : unitMiddlePushCost i k.castSucc k.succ S.path (unitDensityShiftedDrift W S.drift S.path) t ω ≤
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
  exact ⟨(hW t ht).1.symm,hPositive,hGenerator,(hW t ht).2,hCost⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
