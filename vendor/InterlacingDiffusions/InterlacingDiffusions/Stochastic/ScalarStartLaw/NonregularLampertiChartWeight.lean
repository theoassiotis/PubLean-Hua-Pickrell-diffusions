module

public import InterlacingDiffusions.Stochastic.LowerDiscountWeight
public import InterlacingDiffusions.Stochastic.RandomInitialTwoLevelLampertiStopped
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularKilledChartDensity

/-! On a compact physical prefix the genuine killed density is the
discounted lower weight in unit-noise coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- Continuous first partials admit a joint deterministic bound on a
fixed compact augmented time and spatial box. -/
theorem exists_unitTimeSpace_partial_bound_on_box
    {J : Type*} [Fintype J] [DecidableEq J] (W : ((Unit ⊕ J) → ℝ) → ℝ)
    (hW : ContDiff ℝ 2 W) (T : ℝ≥0) (L U : ℝ) :
    ∃ M : ℝ≥0, ∀ v : (Unit ⊕ J) → ℝ, v (Sum.inl ()) ∈ Icc 0 (T : ℝ) →
      (∀ i, v (Sum.inr i) ∈ Icc L U) →
      ∀ i, ‖vectorPartial W (Sum.inr i) v‖ ≤ (M : ℝ) := by
  classical
  let lo : (Unit ⊕ J) → ℝ := Sum.elim (fun _ => 0) (fun _ => L)
  let hi : (Unit ⊕ J) → ℝ := Sum.elim (fun _ => (T : ℝ)) (fun _ => U)
  have hK : IsCompact (Icc lo hi) := isCompact_Icc
  have hE (i : J) := hK.exists_bound_of_continuousOn
    (vectorPartial_continuous W hW (Sum.inr i)).continuousOn
  choose m hm using hE
  let m' (i : J) : ℝ≥0 := ⟨max (m i) 0,le_max_right _ _⟩
  refine ⟨∑ i, m' i,?_⟩
  intro v ht hBox i
  have hv : v ∈ Icc lo hi := by
    constructor <;> intro j <;> cases j with
    | inl j =>
      cases j
      first | exact ht.1 | exact ht.2
    | inr j => first | exact (hBox j).1 | exact (hBox j).2
  have hSum : m' i ≤ ∑ j, m' j :=
    Finset.single_le_sum (fun j _ => show 0 ≤ m' j from bot_le) (Finset.mem_univ i)
  exact (hm i v hv).trans ((le_max_left _ _).trans (by exact_mod_cast hSum))

namespace ScalarStartLaw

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
  {j : ℕ} (S : TwoLevelLampertiPrefixData A j)

local notation "J" => (Fin (n+2) ⊕ Fin (n+1))

/-- Match the literal local smooth weight with the actual killed
density, using the deterministic joint lower start for normalization. -/
theorem lowerDoobDensity_eq_lowerDiscountWeight_on_prefix
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (z₀ : UnequalInitialLive I (n+1)) (y₀ : interiorStrictChamber I (n+1)) (rate : ℝ)
    (h : interiorStrictChamber I (n+1) → ℝ≥0∞)
    (hInit : ∀ᵐ ω ∂P, (C.observation 0 ω).2 = y₀.val)
    (g : ℝ → ℝ) (H : (Fin (n+1) → ℝ) → ℝ) (O : Set (Fin (n+1) → ℝ))
    (hO : IsOpen O) (hH : ContinuousOn H O)
    (hRep : ∀ v : interiorStrictChamber I (n+1), v.val ∈ O → (h v).toReal = H v.val)
    (ρ : Ω → ℝ≥0) (hCut : ∀ᵐ ω ∂P, ρ ω ≤ A.clock j ω)
    (hRange : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, (C.observation t ω).2 ∈ O ∧
      ∀ i, g (scalarLampertiPrimitive a c ((C.observation t ω).2 i)) = (C.observation t ω).2 i)
    (D : ℝ≥0 → Ω → ℝ)
    (hD : ∀ᵐ ω ∂P, ∀ t, D t ω = nnrealKilledRandomInitialDoobDensity z₀ C.observation C.lifetime
      (h ∘ liveYProjection) (fellerDoobEigenvalue rate) t ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ ρ ω,
      D t ω = lowerDiscountWeight g H rate (h y₀).toReal (timeSpaceState S.path t ω) ∧
      ContinuousAt (fun s => D s ω) t := by
  have hCont := UnequalCouplingBasis.lowerDoobDensity_continuousAt_of_chart C z₀ rate h O hO H hH hRep
  filter_upwards [hD,hInit,hCut,hRange,A.clock_lt_lifetime,C.live,S.physical_path,hCont] with
    ω hD' hInit' hCut' hRange' hClock hLive hPhysical hCont' t ht
  have htκ := ht.trans hCut'
  have htτ : (t : WithTop ℝ≥0) < C.lifetime ω :=
    (WithTop.coe_le_coe.mpr htκ).trans_lt (hClock j)
  have hzτ : ((0 : ℝ≥0) : WithTop ℝ≥0) < C.lifetime ω :=
    (WithTop.coe_le_coe.mpr (show 0 ≤ t from bot_le)).trans_lt htτ
  have hz := hLive 0 hzτ
  have hy := hLive t htτ
  have hEq₀ : (⟨(C.observation 0 ω).2,hz.2.1,hz.2.2.2⟩ : interiorStrictChamber I (n+1)) = y₀ :=
    Subtype.ext hInit'
  have hY : (fun i => g (timeSpaceState S.path t ω (Sum.inr (Sum.inr i)))) = (C.observation t ω).2 := by
    funext i
    change g (S.path t ω (Sum.inr i)) = _
    rw [hPhysical t htκ]
    exact (hRange' t ht).2 i
  refine ⟨?_,?_⟩
  · rw [hD' t,UnequalCouplingBasis.lowerDoobDensity_eq_of_live C z₀ rate h htτ hz hy,
      hEq₀,hRep _ (hRange' t ht).1,lowerDiscountWeight,hY]
    change Real.exp (-rate*(t:ℝ)) * _ / (h y₀).toReal =
      Real.exp (-rate*(t:ℝ)) / (h y₀).toReal * _
    exact (div_mul_eq_mul_div _ _ _).symm
  · apply (hCont' t htτ (hRange' t ht).1).congr_of_eventuallyEq
    exact Eventually.of_forall hD'

end ScalarStartLaw
end InterlacingDiffusions.Stochastic
