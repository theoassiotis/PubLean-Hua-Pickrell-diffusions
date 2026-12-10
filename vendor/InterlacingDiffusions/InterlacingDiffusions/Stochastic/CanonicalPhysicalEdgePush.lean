module

public import InterlacingDiffusions.Stochastic.NonregularChartEdgePush
public import InterlacingDiffusions.Stochastic.CanonicalStoppedPayoffHorizon
public import InterlacingDiffusions.Stochastic.ReflectedCouplingPathLaw

/-! Transport the direct physical one-sided regulator estimate to the
canonical stopped payoff of the same finite-horizon path law. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ContinuousPathHorizon

namespace InterlacingDiffusions.Stochastic

open PositiveTimePathLaw

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι] {m : MeasurableSpace Ω} {n : ℕ}
  {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ℱ : Filtration ℝ≥0 m}
  {XB : ι → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {Z : ℝ≥0 → Ω → (ι → ℝ) × (Fin (n+1) → ℝ)}
  {pL pU : ℝ≥0 → Ω → ι → ℝ} {τ : Ω → WithTop ℝ≥0}
  (C : TwoLevelInteriorPrefixData P ℱ XB hXB hXBa hindX YB hYB hYBa hindY a b I c w Z pL pU τ)

local notation "V" => ReflectedPathValues ι (Fin (n+1))
local notation "Pair" => (ι → ℝ) × (Fin (n+1) → ℝ)
local notation "Path" => C(ℝ≥0,V)

include C in
/-- The Borel stopped payoff draws both the clock and the push from the
same canonical path record. Its law on a bounded horizon is the original
two-level law with its original physical regulator. -/
theorem TwoLevelInteriorPrefixData.lintegral_canonicalChartEdgePush_le_of_horizonLaw
    (i : ι) (hWall : w.lower i = none ∨ w.upper i = none)
    (hBQ : IsBrownianReal (XB i) Q)
    (hindQ : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) Q)
    (hac : Q ≪ P) (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (ν : Measure Path) (M : ℕ) (F : Ω → Segment V M) (hF : Measurable F)
    (hFPath : ∀ᵐ ω ∂Q, ∀ t : Iic (M : ℝ≥0), F ω t = reflectedPathValues Z pL pU XB t ω)
    (hLaw : ν.map (restrict M) = Q.map F)
    (hAlive : ∀ᵐ ω ∂Q, ((M : ℝ≥0) : WithTop ℝ≥0) < τ ω)
    (T : ℝ≥0) (hTM : T ≤ M)
    (R : ScalarDiffusionRegularOn a b I) (l u : ℝ) (hSeg : Icc l u ⊆ I)
    (D : ℝ≥0) (hDrift : ∀ x ∈ Icc l u, ‖b x‖ ≤ (D : ℝ))
    (hInit : ∀ᵐ ω ∂Q, 0 ≤ jointIntervalChartSensor l u (Z 0 ω)) (lower : Bool) :
    (∫⁻ f, coincidenceStoppedPushPayoff (jointIntervalChartSensor l u) T lower i
      (canonicalReflectedPositionPushPaths f) ∂ν) ≤
        ENNReal.ofReal (u-l+(T : ℝ)*(D : ℝ)) := by
  let sensor : C(Pair,ℝ) := jointIntervalChartSensor l u
  let payoff (f : Path) : ℝ≥0∞ :=
    coincidenceStoppedPushPayoff sensor T lower i (canonicalReflectedPositionPushPaths f)
  let E := extendByConstant (H := V) (M : ℝ≥0)
  let p (ω : Ω) := canonicalReflectedPositions (E (F ω))
  let ρ (ω : Ω) := continuousChartExit sensor T (p ω)
  have hP : ∀ᵐ ω ∂Q, ∀ t ≤ T, p ω t = Z t ω := by
    filter_upwards [hFPath] with ω hω t ht
    have h := hω ⟨t,ht.trans hTM⟩
    change (E (F ω) t).1 = _
    rw [extendByConstant_apply_of_le _ (ht.trans hTM)]
    exact congrArg Prod.fst h
  have hPay : Measurable payoff :=
    (measurable_coincidenceStoppedPushPayoff sensor T lower i).comp
      measurable_canonicalReflectedPositionPushPaths
  have hν :=
    lintegral_pathPayoff_eq_of_horizonLaw ν Q M F hF hLaw T hTM payoff hPay
      (fun _ _ he => coincidenceStoppedPushPayoff_canonical_eq_of_prefix sensor T lower i he)
  have hPayOriginal : (fun ω => payoff (E (F ω))) =ᵐ[Q]
      fun ω => ENNReal.ofReal (if lower then pL (ρ ω) ω i else pU (ρ ω) ω i) := by
    filter_upwards [hFPath] with ω hω
    have ht := (continuousChartExit_le sensor T (p ω)).trans hTM
    have hv : E (F ω) (ρ ω) = reflectedPathValues Z pL pU XB (ρ ω) ω :=
      (extendByConstant_apply_of_le _ ht).trans (hω ⟨ρ ω,ht⟩)
    change ENNReal.ofReal (physicalPushValue lower i (E (F ω) (ρ ω))) = _
    rw [hv]
    cases lower <;> rfl
  have hAliveT : ∀ᵐ ω ∂Q, (T : WithTop ℝ≥0) < τ ω :=
    hAlive.mono fun _ h => (WithTop.coe_le_coe.mpr hTM).trans_lt h
  change (∫⁻ f, payoff f ∂ν) ≤ _
  rw [hν,lintegral_congr_ae hPayOriginal]
  exact C.lintegral_stoppedChartEdgePush_le i hWall hBQ hindQ hac hNull T hAliveT R l u hSeg
    D hDrift p hP hInit lower

end InterlacingDiffusions.Stochastic
