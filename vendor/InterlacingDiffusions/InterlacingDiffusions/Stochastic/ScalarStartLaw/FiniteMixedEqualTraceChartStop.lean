module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualTraceData
public import InterlacingDiffusions.Stochastic.CanonicalStoppedPayoffHorizon

/-! Original-filtration chart stops for the finite mixed raw joint
array and the exact same payoff under its canonical horizon law. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2600000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.FiniteMixedEqualRawPrefixData

open ContinuousPathHorizon PositiveTimePathLaw

variable {Ω : Type*} {m : MeasurableSpace Ω} {n : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
  {B : (Fin (n+1) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {l u : ℝ}
  {Z : ℝ≥0 → Ω → (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)}
  {pL pU : ℝ≥0 → Ω → Fin (n+1) → ℝ} {κ : ℕ → Ω → ℝ≥0} {τ : Ω → WithTop ℝ≥0}
  (C : FiniteMixedEqualRawPrefixData P ℱ B hB hBa hind a b d l u Z pL pU κ τ)

local notation "Pair" => (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)
local notation "V" => ReflectedPathValues (Fin (n+1)) (Fin (n+1))
local notation "Path" => C(ℝ≥0,V)

include C in
/-- The actual mixed stage paths give stopping times for any continuous
position sensor. Only the positions used by that sensor need be inside
its chart, so the detached first lower coordinate is allowed below it. -/
theorem exists_traceChartStops
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (sensor : C(Pair,ℝ)) (T : ℝ≥0) :
    ∃ ρ : ℕ → Ω → ℝ≥0,
      (∀ j, IsStoppingTime ℱ (fun ω => (ρ j ω : WithTop ℝ≥0))) ∧
      (∀ j ω, ρ j ω ≤ min T (κ j ω)) ∧
      (∀ᵐ ω ∂P, 0 ≤ sensor (Z 0 ω) → ∀ j t, t ≤ ρ j ω → 0 ≤ sensor (Z t ω)) ∧
      (∀ᵐ ω ∂P, ∀ p : C(ℝ≥0,Pair), (∀ t ≤ T, p t = Z t ω) →
        ∀ j, ρ j ω = min (κ j ω) (continuousChartExit sensor T p)) ∧
      (∀ᵐ ω ∂P, 0 < sensor (Z 0 ω) → 0 < T → ∀ j, 0 < κ j ω → 0 < ρ j ω) := by
  let cap (j : ℕ) (ω : Ω) := min T (κ j ω)
  let raw (j : ℕ) (t : ℝ≥0) (ω : Ω) : Pair :=
    (fun i => (C.equation j T (.inl i)).path t ω,fun i => (C.equation j T (.inr i)).path t ω)
  have hA (j : ℕ) : StronglyAdapted ℱ (raw j) := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact ((Measurable.of_eval fun i => ((C.equation j T (.inl i)).adapted t).measurable).prodMk
      (Measurable.of_eval fun i => ((C.equation j T (.inr i)).adapted t).measurable)).stronglyMeasurable
  have hCt (j : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => raw j t ω) := by
    filter_upwards [ae_all_iff.mpr fun i => (C.equation j T (.inl i)).continuous_path,
      ae_all_iff.mpr fun i => (C.equation j T (.inr i)).continuous_path] with ω hX hY
    exact (continuous_pi hX).prodMk (continuous_pi hY)
  have hCap (j : ℕ) : IsStoppingTime ℱ (fun ω => (cap j ω : WithTop ℝ≥0)) := by
    simpa only [cap,WithTop.coe_min] using
      (isStoppingTime_const ℱ T).min (C.clock_isStoppingTime j)
  have hRaw : ∀ᵐ ω ∂P, ∀ j t, t ≤ cap j ω → raw j t ω = Z t ω := by
    filter_upwards [C.path_eq] with ω h j t ht
    exact Prod.ext (funext fun i => h j T t ht (.inl i)) (funext fun i => h j T t ht (.inr i))
  obtain ⟨ρ,hρ,hBound,hTrace,hEq,hPos⟩ :=
    exists_actualChartStops_of_observationPrefixes P ℱ hNull Z raw hA hCt cap hCap hRaw (0 : Pair) sensor T
  refine ⟨ρ,hρ,fun j ω => (hBound j ω).1,hTrace,?_,?_⟩
  · filter_upwards [hEq] with ω he p hp j
    rw [he p hp j]
    change min (min T (κ j ω)) (continuousChartExit sensor T p) = _
    rw [min_comm T (κ j ω),min_assoc,min_eq_right (continuousChartExit_le _ _ _)]
  · filter_upwards [hPos] with ω hp h0 hT j hj
    exact hp h0 hT j (lt_min hT hj)

include C in
/-- Remove the original prefix clocks under any actual absolutely
continuous horizon law with survival through the observation horizon.
The canonical push payoff is exactly that of the same stopped source. -/
theorem exists_traceChartStops_of_horizonLaw
    {Q : Measure Ω} (hAC : Q ≪ P)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (sensor : C(Pair,ℝ)) (T : ℝ≥0)
    (ν : Measure Path) (M : ℕ) (F : Ω → Segment V M) (hF : Measurable F)
    (hTM : T ≤ M)
    (hFPath : ∀ᵐ ω ∂Q, ∀ t : Iic (M : ℝ≥0),
      F ω t = reflectedPathValues Z pL pU (fun i => B (.inl i)) t ω)
    (hLaw : ν.map (ContinuousPathHorizon.restrict M) = Q.map F)
    (hAlive : ∀ᵐ ω ∂Q, ((M : ℝ≥0) : WithTop ℝ≥0) < τ ω) :
    let full (ω : Ω) := extendByConstant (H := V) (M : ℝ≥0) (F ω)
    let read (ω : Ω) := canonicalReflectedPositions (full ω)
    let q (ω : Ω) := continuousChartExit sensor T (read ω)
    ∃ ρ : ℕ → Ω → ℝ≥0,
      (∀ j, IsStoppingTime ℱ (fun ω => (ρ j ω : WithTop ℝ≥0))) ∧
      (∀ j ω, ρ j ω ≤ min T (κ j ω)) ∧
      (∀ᵐ ω ∂P, 0 ≤ sensor (Z 0 ω) → ∀ j t, t ≤ ρ j ω → 0 ≤ sensor (Z t ω)) ∧
      (∀ᵐ ω ∂Q, ∀ j, ρ j ω ≤ q ω) ∧
      (∀ᵐ ω ∂Q, ∀ᶠ j in atTop, ρ j ω = q ω) ∧
      (∀ lower i, (∫⁻ p, coincidenceStoppedPushPayoff sensor T lower i
          (canonicalReflectedPositionPushPaths p) ∂ν) =
        ∫⁻ ω, ENNReal.ofReal (if lower then pL (q ω) ω i else pU (q ω) ω i) ∂Q) := by
  intro full read q
  obtain ⟨ρ,hρ,hBound,hTrace,hEq,_⟩ := C.exists_traceChartStops hNull sensor T
  have hRead : ∀ᵐ ω ∂Q, ∀ t ≤ T, read ω t = Z t ω := by
    filter_upwards [hFPath] with ω hp t ht
    have h := hp ⟨t,ht.trans hTM⟩
    change (full ω t).1 = _
    rw [show full ω t = F ω ⟨t,ht.trans hTM⟩ from extendByConstant_apply_of_le _ (ht.trans hTM)]
    exact congrArg Prod.fst h
  have hCut : ∀ᵐ ω ∂Q, ∀ j, ρ j ω = min (κ j ω) (q ω) := by
    filter_upwards [hAC.ae_le hEq,hRead] with ω he hp j
    exact he (read ω) hp j
  refine ⟨ρ,hρ,hBound,hTrace, hCut.mono (fun _ h j => (h j).trans_le (min_le_right _ _)),?_,?_⟩
  · filter_upwards [hCut,hAlive,hAC.ae_le C.stage_eventually_ge] with ω hc ha he
    have hq : (q ω : WithTop ℝ≥0) < τ ω :=
      (WithTop.coe_le_coe.mpr ((continuousChartExit_le sensor T (read ω)).trans hTM)).trans_lt ha
    filter_upwards [he (q ω) hq] with j hj
    rw [hc j,min_eq_right hj]
  · intro lower i
    let pay (p : Path) := coincidenceStoppedPushPayoff sensor T lower i (canonicalReflectedPositionPushPaths p)
    have hm : Measurable pay :=
      (measurable_coincidenceStoppedPushPayoff sensor T lower i).comp
        measurable_canonicalReflectedPositionPushPaths
    have hTransfer := lintegral_pathPayoff_eq_of_horizonLaw ν Q M F hF hLaw T hTM pay hm
      (fun _ _ he => coincidenceStoppedPushPayoff_canonical_eq_of_prefix sensor T lower i he)
    change (∫⁻ p, pay p ∂ν) = _
    rw [hTransfer]
    apply lintegral_congr_ae
    filter_upwards [hFPath] with ω hω
    have ht : q ω ≤ M := (continuousChartExit_le sensor T (read ω)).trans hTM
    have he : full ω (q ω) = reflectedPathValues Z pL pU (fun i => B (.inl i)) (q ω) ω :=
      (extendByConstant_apply_of_le _ ht).trans (hω ⟨q ω,ht⟩)
    change ENNReal.ofReal (physicalPushValue lower i (full ω (q ω))) = _
    rw [he]
    cases lower <;> rfl

end InterlacingDiffusions.Stochastic.FiniteMixedEqualRawPrefixData
