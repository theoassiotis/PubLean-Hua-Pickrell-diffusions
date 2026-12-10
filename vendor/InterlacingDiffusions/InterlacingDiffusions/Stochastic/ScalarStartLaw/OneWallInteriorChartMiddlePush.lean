module

public import InterlacingDiffusions.Stochastic.WeightedIntervalPushOriginalChart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularInteriorPrefix

/-! The interior chart localization for the actual one-regular-wall process.
The chart is bounded away from the regular endpoint, so only the moving
contacts contribute to the stopped middle-coordinate regulators. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic.TwoLevelInteriorChartPrefixData

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι] {m : MeasurableSpace Ω} {n : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
  {B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {Z : ℝ≥0 → Ω → (ι → ℝ) × (Fin (n+1) → ℝ)} {pL pU : ℝ≥0 → Ω → ι → ℝ}
  {κ : ℕ → Ω → ℝ≥0} {τ : Ω → WithTop ℝ≥0} {L U : ℝ} {T : ℝ≥0} {I : Set ℝ} {c : ℝ}
  (C : TwoLevelInteriorChartPrefixData P ℱ B hB hBa hind a b w Z pL pU κ τ L U T)

local notation "J" => (ι ⊕ Fin (n+1))
local notation "Pair" => ((ι → ℝ) × (Fin (n+1) → ℝ))
local notation "φ" => scalarLampertiPrimitive a c

/-- Read one chart-clamped stage in the form used by the weighted interval test. -/
def physicalStage (hLU : L ≤ U) (hSeg : Icc L U ⊆ I) (j : ℕ) :
    TwoLevelPhysicalPrefixData P ℱ (fun i => B (.inl i)) (fun i => hB (.inl i))
      (fun i => hBa (.inl i)) (fun i => hind (.inl i)) (fun i => B (.inr i))
      (fun i => hB (.inr i)) (fun i => hBa (.inr i)) (fun i => hind (.inr i)) a b I c w Z pL pU where
  clock := C.clock j
  chartLower := L
  chartUpper := U
  ordered := hLU
  inside := hSeg
  lowerWall := C.lowerWall j
  upperWall := C.upperWall j
  upperEquation := C.upperEquation j
  upper_lowerPush_adapted := C.lowerPush_adapted j
  upper_upperPush_adapted := C.upperPush_adapted j
  lowerEquation := C.lowerEquation j
  upper_eq := C.upper_eq.mono fun _ h => h j
  lower_eq := C.lower_eq.mono fun _ h => h j
  upper_range := C.range.mono fun _ h t ht => (h j t ht).1
  lower_range := C.range.mono fun _ h t ht => (h j t ht).2
  lower_strict := C.lower_strict.mono fun _ h => h j
  incidence := C.incidence.mono fun _ h => h j
  contact_lower := C.lower_contact.mono fun _ h => h j
  contact_upper := C.upper_contact.mono fun _ h => h j

variable [DecidableEq ι]

include C in
set_option maxHeartbeats 3500000 in
/-- A physical chart-majorant of the exact weighted interval test controls
each actual stopped physical push. The weight and Brownian increments
remain on the original filtration. Auxiliary chart-stage clocks are removed
under terminal survival. -/
theorem lintegral_middle_stoppedChartPush_le
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hcross : ∀ i k : J, i ≠ k → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B k t ω-B k s ω) P)
    (hjoint : ∀ i k : J, i ≠ k → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B k t ω-B k s ω))
        inferInstance) (ℱ s) P)
    (D : ℝ≥0 → Ω → ℝ) (hDM : Martingale D ℱ P) (hDp : IsStronglyProgressive ℱ D)
    (hD0 : D 0 =ᵐ[P] 1)
    (M : ℝ≥0) (hTM : T ≤ M) (hDM₀ : 0 ≤ᵐ[P] D M)
    (Q : Measure Ω) (hQ : Q = P.withDensity (fun ω => ENNReal.ofReal (D M ω)))
    (hAlive : ∀ᵐ ω ∂Q, (T : WithTop ℝ≥0) < τ ω)
    (p : Ω → C(ℝ≥0,Pair)) (hp : Measurable p)
    (hRead : ∀ᵐ ω ∂Q, ∀ t ≤ T, p ω t = Z t ω)
    (hLU : L ≤ U) (hSeg : Icc L U ⊆ I)
    (i : ι) {l r : Fin (n+1)} (hlr : l < r)
    (hLower : w.lower i = some l) (hUpper : w.upper i = some r)
    (g : ℝ → ℝ) (H : (Fin (n+1) → ℝ) → ℝ) (hg : ContDiff ℝ 2 g) (hH : ContDiff ℝ 2 H)
    (rate h₀ : ℝ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hInitialGap : ∀ᵐ ω ∂P, ε ≤ φ ((Z 0 ω).2 r) - φ ((Z 0 ω).2 l))
    (m₀ : ℝ) (hm : 0 < m₀) (hSlope : ∀ x ∈ Icc L U, m₀ ≤ scalarLampertiSlope a x)
    (cost : Pair → ℝ) (hCost : Measurable cost) (hCost₀ : ∀ q, 0 ≤ cost q)
    (hLocal : ∀ (path drift : ℝ≥0 → Ω → J → ℝ) (s : Ω → ℝ≥0),
      (∀ᵐ ω ∂P, (s ω : WithTop ℝ≥0) < τ ω) →
      (∀ᵐ ω ∂P, ∀ t ≤ s ω, path t ω = Sum.elim (fun i => φ ((Z t ω).1 i))
        (fun k => φ ((Z t ω).2 k))) →
      (∀ᵐ ω ∂P, ∀ t ≤ s ω, drift t ω = Sum.elim
        (fun i => scalarDiffusionGenerator a b φ ((Z t ω).1 i))
        (fun k => scalarDiffusionGenerator a (fun z => deriv a z-b z) φ ((Z t ω).2 k))) →
      (∀ᵐ ω ∂P, ∀ t ≤ s ω, 0 ≤ jointIntervalChartSensor L U (Z t ω)) →
      ∀ᵐ ω ∂P, ∀ t ≤ s ω,
        let W := lowerDiscountWeight (X := ι) g H rate h₀
        let v := timeSpaceState path t ω
        W v = D t ω ∧ 0 < W v ∧ unitItoGenerator (drift t ω) W v = 0 ∧
          ContinuousAt (fun u => D u ω) t ∧
          unitMiddlePushCost i l r path (unitDensityShiftedDrift W drift path) t ω ≤ cost (Z t ω))
    (lower : Bool) :
    let s (ω : Ω) := continuousChartExit (jointIntervalChartSensor L U) T (p ω)
    let F (ω : Ω) := ENNReal.ofReal (if lower then pL (s ω) ω i-pL 0 ω i
      else pU (s ω) ω i-pU 0 ω i)
    let Cst := ENNReal.ofReal (m₀⁻¹ * ((φ U - φ L) / 4))
    (∫⁻ ω, F ω ∂Q) ≤ Cst + ENNReal.ofReal m₀⁻¹ *
      ∫⁻ ω, (∫⁻ t in Ioo (0 : ℝ) (s ω : ℝ), ENNReal.ofReal (cost (p ω t.toNNReal))) ∂Q := by
  let sensor : C(Pair,ℝ) := jointIntervalChartSensor L U
  have hQabs : Q ≪ P := hQ.symm ▸ withDensity_absolutelyContinuous _ _
  have hChart (j : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ C.clock j ω, 0 ≤ sensor (Z t ω) :=
    C.range.mono fun _ h t ht => (jointIntervalChartSensor_nonneg_iff L U _).2 (h j t ht)
  have hExit (j : ℕ) : ∀ᵐ ω ∂Q, C.clock j ω ≤ continuousChartExit sensor T (p ω) := by
    filter_upwards [hRead,hQabs.ae_le C.clock_eq_min_of_readout] with ω hP hEq
    rw [hEq (p ω) hP j]
    exact min_le_right _ _
  have hEventually : ∀ᵐ ω ∂Q, ∀ᶠ j in atTop,
      C.clock j ω = continuousChartExit sensor T (p ω) := by
    filter_upwards [hAlive,hRead,hQabs.ae_le C.clock_eventually_eq_exit_of_readout] with ω hLife hP hEq
    exact hEq (p ω) hP ((WithTop.coe_le_coe.mpr (continuousChartExit_le sensor T (p ω))).trans_lt hLife)
  exact lintegral_middle_stoppedChartPush_le_of_stages (C.physicalStage (c := c) hLU hSeg)
    R hc hNull
    (by intro i j hij s t hst; cases i <;> cases j <;> exact hcross _ _ hij s t hst)
    (by intro i j hij s t hst; cases i <;> cases j <;> exact hjoint _ _ hij s t hst)
    D hDM hDp hD0 T M hTM hDM₀ Q hQ p hp hRead L U hLU hSeg C.clock C.clock_isStoppingTime
    (fun j ω => ⟨le_rfl,(C.clock_le j ω).2⟩) hChart hExit hEventually i hlr hLower hUpper
    g H hg hH rate h₀ ε hε hε1 hInitialGap m₀ hm hSlope cost hCost hCost₀ (by
      intro j S s hσκ hSChart
      exact hLocal S.path S.drift s
        (C.clock_live.mono fun ω h => (WithTop.coe_le_coe.mpr (hσκ ω)).trans_lt (h j))
        (S.physical_path.mono fun ω h t ht => h t (ht.trans (hσκ ω)))
        (S.physical_drift.mono fun ω h t ht => h t (ht.trans (hσκ ω))) hSChart) lower

end InterlacingDiffusions.Stochastic.TwoLevelInteriorChartPrefixData
