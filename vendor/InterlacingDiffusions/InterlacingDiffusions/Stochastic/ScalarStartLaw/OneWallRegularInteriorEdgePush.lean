module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularInteriorPrefix
public import InterlacingDiffusions.Stochastic.NonregularPhysicalEdgePush
public import InterlacingDiffusions.Stochastic.CanonicalStoppedPayoffHorizon
public import InterlacingDiffusions.Stochastic.ReflectedCouplingPathLaw

/-! Direct edge-push estimates before the first exit from an interior
chart of the actual one-regular system. The physical wall is outside
the chart and only the original ranked-wall push contributes. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ContinuousPathHorizon

namespace InterlacingDiffusions.Stochastic.TwoLevelInteriorChartPrefixData

open PositiveTimePathLaw

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι] {m : MeasurableSpace Ω} {n : ℕ}
  {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ℱ : Filtration ℝ≥0 m}
  {B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {Z : ℝ≥0 → Ω → (ι → ℝ) × (Fin (n+1) → ℝ)} {pL pU : ℝ≥0 → Ω → ι → ℝ}
  {κ : ℕ → Ω → ℝ≥0} {τ : Ω → WithTop ℝ≥0} {l u : ℝ} {T : ℝ≥0} {I : Set ℝ}
  (C : TwoLevelInteriorChartPrefixData P ℱ B hB hBa hind a b w Z pL pU κ τ l u T)

local notation "Pair" => (ι → ℝ) × (Fin (n+1) → ℝ)
local notation "V" => ReflectedPathValues ι (Fin (n+1))
local notation "Path" => C(ℝ≥0,V)
local notation "sensor" => jointIntervalChartSensor l u
local notation "XB" => (fun i => B (.inl i))

include C in
/-- Bound the sum of the two actual physical pushes at a chart stage.
The fixed chart supplies a uniform bound across all stages. -/
theorem integrable_actualEdgePush_at_stage
    (j : ℕ) (i : ι) (hWall : w.lower i = none ∨ w.upper i = none)
    (hBQ : IsBrownianReal (XB i) Q)
    (hindQ : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) Q)
    (hac : Q ≪ P) (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I) (hSeg : Icc l u ⊆ I)
    (D : ℝ≥0) (hDrift : ∀ x ∈ Icc l u, ‖b x‖ ≤ (D : ℝ)) :
    (0 ≤ᵐ[Q] (fun ω => pL (C.clock j ω) ω i + pU (C.clock j ω) ω i)) ∧
    Integrable (fun ω => pL (C.clock j ω) ω i + pU (C.clock j ω) ω i) Q ∧
    (∫ ω, (pL (C.clock j ω) ω i + pU (C.clock j ω) ω i) ∂Q) ≤ u-l+(T : ℝ)*(D : ℝ) := by
  have hCont : ContinuousOn (fun x => Real.sqrt (2*a x)) (Icc l u) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul (R.diffusion.continuousOn.mono hSeg))
  obtain ⟨N,hNB⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
  let Nn : ℝ≥0 := ⟨max N 0,le_max_right _ _⟩
  have hNb (x : ℝ) (hx : x ∈ Icc l u) : ‖Real.sqrt (2*a x)‖ ≤ (Nn : ℝ) :=
    (hNB _ hx).trans (le_max_left _ _)
  let S := C.upperEquation j i
  have hRange : ∀ᵐ ω ∂Q, ∀ t ≤ C.clock j ω, S.path t ω ∈ Icc l u := by
    filter_upwards [hac.ae_le C.range,hac.ae_le C.upper_eq] with ω hr he t ht
    rw [(he j t ht i).1]
    exact (hr j t ht).1 i
  have hGone : (∀ᵐ ω ∂Q, S.lowerPush ω (C.clock j ω) = 0) ∨
      (∀ᵐ ω ∂Q, S.upperPush ω (C.clock j ω) = 0) := by
    rcases hWall with hL | hU
    · left
      filter_upwards [hac.ae_le C.lower_contact,hac.ae_le S.lower_zero] with ω hs hz
      apply stieltjes_eq_zero_of_no_contact (S.lowerPush ω) hz le_rfl
      filter_upwards [hs j i] with t h
      simp [hL] at h
    · right
      filter_upwards [hac.ae_le C.upper_contact,hac.ae_le S.upper_zero] with ω hs hz
      apply stieltjes_eq_zero_of_no_contact (S.upperPush ω) hz le_rfl
      filter_upwards [hs j i] with t h
      simp [hU] at h
  obtain ⟨hn,hi,hb⟩ := S.integrable_stoppedPush_of_absent_side hBQ hindQ hac hNull (C.clock j)
    (C.clock_isStoppingTime j) T (fun ω => (C.clock_le j ω).2)
    (Eventually.of_forall fun _ => le_rfl) l u D Nn hRange hDrift hNb hGone
  have hEq : (fun ω => pL (C.clock j ω) ω i + pU (C.clock j ω) ω i) =ᵐ[Q]
      fun ω => S.lowerPush ω (C.clock j ω) + S.upperPush ω (C.clock j ω) := by
    filter_upwards [hac.ae_le C.upper_eq] with ω he
    rw [(he j _ le_rfl i).2.1,(he j _ le_rfl i).2.2]
  refine ⟨?_,hi.congr hEq.symm,(integral_congr_ae hEq).trans_le hb⟩
  filter_upwards [hEq,hn] with ω h hn
  exact h ▸ hn

include C in
/-- Remove the compact stage clocks for the canonical stopped payoff of
the same finite-horizon actual law. The lower-only tilt need only retain
the original upper Brownian coordinate and its increment independence. -/
theorem lintegral_canonicalChartEdgePush_le_of_horizonLaw
    (i : ι) (hWall : w.lower i = none ∨ w.upper i = none)
    (hBQ : IsBrownianReal (XB i) Q)
    (hindQ : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) Q)
    (hac : Q ≪ P) (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (ν : Measure Path) (M : ℕ) (F : Ω → Segment V M) (hF : Measurable F)
    (hFPath : ∀ᵐ ω ∂Q, ∀ t : Iic (M : ℝ≥0), F ω t = reflectedPathValues Z pL pU XB t ω)
    (hLaw : ν.map (restrict M) = Q.map F)
    (hAlive : ∀ᵐ ω ∂Q, ((M : ℝ≥0) : WithTop ℝ≥0) < τ ω)
    (hTM : T ≤ M) (R : ScalarDiffusionRegularOn a b I) (hSeg : Icc l u ⊆ I)
    (D : ℝ≥0) (hDrift : ∀ x ∈ Icc l u, ‖b x‖ ≤ (D : ℝ)) (lower : Bool) :
    (∫⁻ f, coincidenceStoppedPushPayoff sensor T lower i (canonicalReflectedPositionPushPaths f) ∂ν) ≤
      ENNReal.ofReal (u-l+(T : ℝ)*(D : ℝ)) := by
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
  have hν := lintegral_pathPayoff_eq_of_horizonLaw ν Q M F hF hLaw T hTM payoff hPay
    (fun _ _ he => coincidenceStoppedPushPayoff_canonical_eq_of_prefix sensor T lower i he)
  have hρM (ω : Ω) : ρ ω ≤ M := (continuousChartExit_le sensor T (p ω)).trans hTM
  have hPayOriginal : (fun ω => payoff (E (F ω))) =ᵐ[Q]
      fun ω => ENNReal.ofReal (if lower then pL (ρ ω) ω i else pU (ρ ω) ω i) := by
    filter_upwards [hFPath] with ω hω
    have hv : E (F ω) (ρ ω) = reflectedPathValues Z pL pU XB (ρ ω) ω :=
      (extendByConstant_apply_of_le _ (hρM ω)).trans (hω ⟨ρ ω,hρM ω⟩)
    change ENNReal.ofReal (physicalPushValue lower i (E (F ω) (ρ ω))) = _
    rw [hv]
    cases lower <;> rfl
  have hEventually : ∀ᵐ ω ∂Q, ∀ᶠ j in atTop, C.clock j ω = ρ ω := by
    filter_upwards [hac.ae_le C.clock_eventually_eq_exit_of_readout,hP,hAlive] with ω he hp hl
    exact he (p ω) hp ((WithTop.coe_le_coe.mpr (hρM ω)).trans_lt hl)
  let G (j : ℕ) (ω : Ω) := pL (C.clock j ω) ω i + pU (C.clock j ω) ω i
  let A (ω : Ω) := pL (ρ ω) ω i + pU (ρ ω) ω i
  have hEst (j : ℕ) : 0 ≤ᵐ[Q] G j ∧ Integrable (G j) Q ∧
      (∫ ω, G j ω ∂Q) ≤ u-l+(T : ℝ)*(D : ℝ) :=
    C.integrable_actualEdgePush_at_stage j i hWall hBQ hindQ hac hNull R hSeg D hDrift
  have hLim : ∀ᵐ ω ∂Q, Tendsto (fun j => G j ω) atTop (𝓝 (A ω)) := by
    filter_upwards [hEventually] with ω he
    exact tendsto_const_nhds.congr' (he.mono fun j hj => by simp only [G,A,hj])
  obtain ⟨hInt,hMean⟩ := integrable_nonneg_limit_of_integral_le
    (fun j => (hEst j).2.1) (fun j => (hEst j).1) hLim (fun j => (hEst j).2.2)
  have hLzero : ∀ᵐ ω ∂P, ∀ j, (C.upperEquation j i).lowerPush ω 0 = 0 :=
    ae_all_iff.mpr fun j => (C.upperEquation j i).lower_zero
  have hUzero : ∀ᵐ ω ∂P, ∀ j, (C.upperEquation j i).upperPush ω 0 = 0 :=
    ae_all_iff.mpr fun j => (C.upperEquation j i).upper_zero
  have hNonneg : ∀ᵐ ω ∂Q, 0 ≤ pL (ρ ω) ω i ∧ 0 ≤ pU (ρ ω) ω i := by
    filter_upwards [hEventually,hac.ae_le C.upper_eq,hac.ae_le hLzero,hac.ae_le hUzero] with ω hj he hl hu
    obtain ⟨j,hj⟩ := hj.exists
    have hω := he j (ρ ω) hj.ge i
    exact ⟨hω.2.1 ▸ (hl j ▸ ((C.upperEquation j i).lowerPush ω).mono zero_le),
      hω.2.2 ▸ (hu j ▸ ((C.upperEquation j i).upperPush ω).mono zero_le)⟩
  change (∫⁻ f, payoff f ∂ν) ≤ _
  rw [hν,lintegral_congr_ae hPayOriginal]
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (A ω) ∂Q := by
      apply lintegral_mono_ae
      filter_upwards [hNonneg] with ω hω
      apply ENNReal.ofReal_le_ofReal
      cases lower
      · exact le_add_of_nonneg_left hω.1
      · exact le_add_of_nonneg_right hω.2
    _ = ENNReal.ofReal (∫ ω, A ω ∂Q) := by
      symm
      exact ofReal_integral_eq_lintegral_ofReal hInt (hNonneg.mono fun _ h => add_nonneg h.1 h.2)
    _ ≤ _ := ENNReal.ofReal_le_ofReal hMean

end InterlacingDiffusions.Stochastic.TwoLevelInteriorChartPrefixData
