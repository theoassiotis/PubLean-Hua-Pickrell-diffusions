module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallDoobChartRawTransport

/-! Actual reflected and compact interior paths agree until their chart exit.
No condition is placed on reflected contacts outside this chart. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The compact chart event is the same for the actual one-wall continuation
and for an actual interior compact prefix on the same Brownian basis. -/
theorem oneWall_compactChartPrefix_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {l u x : ℝ} {Tcap : ℝ≥0}
    {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
    {E : ScalarInteriorExhaustion I x}
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hChart : Icc l u ⊆ I) (hx : x ∈ Ioo l u) (hTcap : 0 < Tcap)
    (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun y => Real.sqrt (2*a y)) b l u x Tcap)
    (C : ℝ≥0) (hC : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (C : ℝ))
    (K : ScalarInteriorFamily P B hB ℱ hBa hind a b E)
    (F : ScalarOneWallFamily P B hB ℱ hBa hind (fun y => Real.sqrt (2*a y)) b W (fun _ => x)) :
    ∀ᵐ ω ∂P, ∀ T < Tcap,
      ((∀ s ≤ T, S.path s ω ∈ Ioo l u) ↔ (∀ s ≤ T, F.path s ω ∈ Ioo l u)) ∧
      ((∀ s ≤ T, S.path s ω ∈ Ioo l u) →
        (T : WithTop ℝ≥0) < F.lifetime ω ∧ ∀ s ≤ T, F.path s ω = S.path s ω) := by
  filter_upwards [compactChartPrefix_ae R hChart hx hTcap S C hC K,
    F.agrees_before_interior_lifetime K R D,K.finite_lifetime_compact_escape,
    K.clock_strict_lt_lifetime] with ω hP hF hEscape hClock T hT
  have hForward (hS : ∀ s ≤ T, S.path s ω ∈ Ioo l u) :
      (T : WithTop ℝ≥0) < F.lifetime ω ∧ ∀ s ≤ T, F.path s ω = S.path s ω := by
    have hLive := ((hP T hT).1.mp hS).1
    refine ⟨(hF T hLive).1,fun s hs => ?_⟩
    exact (hF s ((WithTop.coe_le_coe.mpr hs).trans_lt hLive)).2.trans ((hP T hT).2 hS s hs)
  refine ⟨⟨fun h s hs => (hForward h).2 s hs ▸ h s hs,?_⟩,hForward⟩
  intro hFchart
  have hLive : (T : WithTop ℝ≥0) < K.lifetime ω := by
    by_contra! hbad
    have hFin : K.lifetime ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hbad
    obtain ⟨L,hL⟩ := WithTop.ne_top_iff_exists.mp hFin
    obtain ⟨N,hN⟩ := hEscape L hL.symm (Icc l u) isCompact_Icc hChart
    have hn := hClock N
    have hNT : K.clock N ω ≤ T := by
      exact WithTop.coe_le_coe.mp (hn.le.trans hbad)
    have hEq := (hF (K.clock N ω) hn).2
    exact hN N le_rfl (Ioo_subset_Icc_self (hEq ▸ hFchart _ hNT))
  apply (hP T hT).1.mpr
  refine ⟨hLive,fun s hs => ?_⟩
  rw [← (hF s ((WithTop.coe_le_coe.mpr hs).trans_lt hLive)).2]
  exact hFchart s hs


/-- Exact local chart tilt for a raw continuation; no global interior
support of its physical path is required. -/
theorem oneWallDoob_chart_terminalMeasure_eq
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω)
    {n : ℕ} {I : Set ℝ} {l u : ℝ}
    (hSub : Ioo l u ⊆ I) (x : interiorStrictChamber I n)
    (Y X : ℝ≥0 → Ω → Fin n → ℝ)
    (hYm : ∀ s, Measurable (Y s)) (hYc : ∀ ω, Continuous (fun s => Y s ω))
    (hInit : ∀ ω, X 0 ω = x.val)
    (τ : Ω → WithTop ℝ≥0) (T : ℝ≥0)
    (_hτ : MeasurableSet {ω | (T : WithTop ℝ≥0) < τ ω})
    (hLife : ∀ᵐ ω ∂P,
      (ω ∈ openPathSurvival (interiorStrictChamber (Ioo l u) n) Y T →
        (T : WithTop ℝ≥0) < τ ω ∧ ∀ s ≤ T, X s ω = Y s ω) ∧
      (ω ∈ openPathSurvival (interiorStrictChamber (Ioo l u) n) X T →
        ω ∈ openPathSurvival (interiorStrictChamber (Ioo l u) n) Y T))
    (H : interiorStrictChamber I n → ℝ≥0∞) (η : ℝ≥0 → ℝ≥0∞)
    (w : (Fin n → ℝ) → ℝ≥0∞)
    (hW : ∀ z (hz : z ∈ interiorStrictChamber (Ioo l u) n),
      w z = (η T)⁻¹ / H x * H ⟨z,hz.1,fun i => hSub (hz.2 i)⟩)
    (f₁ f₂ : (Fin n → ℝ) → E) (hf₂ : Measurable f₂)
    (hRead : ∀ z ∈ interiorStrictChamber (Ioo l u) n, f₁ z = f₂ z) :
    let Q := nnrealKilledRandomInitialDoobMeasure P x X τ H η T
    let Z (s : ℝ≥0) (ω : Ω) := X (min s T) ω
    ((Q.restrict (openPathSurvival (interiorStrictChamber (Ioo l u) n) Z T)).map (f₁ ∘ Z T)) =
      (openSurvivalTerminalMeasure P Y (interiorStrictChamber (Ioo l u) n) T (w ∘ Y T)).map f₂ := by
  let V := interiorStrictChamber (Ioo l u) n
  let A := openPathSurvival V Y T
  let D := {ω : Ω | (T : WithTop ℝ≥0) < τ ω}
  let Q := nnrealKilledRandomInitialDoobMeasure P x X τ H η T
  let Z (s : ℝ≥0) (ω : Ω) := X (min s T) ω
  let B := openPathSurvival V Z T
  have hA : MeasurableSet A :=
    measurableSet_openPathSurvival (isOpen_interiorStrictChamber isOpen_Ioo n) Y T (fun s _ => hYm s) hYc
  have hStart (ω : Ω) : liveCarrierPath x X 0 ω = x := by
    apply Subtype.ext
    have he := liveCarrierPath_coe_of_mem x X 0 ω (by simpa only [Real.toNNReal_zero,hInit] using x.property)
    simpa only [Real.toNNReal_zero,hInit] using he
  let W (ω : Ω) := (η T)⁻¹ / H (liveCarrierPath x X 0 ω) * H (liveCarrierPath x X T ω)
  have hQ : Q = P.withDensity (D.indicator W) := rfl
  have hQA : Q ≪ P := hQ ▸ withDensity_absolutelyContinuous _ _
  have hSame : B =ᵐ[Q] A := by
    filter_upwards [hLife.filter_mono hQA.ae_le] with ω hω
    apply propext
    constructor
    · intro hB
      exact hω.2 (fun s hs => by simpa only [Z,min_eq_left hs] using hB s hs)
    · intro hY s hs
      change X (min s T) ω ∈ V
      rw [min_eq_left hs,(hω.1 hY).2 s hs]
      exact hY s hs
  have hTilt : Q.restrict A = P.withDensity (A.indicator (w ∘ Y T)) := by
    rw [hQ,restrict_withDensity hA,withDensity_indicator hA]
    apply withDensity_congr_ae
    refine (ae_restrict_iff' hA).mpr (hLife.mono fun ω hω hAω => ?_)
    obtain ⟨hLive,hYX⟩ := hω.1 hAω
    have hEnd : liveCarrierPath x X T ω =
        (⟨Y T ω,(hAω T le_rfl).1,fun i => hSub ((hAω T le_rfl).2 i)⟩ : interiorStrictChamber I n) := by
      apply Subtype.ext
      have hm : X T ω ∈ interiorStrictChamber I n := by
        rw [hYX T le_rfl]
        exact ⟨(hAω T le_rfl).1,fun i => hSub ((hAω T le_rfl).2 i)⟩
      simpa only [Real.toNNReal_coe,hYX T le_rfl] using liveCarrierPath_coe_of_mem x X T ω
        (by simpa only [Real.toNNReal_coe] using hm)
    rw [indicator_of_mem (show ω ∈ D from hLive)]
    change (η T)⁻¹ / H (liveCarrierPath x X 0 ω) * H (liveCarrierPath x X T ω) = w (Y T ω)
    rw [hStart,hEnd,hW _ (hAω T le_rfl)]
  change (Q.restrict B).map (f₁ ∘ Z T) =
    ((P.withDensity (A.indicator (w ∘ Y T))).map (Y T)).map f₂
  rw [Measure.restrict_congr_set hSame,hTilt,Measure.map_map hf₂ (hYm T)]
  apply Measure.map_congr
  rw [withDensity_indicator hA]
  have hEq : (f₁ ∘ Z T) =ᵐ[P.restrict A] (f₂ ∘ Y T) := by
    filter_upwards [ae_restrict_mem hA,ae_restrict_of_ae hLife] with ω hAω hω
    change f₁ (X (min T T) ω) = f₂ (Y T ω)
    rw [min_self,(hω.1 hAω).2 T le_rfl]
    exact hRead _ (hAω T le_rfl)
  exact hEq.filter_mono (withDensity_absolutelyContinuous (P.restrict A) _).ae_le

end InterlacingDiffusions.Stochastic.ScalarStartLaw
