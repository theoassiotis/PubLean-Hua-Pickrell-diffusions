module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactLampertiDoobUpperComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactChartInteriorPrefix
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactLampertiLifetimeComparison
public import InterlacingDiffusions.Stochastic.RandomInitialDriverTiltStrictReference
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobPathMixture

/-! Exact chart restriction of a strict finite-horizon lifetime Doob reference. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1400000

open Set Filter Function MeasureTheory ProbabilityTheory InterlacingDiffusions.Analysis
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- If an actual compact realization and a lifetime realization agree on
their common chart-survival event, its Doob-reweighted terminal measure
is precisely the chart restriction of the actual lifetime Doob law. -/
theorem lifetimeDoob_chart_terminalMeasure_eq
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω)
    {n : ℕ} {I : Set ℝ} {l u : ℝ}
    (hSub : Ioo l u ⊆ I) (x : interiorStrictChamber I n)
    (Y X : ℝ≥0 → Ω → Fin n → ℝ)
    (hYm : ∀ s, Measurable (Y s)) (hYc : ∀ ω, Continuous (fun s => Y s ω))
    (hInit : ∀ ω, X 0 ω = x.val)
    (τ : Ω → WithTop ℝ≥0) (T : ℝ≥0)
    (hτ : MeasurableSet {ω | (T : WithTop ℝ≥0) < τ ω})
    (hLife : ∀ᵐ ω ∂P,
      (ω ∈ openPathSurvival (interiorStrictChamber (Ioo l u) n) Y T →
        (T : WithTop ℝ≥0) < τ ω ∧ ∀ s ≤ T, X s ω = Y s ω) ∧
      ((T : WithTop ℝ≥0) < τ ω → (∀ s ≤ T, X s ω ∈ interiorStrictChamber I n) ∧
        (ω ∈ openPathSurvival (interiorStrictChamber (Ioo l u) n) X T →
          ω ∈ openPathSurvival (interiorStrictChamber (Ioo l u) n) Y T)))
    (H : interiorStrictChamber I n → ℝ≥0∞) (η : ℝ≥0 → ℝ≥0∞)
    (w : (Fin n → ℝ) → ℝ≥0∞)
    (hW : ∀ z (hz : z ∈ interiorStrictChamber (Ioo l u) n),
      w z = (η T)⁻¹ / H x * H ⟨z,hz.1,fun i => hSub (hz.2 i)⟩)
    (f₁ f₂ : (Fin n → ℝ) → E) (hf₂ : Measurable f₂)
    (hRead : ∀ z ∈ interiorStrictChamber (Ioo l u) n, f₁ z = f₂ z) :
    let Q := nnrealKilledRandomInitialDoobMeasure P x X τ H η T
    let Z (s : ℝ≥0) (ω : Ω) := (liveCarrierPath x X (min s T : ℝ≥0) ω).val
    ((Q.restrict (openPathSurvival (interiorStrictChamber (Ioo l u) n) Z T)).map (f₁ ∘ Z T)) =
      (openSurvivalTerminalMeasure P Y (interiorStrictChamber (Ioo l u) n) T (w ∘ Y T)).map f₂ := by
  let V := interiorStrictChamber (Ioo l u) n
  let A := openPathSurvival V Y T
  let D := {ω : Ω | (T : WithTop ℝ≥0) < τ ω}
  let Q := nnrealKilledRandomInitialDoobMeasure P x X τ H η T
  let Z (s : ℝ≥0) (ω : Ω) := (liveCarrierPath x X (min s T : ℝ≥0) ω).val
  let B := openPathSurvival V Z T
  have hA : MeasurableSet A :=
    measurableSet_openPathSurvival (isOpen_interiorStrictChamber isOpen_Ioo n) Y T (fun s _ => hYm s) hYc
  have hObs {ω : Ω} {s : ℝ≥0} (hs : s ≤ T) (hMem : X s ω ∈ interiorStrictChamber I n) :
      Z s ω = X s ω := by
    change (liveCarrierPath x X (min s T : ℝ≥0) ω).val = _
    rw [min_eq_left hs]
    have he := liveCarrierPath_coe_of_mem x X (s : ℝ) ω (by simpa only [Real.toNNReal_coe] using hMem)
    simpa only [Real.toNNReal_coe] using he
  have hStart (ω : Ω) : liveCarrierPath x X 0 ω = x := by
    apply Subtype.ext
    have he := liveCarrierPath_coe_of_mem x X 0 ω (by simpa only [Real.toNNReal_zero,hInit] using x.property)
    simpa only [Real.toNNReal_zero,hInit] using he
  let W (ω : Ω) := (η T)⁻¹ / H (liveCarrierPath x X 0 ω) * H (liveCarrierPath x X T ω)
  have hQ : Q = P.withDensity (D.indicator W) := rfl
  have hQA : Q ≪ P := hQ ▸ withDensity_absolutelyContinuous _ _
  have hQD : Q ≪ P.restrict D := by
    rw [hQ,withDensity_indicator hτ]
    exact withDensity_absolutelyContinuous _ _
  have hAlive : ∀ᵐ ω ∂Q, ω ∈ D := hQD.ae_le (ae_restrict_mem hτ)
  have hSame : B =ᵐ[Q] A := by
    filter_upwards [hAlive,hLife.filter_mono hQA.ae_le] with ω hD hω
    have hZX (s : ℝ≥0) (hs : s ≤ T) := hObs hs ((hω.2 hD).1 s hs)
    apply propext
    constructor
    · intro hB
      exact (hω.2 hD).2 fun s hs => hZX s hs ▸ hB s hs
    · intro hA s hs
      rw [hZX s hs,(hω.1 hA).2 s hs]
      exact hA s hs
  have hTilt : Q.restrict A = P.withDensity (A.indicator (w ∘ Y T)) := by
    rw [hQ, restrict_withDensity hA,withDensity_indicator hA]
    apply withDensity_congr_ae
    refine (ae_restrict_iff' hA).mpr (hLife.mono fun ω hω hAω => ?_)
    obtain ⟨hτ,hYX⟩ := hω.1 hAω
    have hEnd : liveCarrierPath x X T ω =
        (⟨Y T ω,(hAω T le_rfl).1,fun i => hSub ((hAω T le_rfl).2 i)⟩ : interiorStrictChamber I n) := by
      apply Subtype.ext
      have hm := (hω.2 hτ).1 T le_rfl
      simpa only [Z,min_self,hYX T le_rfl] using hObs (show T ≤ T from le_rfl) hm
    rw [indicator_of_mem (show ω ∈ D from hτ)]
    change (η T)⁻¹ / H (liveCarrierPath x X 0 ω) * H (liveCarrierPath x X T ω) = w (Y T ω)
    rw [hStart,hEnd,hW _ (hAω T le_rfl)]
  change (Q.restrict B).map (f₁ ∘ Z T) =
    ((P.withDensity (A.indicator (w ∘ Y T))).map (Y T)).map f₂
  rw [Measure.restrict_congr_set hSame, hTilt,Measure.map_map hf₂ (hYm T)]
  apply Measure.map_congr
  rw [withDensity_indicator hA]
  have hEq : (f₁ ∘ Z T) =ᵐ[P.restrict A] (f₂ ∘ Y T) := by
    filter_upwards [ae_restrict_mem hA,ae_restrict_of_ae hLife] with ω hAω hω
    obtain ⟨hτ,hXY⟩ := hω.1 hAω
    change f₁ (Z T ω) = f₂ (Y T ω)
    rw [hObs le_rfl ((hω.2 hτ).1 T le_rfl),hXY T le_rfl]
    exact hRead _ (hAω T le_rfl)
  exact hEq.filter_mono (withDensity_absolutelyContinuous (P.restrict A) _).ae_le

private theorem lifetimeRank_chart_prefix_match
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {B : Fin (N+1) → ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
    {hind : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {l u : ℝ} (hseg : Icc l u ⊆ I)
    (x : interiorStrictChamber I (N+1)) (hx : ∀ i, x.val i ∈ Ioo l u)
    {Tcap T : ℝ≥0} (hT : 0 < T) (hTC : T < Tcap)
    (S : ∀ i, ScalarStoppedPrefixSDE P (B i) (hB i) ℱ (hBa i) (hind i)
      (fun z => Real.sqrt (2 * a z)) b l u (x.val i) Tcap)
    (C : Fin (N+1) → ℝ≥0) (hC : ∀ i, ∀ᵐ ω ∂P, ∀ t, ‖(S i).noise t ω‖ ≤ (C i : ℝ))
    {E : ∀ i, ScalarInteriorExhaustion I (x.val i)}
    (K : ∀ i, ScalarInteriorFamily P (B i) (hB i) ℱ (hBa i) (hind i) a b (E i))
    (τ : Ω → WithTop ℝ≥0)
    (hτ : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ ω ↔
      ω ∉ collisionEvent (DualInterlacingClock.path K) T ∧ ∀ i, (T : WithTop ℝ≥0) < (K i).lifetime ω) :
    let Y (s : ℝ≥0) (ω : Ω) (i : Fin (N+1)) := (S i).path s ω
    let X := DualInterlacingClock.path K
    let V := interiorStrictChamber (Ioo l u) (N+1)
    ∀ᵐ ω ∂P, (ω ∈ openPathSurvival V Y T →
      (T : WithTop ℝ≥0) < τ ω ∧ ∀ s ≤ T, X s ω = Y s ω) ∧
      ((T : WithTop ℝ≥0) < τ ω → (∀ s ≤ T, X s ω ∈ interiorStrictChamber I (N+1)) ∧
        (ω ∈ openPathSurvival V X T → ω ∈ openPathSurvival V Y T)) := by
  let Y (s : ℝ≥0) (ω : Ω) (i : Fin (N+1)) := (S i).path s ω
  let X := DualInterlacingClock.path K
  let V := interiorStrictChamber (Ioo l u) (N+1)
  have hChart := compactChartPrefix_pi_ae R hseg hx (hT.trans hTC) S C hC K
  filter_upwards [hChart,hτ,DualInterlacingClock.physicalClock_covers_before_lifetimes K,
    DualInterlacingClock.path_eq_raw_on_common_prefix K,
    ae_all_iff.mpr fun i => (K i).path_mem_before_lifetime] with ω hC hτ hCover hRaw hI
  have hYToLife (hY : ω ∈ openPathSurvival V Y T) : ∀ i, (T : WithTop ℝ≥0) < (K i).lifetime ω :=
    (((hC T hTC).1).mp fun i s hs => (hY s hs).2 i).1
  have hMatch (hY : ω ∈ openPathSurvival V Y T) : ∀ s ≤ T, X s ω = Y s ω :=
    (hC T hTC).2 (fun i s hs => (hY s hs).2 i)
  constructor
  · intro hY
    refine ⟨hτ.mpr ⟨?_,hYToLife hY⟩,hMatch hY⟩
    rintro ⟨s,hs,hNot⟩
    change ¬Function.Injective (X s ω) at hNot
    rw [hMatch hY s hs] at hNot
    exact hNot (hY s hs).1.injective
  · intro h
    obtain ⟨hNoColl,hLife⟩ := hτ.mp h
    obtain ⟨j,hj⟩ := (hCover T).mp hLife
    have hEq (s : ℝ≥0) (hs : s ≤ T) : X s ω = DualInterlacingClock.raw K j s ω :=
      hRaw j s (hs.trans hj.le)
    have hInj (s : ℝ≥0) (hs : s ≤ T) : Function.Injective (X s ω) := by
      by_contra hi
      exact hNoColl ⟨s,hs,hi⟩
    have hStrict (s : ℝ≥0) (hs : s ≤ T) : StrictMono (X s ω) := by
      rw [hEq s hs]
      apply strictMono_of_no_collision _ (DualInterlacingClock.raw_continuous K j ω)
      · rw [← hEq 0 bot_le,show X 0 ω = x.val from DualInterlacingClock.path_initial K ω]
        exact x.property.1
      · intro q hq
        rw [← hEq q (hq.trans hs)]
        exact hInj q (hq.trans hs)
    refine ⟨fun s hs => ⟨hStrict s hs,fun i => hI i s ((WithTop.coe_le_coe.mpr hs).trans_lt (hLife i))⟩,?_⟩
    intro hX s hs
    have hY := ((hC T hTC).1).mpr ⟨hLife,fun i q hq => (hX q hq).2 i⟩
    have he : X s ω = Y s ω := (hC T hTC).2 hY s hs
    change Y s ω ∈ V
    rw [← he]
    exact hX s hs

section ActualReference

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I) (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k) {N : ℕ}

local notation "J" => interiorStrictChamber I (N+1)
local notation "ΩB" => ConstructedBrownianDriverSpace (Fin (N+1))
local notation "PB" => constructedBrownianDriverMeasure (Fin (N+1))
local notation "BB" => constructedBrownianDriver (Fin (N+1))
local notation "ℱB" => constructedBrownianDriverFiltration (Fin (N+1))

/-- The strict reference has the actual finite-horizon Doob Markov law,
and before first chart exit its Lamperti terminal row is dominated by a
constant times the Gaussian Dyson transition. -/
theorem exists_lifetimeDoob_chart_terminalMeasure_le_gaussianDyson
    {l u : ℝ} (hlu : l ≤ u) (hseg : Icc l u ⊆ I)
    {β : ℝ → ℝ} {L M : ℝ≥0} (hβ : LipschitzWith L β) (hM : ∀ z, |β z| ≤ (M : ℝ))
    (hβeq : ∀ z ∈ Icc l u, β (scalarLampertiPrimitive a c z) =
      scalarDiffusionGenerator a b (scalarLampertiPrimitive a c) z)
    (x : J) (hx : ∀ i, x.val i ∈ Ioo l u) {T : ℝ≥0} (hT : 0 < T) (hTC : T < 1)
    (h : Fin (N+1) → ℝ → ℝ) (rate : ℝ)
    (hMeas : Measurable (fun z : J => evaluationDeterminant h z.val))
    (hPos : ∀ z : J, 0 < evaluationDeterminant h z.val)
    (hEig : ∀ t y, ∫⁻ z, ENNReal.ofReal (evaluationDeterminant h z.val) ∂
      actualFellerKMKernel F₀ R hNull₀ hc hk t y =
        fellerDoobEigenvalue rate t * ENNReal.ofReal (evaluationDeterminant h y.val))
    (C : ℝ≥0)
    (hResidual : ∀ z ∈ interiorStrictChamber (Ioo l u) (N+1),
      Real.exp (-rate * T) * (lampertiDeterminantWeight h (scalarLampertiPrimitive a c) z /
        lampertiDeterminantWeight h (scalarLampertiPrimitive a c) x.val) ≤ (C : ℝ)) :
    let φ := scalarLampertiPrimitive a c
    let H (z : J) := ENNReal.ofReal (evaluationDeterminant h z.val)
    ∃ (Q : Measure ΩB) (Z : ℝ≥0 → ΩB → J) (F : MarkovTransitionFamily J),
      IsProbabilityMeasure Q ∧ (∀ s, Measurable (Z s)) ∧
      HasMarkovFiniteDimensionalLaws Q Z (Measure.dirac x) F ∧
      (∀ s t, F.kernel s t = actualFellerKMDoobKernel F₀ R hNull₀ hc hk
        (min t T-min s T) (fellerDoobEigenvalue rate (min t T-min s T)) H) ∧
      (∀ᵐ ω ∂Q, Continuous (fun s => (Z s ω).val)) ∧
      ((Q.restrict (openPathSurvival (interiorStrictChamber (Ioo l u) (N+1))
          (fun s ω => (Z s ω).val) T)).map (fun ω => (lampertiChamber R hc (Z T ω)).val)) ≤
        (ENNReal.ofReal (Real.exp (((N+1 : ℕ) : ℝ) *
          ((M : ℝ) * (φ u - φ l) + (L : ℝ) * T + (M : ℝ)^2 / 2 * T))) *
          (C : ℝ≥0∞)) • (gaussianDyson (N+1) T (lampertiChamber R hc x)).map Subtype.val := by
  classical
  let : IsProbabilityMeasure PB := constructedBrownianDriverMeasure_probability _
  let : (PB : Measure ΩB).IsComplete := constructedBrownianDriverMeasure_complete _
  obtain ⟨hB,hBa,hInd,_,_,hNull⟩ := constructedBrownianDrivers_contract (Fin (N+1))
  have hPaths := constructedBrownianDrivers_iIndepFun_paths (Fin (N+1))
  have hVector := constructedBrownianDrivers_vector_increment_indep (Fin (N+1))
  let A (i : Fin (N+1)) := exhaustionAtStart E (startingStage E (⟨x.val i,x.property.2 i⟩ : I))
    (mem_startingStage E (⟨x.val i,x.property.2 i⟩ : I))
  let K (i : Fin (N+1)) := (exists_regular_family_for_exhaustion (hB i) ℱB (hBa i) (hInd i)
    (fun _ _ hP => hNull _ hP) R (A i)).some
  let E' (i : Fin (N+1)) := (A i).withFirst R.ordConnected (hx i) hseg
  let K' (i : Fin (N+1)) := (exists_regular_family_for_exhaustion (hB i) ℱB (hBa i) (hInd i)
    (fun _ _ hP => hNull _ hP) R (E' i)).some
  let Tcap := scalarInteriorHorizon 0
  have hCap : T < Tcap := by simpa [Tcap,scalarInteriorHorizon] using hTC
  let S (i : Fin (N+1)) : ScalarStoppedPrefixSDE PB (BB i) (hB i) ℱB (hBa i) (hInd i)
    (fun z => Real.sqrt (2*a z)) b l u (x.val i) Tcap := (K' i).prefix_data 0
  let C' (i : Fin (N+1)) := (K' i).noise_cap 0
  let D := Finset.univ.sup C'
  have hC' (i : Fin (N+1)) : ∀ᵐ ω ∂PB, ∀ t, ‖(S i).noise t ω‖ ≤ (C' i : ℝ) :=
    (K' i).noise_bound 0
  have hD (i : Fin (N+1)) : ∀ᵐ ω ∂PB, ∀ t, ‖(S i).noise t ω‖ ≤ (D : ℝ) :=
    (hC' i).mono fun _ hw t => (hw t).trans (NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := C') (Finset.mem_univ i)))
  let H (z : J) := ENNReal.ofReal (evaluationDeterminant h z.val)
  let η := fellerDoobEigenvalue rate
  have hH : Measurable H := hMeas.ennreal_ofReal
  have hHpos (z : J) : 0 < H z ∧ H z < ∞ :=
    ⟨ENNReal.ofReal_pos.mpr (hPos z),ENNReal.ofReal_lt_top⟩
  obtain ⟨τ,hτ,hLifetime,F,hZ,hProb,hStart,hK,hMarkov,hContinuous⟩ :=
    fellerKMDoob_strictReference_of_interiorFamilies F₀ R hNull₀ hc hk PB BB hB ℱB hBa hInd
      hNull hPaths hVector x K H hH hHpos η (fellerDoobEigenvalue_zero rate)
      (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_add rate) hEig T
  let X := DualInterlacingClock.path K
  let Y (s : ℝ≥0) (ω : ΩB) (i : Fin (N+1)) := (S i).path s ω
  let Q := nnrealKilledRandomInitialDoobMeasure PB x X τ H η T
  let Z (s : ℝ≥0) (ω : ΩB) := liveCarrierPath x X (min s T : ℝ≥0) ω
  let V := interiorStrictChamber (Ioo l u) (N+1)
  let φ := scalarLampertiPrimitive a c
  let Φ (z : Fin (N+1) → ℝ) (i : Fin (N+1)) := retractCoefficient φ l u hlu (z i)
  let w (z : Fin (N+1) → ℝ) := ENNReal.ofReal (Real.exp (-rate * T) *
    (evaluationDeterminant h z / evaluationDeterminant h x.val))
  let : IsProbabilityMeasure Q := hProb
  have hFDD := ContinuousPathHorizon.markovFDD_of_natural_markov Q Z hZ F hMarkov
  rw [show Q.map (Z 0) = Measure.dirac x from hStart] at hFDD
  refine ⟨Q,Z,F,hProb,fun s => (hZ s).measurable,hFDD,hK,hContinuous,?_⟩
  have hLife := lifetimeRank_chart_prefix_match R hseg x hx hT hCap S C' hC' K τ
    (hLifetime.mono fun ω hω => hω T)
  have hSub : Ioo l u ⊆ I := Ioo_subset_Icc_self.trans hseg
  have hYmeas (s : ℝ≥0) : Measurable (Y s) := Measurable.of_eval fun i =>
    (((S i).adapted s).mono ((ℱB).le s)).measurable
  have hYc (ω : ΩB) : Continuous (fun s => Y s ω) := continuous_pi fun i => (S i).continuous_path ω
  have hΦ : Continuous Φ := continuous_pi fun i =>
    (retractCoefficient_uniformContinuous hlu ((R.lampertiPrimitive_contDiffOn hc).continuousOn.mono hseg)).continuous.comp
      (continuous_apply i)
  have hW (z : Fin (N+1) → ℝ) (hz : z ∈ V) :
      w z = (η T)⁻¹ / H x * H ⟨z,hz.1,fun i => hSub (hz.2 i)⟩ := by
    dsimp [w,η,H]
    rw [fellerDoobEigenvalue_inv,ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_div_of_pos (hPos x)]
    simp only [div_eq_mul_inv]
    ac_rfl
  have hObs : ∀ z ∈ V, lampertiCoordinates a c z = Φ z := fun z hz =>
    funext fun i => (retractCoefficient_eq hlu (Ioo_subset_Icc_self (hz.2 i))).symm
  have hEq := lifetimeDoob_chart_terminalMeasure_eq PB hSub x Y X hYmeas hYc
    (fun ω => DualInterlacingClock.path_initial K ω) τ T ((ℱB).le T _ (hτ.measurableSet_gt T))
    hLife H η w hW (lampertiCoordinates a c) Φ hΦ.measurable hObs
  change ((Q.restrict (openPathSurvival V (fun s ω => (Z s ω).val) T)).map
    (lampertiCoordinates a c ∘ fun ω => (Z T ω).val)) ≤ _
  rw [hEq]
  exact compactLamperti_rank_Doob_terminalMeasure_upper R hc hlu hseg hβ hM hβeq
    x hx hT hCap S D hD h rate hMeas C hResidual

/-- A common interior starting point with nonzero confluent determinant
admits one chart and one finite upper constant, uniform over every strict
start in that chart and every positive horizon less than one. -/
theorem exists_lifetimeDoob_uniform_chart_terminalMeasure_le_gaussianDyson
    {Cb Cd : ℝ≥0} (hb : LipschitzOnWith Cb b I)
    (hdual : LipschitzOnWith Cd (fun z => deriv a z - b z) I)
    {z₀ : ℝ} (hz₀ : z₀ ∈ I)
    (h : Fin (N+1) → ℝ → ℝ) (rate : ℝ)
    (hh : ∀ j, ContDiffAt ℝ ((N+1)-1 : ℕ) (h j) z₀)
    (hW : derivativeDeterminant h z₀ ≠ 0)
    (hMeas : Measurable (fun z : J => evaluationDeterminant h z.val))
    (hPos : ∀ z : J, 0 < evaluationDeterminant h z.val)
    (hEig : ∀ t y, ∫⁻ z, ENNReal.ofReal (evaluationDeterminant h z.val) ∂
      actualFellerKMKernel F₀ R hNull₀ hc hk t y =
        fellerDoobEigenvalue rate t * ENNReal.ofReal (evaluationDeterminant h y.val)) :
    let H (z : J) := ENNReal.ofReal (evaluationDeterminant h z.val)
    ∃ l u : ℝ, z₀ ∈ Ioo l u ∧ Icc l u ⊆ I ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ (x : J), (∀ i, x.val i ∈ Ioo l u) → ∀ T : ℝ≥0, 0 < T → T < 1 →
      ∃ (Q : Measure ΩB) (Z : ℝ≥0 → ΩB → J) (F : MarkovTransitionFamily J),
        IsProbabilityMeasure Q ∧ (∀ s, Measurable (Z s)) ∧
        HasMarkovFiniteDimensionalLaws Q Z (Measure.dirac x) F ∧
        (∀ s t, F.kernel s t = actualFellerKMDoobKernel F₀ R hNull₀ hc hk
          (min t T-min s T) (fellerDoobEigenvalue rate (min t T-min s T)) H) ∧
        (∀ᵐ ω ∂Q, Continuous (fun s => (Z s ω).val)) ∧
        ((Q.restrict (openPathSurvival (interiorStrictChamber (Ioo l u) (N+1))
            (fun s ω => (Z s ω).val) T)).map (fun ω => (lampertiChamber R hc (Z T ω)).val)) ≤
          C • (gaussianDyson (N+1) T (lampertiChamber R hc x)).map Subtype.val := by
  let φ := scalarLampertiPrimitive a c
  obtain ⟨δ,hδ,hBall,hRatio⟩ := R.exists_lampertiDeterminantWeight_ratio_near_source hc hz₀ hh hW
    (show (0 : ℝ) < 1 from zero_lt_one)
  let l := z₀-δ/2
  let u := z₀+δ/2
  have hzChart : z₀ ∈ Ioo l u := ⟨by dsimp [l]; linarith,by dsimp [u]; linarith⟩
  have hlu := (hzChart.1.trans hzChart.2).le
  have hNear (z : ℝ) (hz : z ∈ Icc l u) : dist z z₀ < δ := by
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith only [show z₀-δ/2 ≤ z from hz.1,hδ],
      by linarith only [show z ≤ z₀+δ/2 from hz.2,hδ]⟩
  have hseg : Icc l u ⊆ I := fun z hz => hBall (Metric.mem_ball.mpr (hNear z hz))
  obtain ⟨β,L,M,hβ,hM,hβeq⟩ := R.exists_bounded_lipschitz_lamperti_drift hb hdual hc hlu hseg
  let C₀ : ℝ≥0 := ⟨2 * Real.exp |rate|,by positivity⟩
  let A := ENNReal.ofReal (Real.exp (((N+1 : ℕ) : ℝ) *
    ((M : ℝ) * (φ u - φ l) + (L : ℝ) + (M : ℝ)^2/2)))
  refine ⟨l,u,hzChart,hseg,A * (C₀ : ℝ≥0∞),ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top,?_⟩
  intro x hx T hT hTC
  have hTr : (T : ℝ) ≤ 1 := by exact_mod_cast hTC.le
  have hResidual (z : Fin (N+1) → ℝ) (hz : z ∈ interiorStrictChamber (Ioo l u) (N+1)) :
      Real.exp (-rate * T) *
        (lampertiDeterminantWeight h φ z / lampertiDeterminantWeight h φ x.val) ≤ (C₀ : ℝ) := by
    have hr := (hRatio x.val z x.property.1 hz.1
      (fun i => hNear _ (Ioo_subset_Icc_self (hx i)))
      (fun i => hNear _ (Ioo_subset_Icc_self (hz.2 i)))).2.2.2.2
    have hr₂ : lampertiDeterminantWeight h φ z / lampertiDeterminantWeight h φ x.val ≤ 2 := by
      change |lampertiDeterminantWeight h φ z / lampertiDeterminantWeight h φ x.val - 1| < 1 at hr
      linarith only [(abs_lt.mp hr).2]
    have hExp : Real.exp (-rate*(T : ℝ)) ≤ Real.exp |rate| := Real.exp_le_exp.mpr (calc
      -rate * (T : ℝ) ≤ |rate| * (T : ℝ) := mul_le_mul_of_nonneg_right (neg_le_abs rate) T.coe_nonneg
      _ ≤ |rate| * 1 := mul_le_mul_of_nonneg_left hTr (abs_nonneg _)
      _ = |rate| := mul_one _)
    change _ ≤ 2 * Real.exp |rate|
    calc
      _ ≤ Real.exp (-rate*(T : ℝ)) * 2 := mul_le_mul_of_nonneg_left hr₂ (Real.exp_pos _).le
      _ ≤ Real.exp |rate| * 2 := mul_le_mul_of_nonneg_right hExp (by norm_num)
      _ = _ := mul_comm _ _
  obtain ⟨Q,Z,F,hP,hZ,hF,hK,hCont,hComp⟩ :=
    exists_lifetimeDoob_chart_terminalMeasure_le_gaussianDyson F₀ R hNull₀ hc hk hlu hseg
      hβ hM hβeq x hx hT hTC h rate hMeas hPos hEig C₀ hResidual
  refine ⟨Q,Z,F,hP,hZ,hF,hK,hCont,hComp.trans ?_⟩
  apply Measure.le_iff.mpr
  intro S hS
  simp only [Measure.smul_apply,smul_eq_mul]
  apply mul_le_mul' _ le_rfl
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hTr L.coe_nonneg
  have h₂ := mul_le_mul_of_nonneg_left hTr (show 0 ≤ (M : ℝ)^2/2 by positivity)
  linarith only [h₁,h₂]

end ActualReference

end InterlacingDiffusions.Stochastic.ScalarStartLaw
