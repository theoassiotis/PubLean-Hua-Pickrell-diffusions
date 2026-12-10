module

public import InterlacingDiffusions.Kernel.FixedTimeKilledCarrierTransition
public import InterlacingDiffusions.Kernel.KilledDoobTransition
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightPairKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightConditionalLaw

/-! The actual absorbing-right killed laws on the physical pair carrier,
with the original moving-wall and autonomous paths as readouts. -/

@[expose] public section
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 850000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage.StageConstruction

open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {I : Set ℝ} {wall : ℝ}
  {y : Fin (n+1) → ℝ} {G : LowerRow ℱ n I wall (fun _ => y)}
  {E : ScalarOneWallExhaustion I false wall} {x : Fin n → ℝ}
  {a b : ℝ → ℝ} {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (C : StageConstruction (a := a) (b := b) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G E x)

local notation "Pair" => greaterYOneRegularRightPairState n I wall
local notation "τ" => G.collisionTime

/-- Direct upper and lower readout of the actual reflected solution. -/
def pairObservation (t : ℝ≥0) (ω : Ω) : (Fin n → ℝ) × (Fin (n+1) → ℝ) :=
  (path G E C.delta x C.prefixes t ω,G.path t ω)

theorem pairObservation_adapted : StronglyAdapted ℱ (pairObservation C) :=
  fun t => (path_adapted G E C.delta x C.prefixes t).prodMk (G.adapted t)

theorem pairObservation_measurable (t : ℝ≥0) : Measurable (pairObservation C t) :=
  ((pairObservation_adapted C t).mono (ℱ.le t)).measurable

theorem pairObservation_initial (ω : Ω) : pairObservation C 0 ω = (x,y) := by
  rw [pairObservation,path_initial,G.initial]

theorem pairObservation_continuousAt_before_collision :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ContinuousAt (fun s => pairObservation C s ω) t := by
  filter_upwards [C.continuousAt_before_collision] with ω h t ht
  exact (h t ht).1.prodMk (G.continuous ω).continuousAt

theorem pairObservation_mem_live :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → pairObservation C t ω ∈ Pair := by
  filter_upwards [state_mem_absorbingRight_live C] with ω h t ht
  have hw := h t ht
  exact ⟨hw.1,hw.2.1,(fun i => hw.2.2 (.inl i)),fun j => hw.2.2 (.inr j)⟩

theorem pairObservation_carrierPath_measurable (hI : MeasurableSet I) (z₀ : Pair) (r : ℝ) :
    Measurable (liveCarrierPath z₀ (pairObservation C) r) :=
  liveCarrierPath_measurable (measurableSet_greaterYOneRegularRightPairState hI)
    z₀ (pairObservation C) (pairObservation_measurable C) r

theorem pairObservation_carrierPath_coe_of_live (z₀ : Pair) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      (liveCarrierPath z₀ (pairObservation C) t ω).val = pairObservation C t ω := by
  filter_upwards [pairObservation_mem_live C] with ω h t ht
  simpa only [Real.toNNReal_coe] using liveCarrierPath_coe_of_mem z₀ (pairObservation C) (t : ℝ) ω
    (by simpa only [Real.toNNReal_coe] using h t ht)

theorem pairObservation_carrierPath_continuousOn (z₀ : Pair) :
    ∀ᵐ ω ∂P, ContinuousOn (fun r => liveCarrierPath z₀ (pairObservation C) r ω)
      {r | (r : WithTop ℝ) < nnrealClockToReal (τ ω)} :=
  continuousOn_liveCarrierPath_before_killing z₀ (pairObservation C) τ
    (pairObservation_continuousAt_before_collision C) (pairObservation_mem_live C)

include C in
theorem pairObservation_collisionTime_pos : ∀ᵐ ω ∂P, (0 : WithTop ℝ≥0) < τ ω :=
  Eventually.of_forall fun ω => bot_le.trans_lt (C.clock_strict_before_collision 0 ω)

theorem pairObservation_killedLaw_zero (h0 : (x,y) ∈ Pair) :
    nnrealKilledCarrierMeasure P ⟨(x,y),h0⟩ (pairObservation C) τ 0 = Measure.dirac ⟨(x,y),h0⟩ :=
  nnrealKilledCarrierMeasure_zero_eq_dirac P ⟨(x,y),h0⟩ (pairObservation C) τ
    (Eventually.of_forall (pairObservation_initial C)) (pairObservation_collisionTime_pos C)

/-- The actual typed killed law maps to the same ambient readout on any
original event, with the identical lower first-collision clock. -/
theorem map_pack_pairObservation_killedLawOn (hI : MeasurableSet I)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (z₀ : Pair) (A : Set Ω) (t : ℝ≥0) :
    Measure.map greaterYOneRegularRightPackLive
      (nnrealKilledCarrierMeasure (P.restrict A) z₀ (pairObservation C) τ t) = C.killedLawOn A t := by
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin (n+1) => ℝ)).symm
  have h := nnrealKilledCarrierMeasure_map_at_fixed_time (P.restrict A)
    (measurableSet_greaterYOneRegularRightPairState hI) z₀ (pairObservation C) τ e e.measurable t
    (pairObservation_measurable C)
    (ℱ.le t _ (measurableSet_survives (G := G) hNull t))
    (ae_restrict_of_ae ((pairObservation_mem_live C).mono fun _ h => h t))
  have hEq : (fun ω => e (pairObservation C t ω)) = C.state t := rfl
  change Measure.map (fun z : Pair => e z.val)
    (nnrealKilledCarrierMeasure (P.restrict A) z₀ (pairObservation C) τ t) = _
  simpa only [killedLawOn,Function.comp_def,hEq] using h

end InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStage.StageConstruction

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open GreaterYOneRegularRightStage InterlacingDiffusions.Analysis

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B₀ t sample-B₀ s sample) inferInstance) (ℱ₀ s) P₀}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (Y : OneWallLifetimeKernelFamily a d W hB₀ ℱ₀ hBa₀ hind₀)
  (H : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall) (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerLowerN a b I c k q₀.val = ⊤)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ}
  {y : Fin (n+1) → ℝ} {G : LowerRow ℱ n I wall (fun _ => y)}
  {E' : ScalarOneWallExhaustion I false wall} {x : Fin n → ℝ}
  {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (C : StageConstruction (a := a) (b := b) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) G E' x)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)

local notation "Pair" => greaterYOneRegularRightPairState n I wall
local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "τ" => G.collisionTime
local notation "pack" => greaterYOneRegularRightPackLive (n := n) (I := I) (wall := wall)
local notation "emb" => measurableEmbedding_greaterYOneRegularRightPackLive (n := n) (wall := wall) R.isOpen.measurableSet
local notation "K" => actualGreaterYOneRegularRightAmbientBlockKernel (n := n) X Y H R R' D' hNull₀ hc hk
  L hbd hρ hNoise u v
local notation "Q" => actualGreaterYOneRegularRightPairKernel (n := n) X Y H R R' D' hNull₀ hc hk
  L hbd hρ hNoise u v

include D hd q₀ huv hEnd hNull in
/-- An identified ambient fixed-start row is the law of the actual typed
pair, including the wall and the original killing event. -/
theorem absorbingRightPairKilledLaw_eq_of_ambient (z₀ : Pair) (t : ℝ≥0)
    (hLaw : C.killedLawOn univ t = K t (pack z₀)) :
    nnrealKilledCarrierMeasure P z₀ C.pairObservation τ t = Q t z₀ := by
  apply (emb).map_injective
  have he := C.map_pack_pairObservation_killedLawOn R.isOpen.measurableSet hNull z₀ univ t
  rw [Measure.restrict_univ] at he
  rw [he,hLaw,map_actualGreaterYOneRegularRightPairKernel X Y H R R' D D' hd hNull₀ hc hk
    L hbd hρ hNoise q₀ u v huv hEnd t z₀]

include D hd q₀ huv hEnd hNull in
/-- Eventwise ambient identification transfers to the original typed
killed pair on the same basis. -/
theorem absorbingRightPairKilledLaw_eq_bind_of_ambient (z₀ : Pair)
    (s t : ℝ≥0) (A : Set Ω)
    (hLaw : C.killedLawOn A t = (C.killedLawOn A s).bind (K (t-s))) :
    nnrealKilledCarrierMeasure (P.restrict A) z₀ C.pairObservation τ t =
      (nnrealKilledCarrierMeasure (P.restrict A) z₀ C.pairObservation τ s).bind (Q (t-s)) := by
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Idx => ℝ)).symm
  apply nnrealKilledCarrierMeasure_bind_of_ambient (P.restrict A)
    (measurableSet_greaterYOneRegularRightPairState R.isOpen.measurableSet) z₀ C.pairObservation τ
    e e.measurable emb s t (Q (t-s)) (K (t-s)) C.pairObservation_measurable
    (fun t => ℱ.le t _ (StageConstruction.measurableSet_survives (G := G) hNull t))
    (fun t => ae_restrict_of_ae ((C.pairObservation_mem_live).mono fun _ h => h t))
    (map_actualGreaterYOneRegularRightPairKernel X Y H R R' D D' hd hNull₀ hc hk
      L hbd hρ hNoise q₀ u v huv hEnd (t-s))
  have hEq (r : ℝ≥0) : (fun ω => e (C.pairObservation r ω)) = C.state r := rfl
  simpa only [StageConstruction.killedLawOn,Function.comp_def,hEq] using hLaw

end InterlacingDiffusions.Stochastic.ScalarStartLaw
