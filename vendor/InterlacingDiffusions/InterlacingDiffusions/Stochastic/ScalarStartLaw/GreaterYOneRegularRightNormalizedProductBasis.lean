module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYInitialFibreProduct
public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageCountableBasis

/-! The full normalized random fibre on the completed independent
product with the original Brownian drivers. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open GreaterYOneRegularRightStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (Dpr : ScalarRegularEndpointLimits a b I wall) (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val) (hEnd : scalarFellerLowerN a b I c k q₀.val = ⊤)

variable {n : ℕ}
local notation "Upper" => interiorStrictChamber I (n+1)
local notation "Lower" => interiorStrictChamber I (n+2)
local notation "Pair" => GreaterYInitialLive I (n+1)
local notation "weak" => {z : (Fin (n+1) → ℝ) × (Fin (n+2) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "H" => actualGreaterYNormalizer (n := n) (c := c) (k := k) R
local notation "Qi" => actualGreaterYOneRegularRightInteriorPairKernel (n := n+1)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

variable {Ωp : Type*} {mΩp : MeasurableSpace Ωp} (Pp : Measure Ωp) [IsProbabilityMeasure Pp]
  (D : (Fin (n+1) ⊕ Fin (n+2)) → ℝ≥0 → Ωp → ℝ)
  (hD : ∀ i, IsBrownianReal (D i) Pp) (hDm : ∀ i t, Measurable (D i t))
  (hDi : iIndepFun (fun i ω t => D i t ω) Pp)

local notation "Phys" => greaterYOneRegularRightPairState (n+1) I wall
local notation "w" => InterlacingWallIndices.greaterY (n+1)

include Dpr hd q₀ huv hEnd hD hDm hDi in
/-- The exact normalized source fibre and the original independent
Brownian vector give a right-wall reflected basis with the literal
interior killed kernel. The countable initial selection covers both
exterior gaps without any uniform positive separation assumption. -/
theorem exists_greaterYOneRegularRightNormalizedProductBasis
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (x₀ : Upper) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hNormalizer : 0 < H h x₀ ∧ H h x₀ < ∞) :
    let hf : Pair → ℝ≥0∞ := h ∘ liveYProjection
    let speedFin := (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
    let μ := StrictGreaterYInitialFibre.measure (x := x₀) R.isOpen speedFin hf
    let Pj := (μ.prod Pp).completion
    letI : IsProbabilityMeasure μ :=
      (greaterYStrictFibre_product_start (n := n) Pp R hc h hh x₀ hNormalizer).1
    letI : IsProbabilityMeasure Pj := completion_probability (μ.prod Pp)
    let ℱj := initialProductCompleteFiltration μ Pp (driverVectorNaturalFiltration D hDm)
    let ℱl := initialProductCompleteFiltration μ Pp
      (driverVectorNaturalFiltration (D ∘ Sum.inr) (fun i => hDm (.inr i)))
    let Ξ := InitialProductSpace μ Pp
    ∃ C : ReflectedFixedTimeKernelBasis Pj ℱj ℱl (fun i t (ω : Ξ) => D (.inl i) t ω.2)
        a b (oneWallLowerContactGap w false wall) (oneWallUpperContactGap w false wall)
        x₀.val (fun ω : Ξ => ω.1.lowerState) Qi,
      (∀ᵐ ω ∂Pj, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.lifetime ω → C.observation t ω ∈ Phys) ∧
      ∀ t : ℝ≥0, ∀ᵐ ω ∂Pj, (t : WithTop ℝ≥0) < C.lifetime ω → (C.observation t ω).1 ∈ Upper := by
  intro hf speedFin μ Pj ℱj ℱl Ξ
  let _ : IsProbabilityMeasure μ :=
    (greaterYStrictFibre_product_start (n := n) Pp R hc h hh x₀ hNormalizer).1
  let _ : IsProbabilityMeasure Pj := completion_probability (μ.prod Pp)
  let BL := D ∘ Sum.inr
  let hBLm : ∀ i t, Measurable (BL i t) := fun i => hDm (.inr i)
  let B₁ (i : Fin (n+1) ⊕ Fin (n+2)) (t : ℝ≥0) (ω : Ξ) := D i t ω.2
  have hLe : ℱl ≤ ℱj := initialProductComplete_driverFiltration_precomp_le μ Pp D hDm Sum.inr
  obtain ⟨hB₁,hBa₁,hInd₁,hCross,hJoint⟩ := initialProductComplete_driverVector_contract μ Pp D hD hDm hDi
  obtain ⟨_,hLBa,hLInd,_,_⟩ := initialProductComplete_driverVector_contract μ Pp BL
    (fun i => hD (.inr i)) hBLm (hDi.precomp Sum.inr_injective)
  have hNullL (N : Set Ξ) (hN : Pj N = 0) : MeasurableSet[ℱl 0] N :=
    initialProductCompleteFiltration_null_initial μ Pp _ N hN
  have hPaths := initialProductComplete_iIndepFun_paths μ Pp D hDm hDi
  have hPathInd (i : Fin (n+1)) (j : Fin (n+2)) :
      IndepFun (fun ω t => B₁ (.inl i) t ω) (fun ω t => B₁ (.inr j) t ω) Pj :=
    hPaths.indepFun (show (Sum.inl i : Fin (n+1) ⊕ Fin (n+2)) ≠ Sum.inr j from Sum.inl_ne_inr)
  have hInit : Measurable[ℱl 0] (fun ω : Ξ => ω.1) :=
    initialProductCompleteFiltration_initial_measurable μ Pp _
  let y (ω : Ξ) := ω.1.lowerState
  have hyM : StronglyMeasurable[ℱl 0] y :=
    (StrictGreaterYInitialFibre.lowerState_measurable.comp hInit).stronglyMeasurable
  have h0 (ω : Ξ) : (x₀.val,y ω) ∈ interlacingLiveSet weak I I :=
    ⟨ω.1.interlaces,ω.1.strictMono,x₀.property.2,ω.1.lower_mem_interval⟩
  have hWall := OneWallLifetimeKernelFamily.physicalWall_mem_closure (W := W)
  have hSide (x : ℝ) (hx : x ∈ I) : x < wall :=
    W.strict_side_of_mem R.ordConnected Dpr.endpoint_outside hx
  exact exists_greaterYOneRegularRight_countableKernelBasis X Y G R R' Dpr D' hd hNull hc hk L hbd hρ hNoise
    q₀ u v huv hEnd B₁ hB₁ ℱj ℱl hBa₁ hInd₁ hLBa hLInd hLe hSide hCross hJoint hNullL hPathInd
    hWall Lb hb x₀.property hyM h0

end InterlacingDiffusions.Stochastic.ScalarStartLaw
