module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallDoobUniformLocalization
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallConfluentEntrance
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedConfluentEntrance
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedUpperDoobPaths

/-! The actual one-wall determinant kernels admit a uniform raw
short-prefix reference, for either reflecting orientation and for
either model of the opposite endpoint. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2250000
set_option Elab.async false
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

attribute [local instance] constructedBrownianDriverMeasure_probability

section NonregularOpposite

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (u v q₀ : I) (huv : u.val < v.val)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀ = ⊤
      else scalarFellerLowerN a b I c k q₀ = ⊤))
  {n : ℕ}

local notation "Ids" => Fin (n+1)
local notation "Xi" => interiorStrictChamber I (n+1)
local notation "Xw" => interiorStrictChamber (insert wall I) (n+1)
local notation "Pdrv" => constructedBrownianDriverMeasure Ids
local notation "Fdrv" => constructedBrownianDriverFiltration Ids
local notation "Cdrv" => constructedBrownianDrivers_contract Ids
local notation "V" => constructedOneWallUpperFamilies (W := W) (n := n) R D L hb hρ hNoise
local notation "Kw" => F.actualOneWallUpperKernel (m := n+1) G R D hNull hc hk L hb hρ hNoise u v
local notation "Ka" => F.actualOneWallUpperAmbientKernel (m := n+1) G R D hNull hc hk L hb hρ hNoise u v
local notation "Ki" => F.oneWallConfluentKilledKernel (n := n) G R D hNull hc hk L hb hρ hNoise u v

/-- The one-wall strict conditioning and confluent constructions use
the same interior restriction of the physical chamber kernel. -/
theorem oneWallConfluentKilledKernel_eq_regularInteriorUpper (t : ℝ≥0) :
    Ki t = regularInteriorUpperKernel R.isOpen (Kw t) := rfl

include q₀ huv hEnd in
/-- The actual strict one-wall observation kernel is finite. -/
theorem oneWallConfluentKilledKernel_isFinite (t : ℝ≥0) : IsFiniteKernel (Ki t) := by
  let : IsFiniteKernel (Kw t) := by
    rcases eq_zero_or_pos t with rfl | ht
    · rw [F.actualOneWallUpperKernel_zero G R D hNull hc hk L hb hρ hNoise u v]
      infer_instance
    refine ⟨⟨1,ENNReal.one_lt_top,?_⟩⟩
    intro x
    exact (F.actualOneWallUpperKernel_properties G R D hNull hc hk L hb hρ hNoise
      u v q₀ huv hEnd ht x).2
  rw [F.oneWallConfluentKilledKernel_eq_regularInteriorUpper G R D hNull hc hk L hb hρ hNoise u v]
  exact regularInteriorUpperKernel_isFinite R.isOpen (Kw t)

theorem oneWallConfluentKilledKernel_zero : Ki 0 = Kernel.id := by
  rw [F.oneWallConfluentKilledKernel_eq_regularInteriorUpper G R D hNull hc hk L hb hρ hNoise u v]
  unfold regularInteriorUpperKernel
  rw [F.actualOneWallUpperKernel_zero G R D hNull hc hk L hb hρ hNoise u v]
  exact kernelOnEmbeddedCarrier_id _

include q₀ huv hEnd in
/-- The literal one-wall collision and endpoint clock gives the exact
actual killed transition on the original constructed drivers. -/
theorem oneWallConfluentUpperKilledCarrierReference (x : Xi) :
    let z (i : Ids) : ↑(insert wall I : Set ℝ) := ⟨x.val i,mem_insert_of_mem _ (x.property.2 i)⟩
    OneWallUpperKilledCarrierReference Pdrv Fdrv wall x Ki
      (oneWallUpperVectorPath V z) (oneWallUpperJointClock V z) := by
  apply oneWallUpperKilledCarrierReference_of_rows V R D L hb hρ hNoise Cdrv.2.2.2.2.2
    (constructedBrownianDrivers_iIndepFun_paths Ids)
    (constructedBrownianDrivers_vector_increment_indep Ids)
    Ki Ka (F.oneWallConfluentKilledKernel_zero G R D hNull hc hk L hb hρ hNoise u v)
  · intro t ht y
    let i : Xi → Xw := regularInteriorUpperInclusion (wall := wall)
    let hi : MeasurableEmbedding i := measurableEmbedding_regularInteriorUpperInclusion R.isOpen
    have hD := F.map_actualOneWallUpperKernel_pos G R D hNull hc hk L hb hρ hNoise
      u v q₀ huv hEnd ht (i y)
    have hSupp := ae_regularInteriorUpperInclusion_of_density R.isOpen (Kw t) (i y) _ hD
    rw [show (Subtype.val : Xi → Ids → ℝ) = (Subtype.val : Xw → Ids → ℝ) ∘ i from rfl,
      ← Measure.map_map measurable_subtype_coe hi.measurable]
    change ((kernelOnEmbeddedCarrier hi (Kw t) y).map i).map Subtype.val = _
    rw [map_kernelOnEmbeddedCarrier hi (Kw t) y hSupp]
    exact F.map_actualOneWallUpperKernel_eq_ambient G R D hNull hc hk L hb hρ hNoise
      u v q₀ huv hEnd ht (i y)
  · intro t ht y
    rw [← F.map_actualOneWallUpperKernel_eq_ambient G R D hNull hc hk L hb hρ hNoise
      u v q₀ huv hEnd ht y]
    exact F.map_actualOneWallUpperKernel_eq_collisionKilledLaw G R D hNull hc hk L hb hρ hNoise
      u v q₀ huv hEnd Cdrv.2.2.2.2.2 (constructedBrownianDrivers_iIndepFun_paths Ids)
      (constructedBrownianDrivers_vector_increment_indep Ids) V ht y

include q₀ huv hEnd in
/-- Uniform short-time survival near an interior common start for the
actual one-wall Doob reference with a nonregular opposite endpoint. -/
theorem exists_oneWallDoob_uniform_short_raw_prefix_survival
    {Cd : ℝ≥0} (hDual : LipschitzOnWith Cd (fun z => deriv a z-b z) I)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) (g : Ids → ℝ → ℝ) (rate : ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (g j) x₀) (hW : derivativeDeterminant g x₀ ≠ 0)
    (hMeas : Measurable (fun y : Xi => evaluationDeterminant g y.val))
    (hPos : ∀ y : Xi, 0 < evaluationDeterminant g y.val)
    (hEig : ∀ (t : ℝ≥0) (y : Xi), ∫⁻ z, ENNReal.ofReal (evaluationDeterminant g z.val) ∂Ki t y =
      fellerDoobEigenvalue rate t * ENNReal.ofReal (evaluationDeterminant g y.val))
    {ε : ℝ} (hε : 0 < ε) {q : ℝ≥0∞} (hq : q < 1) :
    letI (t : ℝ≥0) : IsFiniteKernel (Ki t) :=
      F.oneWallConfluentKilledKernel_isFinite G R D hNull hc hk L hb hρ hNoise u v q₀ huv hEnd t
    OneWallUniformShortDoobPrefix V Ki x₀ g rate ε q := by
  let (t : ℝ≥0) : IsFiniteKernel (Ki t) :=
    F.oneWallConfluentKilledKernel_isFinite G R D hNull hc hk L hb hρ hNoise u v q₀ huv hEnd t
  exact exists_oneWallDoob_uniform_short_raw_prefix_survival_of_reference R D L hb hρ hNoise
    Ki (F.oneWallConfluentKilledKernel_zero G R D hNull hc hk L hb hρ hNoise u v)
    (F.oneWallConfluentUpperKilledCarrierReference G R D hNull hc hk L hb hρ hNoise u v q₀ huv hEnd)
    hDual hx₀ g rate hg hW hMeas hPos hEig hε hq

end NonregularOpposite

section RegularAbsorbingOpposite

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion (Ioo l u) isLower wall}
  {A : ScalarTwoRegularExtension a b l u}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  (hWall : wall = if isLower then l else u) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (D : ScalarRegularEndpointLimits a b (Ioo l u) wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u)) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  {n : ℕ}

local notation "Ids" => Fin (n+1)
local notation "Xi" => interiorStrictChamber (Ioo l u) (n+1)
local notation "Cdrv" => constructedBrownianDrivers_contract Ids
local notation "V" => constructedOneWallUpperFamilies (W := W) (n := n) R D L hb hρ hNoise
local notation "Ki" => actualFiniteMixedUpperInteriorKernel (m := n+1)
  F G hWall hlu hNull R D L hb hρ hNoise

/-- Uniform short-time survival near an interior common start for the
actual finite mixed Doob reference. The genuine opposing killing
endpoint remains part of the physical lifetime. -/
theorem exists_finiteMixedDoob_uniform_short_raw_prefix_survival
    {Cd : ℝ≥0} (hDual : LipschitzOnWith Cd (fun z => deriv a z-b z) (Ioo l u))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo l u) (g : Ids → ℝ → ℝ) (rate : ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (g j) x₀) (hW : derivativeDeterminant g x₀ ≠ 0)
    (hMeas : Measurable (fun y : Xi => evaluationDeterminant g y.val))
    (hPos : ∀ y : Xi, 0 < evaluationDeterminant g y.val)
    (hEig : ∀ (t : ℝ≥0) (y : Xi), ∫⁻ z, ENNReal.ofReal (evaluationDeterminant g z.val) ∂Ki t y =
      fellerDoobEigenvalue rate t * ENNReal.ofReal (evaluationDeterminant g y.val))
    {ε : ℝ} (hε : 0 < ε) {q : ℝ≥0∞} (hq : q < 1) :
    letI (t : ℝ≥0) : IsSFiniteKernel (Ki t) :=
      actualFiniteMixedUpperInteriorKernel_isSFinite F G hWall hlu hNull R D L hb hρ hNoise t
    OneWallUniformShortDoobPrefix V Ki x₀ g rate ε q := by
  let (t : ℝ≥0) : IsSFiniteKernel (Ki t) :=
    actualFiniteMixedUpperInteriorKernel_isSFinite F G hWall hlu hNull R D L hb hρ hNoise t
  exact exists_oneWallDoob_uniform_short_raw_prefix_survival_of_reference R D L hb hρ hNoise
    Ki (actualFiniteMixedUpperInteriorKernel_zero F G hWall hlu hNull R D L hb hρ hNoise)
    (finiteMixedUpperKilledCarrierReference F G hWall hlu hNull R D L hb hρ hNoise Cdrv.2.2.2.2.2
      (constructedBrownianDrivers_iIndepFun_paths Ids)
      (constructedBrownianDrivers_vector_increment_indep Ids) V)
    hDual hx₀ g rate hg hW hMeas hPos hEig hε hq

end RegularAbsorbingOpposite

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
