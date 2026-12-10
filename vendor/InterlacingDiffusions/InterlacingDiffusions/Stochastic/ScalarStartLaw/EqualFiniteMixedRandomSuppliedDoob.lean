module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedRandomSuppliedLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedDoobContinuousCoupling
public import InterlacingDiffusions.Stochastic.ConstructedBrownianDrivers

/-! The supplied finite mixed equal-size coupling with the actual
normalized source kernels on the original upper observation history. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 4500000
set_option Elab.async false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
open ScalarStartLaw ContinuousPathHorizon TwoRegularJointStage OneWallRegularTwoLevelStage
open OneWallLifetimeKernelFamily

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B : ℝ≥0 → Ω₀ → ℝ} {hB : IsBrownianReal B P₀} {ℱ : Filtration ℝ≥0 mΩ₀}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {A : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P₀) (hB := hB) (ℱ := ℱ) (hBa := hBa)
    (hind := hind) A)
  {E₁ : ScalarOneWallExhaustion (Ioo l u) false u} {E₂ : ScalarOneWallExhaustion (Ioo l u) true l}
  (X : OneWallLifetimeKernelFamily a b E₁ hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a A.dualDrift E₂ hB ℱ hBa hind)
  (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (Y₀ : ScalarTwoRegularSiegmundFamily P₀ B hB ℱ hBa hind (A.swap Dₗ Dᵤ hlu))
  (hNull : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (RY : ScalarDiffusionRegularOn a A.dualDrift (Ioo l u))
  (DY : ScalarRegularEndpointLimits a A.dualDrift (Ioo l u) l)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (LY : ℝ≥0) (hbY : LipschitzOnWith LY A.dualDrift (Ioo l u))
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

variable (X₀ : ScalarTwoRegularSiegmundFamily P₀ B hB ℱ hBa hind A)

local notation "I" => Ioo l u

variable {n : ℕ}

local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "weak" => {z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak I I
local notation "Upper" => interiorStrictChamber I (n+1)

local notation "Ky" => actualFiniteMixedUpperInteriorKernel Y Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise (m := n+1)
local notation "H" => actualFiniteMixedEqualNormalizer (n := n) R
local notation "Λ" => actualFiniteMixedEqualNormalizedLink (n := n) R
local notation "Qh" => actualFiniteMixedEqualJointDoobKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "Kh" => actualFiniteMixedEqualUpperDoobKernel (n := n) X hlu Dᵤ hNull R L hb hρ hNoise X₀
local notation "Kyh" => actualFiniteMixedEqualLowerDoobKernel (n := n)
  Y hlu Dₗ Dᵤ Y₀ hNull RY DY LY hbY hρ hNoise

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ' : Filtration ℝ≥0 mΩ}
  {XB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ' (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ' s) P}

include F in
/-- A supplied continuous mixed equal-size reflected solution driven
independently of its lower Doob row has the actual upper Doob transitions,
joint link and posterior on the original probability space. Its upper
coordinates stay in the right-closed interval simultaneously at all times. -/
theorem suppliedFiniteMixedEqualDoob_markov
    (x : Upper) (rate : ℝ) (h : Upper → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x' : Upper, 0 < H h x' ∧ H h x' < ∞)
    (S : SuppliedFiniteMixedTransformedSystem P XB hXB ℱ' hXBa hindX a b l u x.val)
    (YS : ℝ≥0 → Ω → Upper) (hYS : ∀ t, StronglyMeasurable (YS t))
    (hLowerEq : ∀ t, (fun ω => (YS t ω).val) =ᵐ[P] S.lower t)
    (M : MarkovTransitionFamily Upper)
    (hLower : HasNaturalMarkovProperty P YS hYS M)
    (hLowerK : ∀ s t, s ≤ t → M.kernel s t = Kyh rate h (t-s))
    (hLowerInit : P.map (YS 0) = (Λ h x).map (liveYProjection : Live → Upper)) :
    ∃ z₀ : Live, HasSuppliedEqualInteriorCouplingLaws (P := P) (IX := Ioc l u) (IY := Ico l u)
      x z₀ (Λ h) (Kh rate h) (Qh rate h) S.observation S.observation_measurable YS := by
  let J := Fin (n+1) ⊕ Fin (n+1)
  let Pnew := constructedBrownianDriverMeasure J
  let Bnew := constructedBrownianDriver J
  let _ : IsProbabilityMeasure Pnew := constructedBrownianDriverMeasure_probability J
  have hBnew := (constructedBrownianDrivers_contract J).1
  have hBnewm (i : J) (t : ℝ≥0) : Measurable (Bnew i t) :=
    (((constructedBrownianDrivers_contract J).2.1 i t).mono
      ((constructedBrownianDriverFiltration J).le t)).measurable
  have hBnewi := constructedBrownianDrivers_iIndepFun_paths J
  obtain ⟨ν,hν,z₀,hSDER,_,hDriverν,hIndν,hLiveν,hLaws⟩ :=
    F.actualFiniteMixedEqualContinuousCoupling X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise
      X₀ Pnew Bnew hBnew hBnewm hBnewi x rate h hh hPosFin hEigen hH
  let _ : IsProbabilityMeasure ν := hν
  let speed := actualPhysicalDualSpeed I a b ((l+u)/2) 1
  have hSpeedFin (d : ℝ) : speed d ≠ ∞ := actualPhysicalDualSpeed_ne_top d
  let μ := StrictEqualInitialFibre.measure (x := x) R.isOpen hSpeedFin (h ∘ liveYProjection)
  let _ : IsProbabilityMeasure μ := (finiteMixedEqualStrictFibre_product_start Pnew hlu R h hh x (hH x)).1
  let fallback : StrictEqualInitialFibre x := Classical.choice (nonempty_of_isProbabilityMeasure μ)
  have hMarkov (t : ℝ≥0) := actualFiniteMixedEqualNormalizedIntertwining F X Y hlu Dₗ Dᵤ Y₀ hNull
    R RY DY L hb LY hbY hρ hNoise X₀ rate h hh hPosFin hEigen hH t
  let _ : IsMarkovKernel (Λ h) := (hMarkov 0).1
  let _ (t : ℝ≥0) : IsMarkovKernel (Kh rate h t) := (hMarkov t).2.1
  exact ⟨z₀,suppliedFiniteMixedEqual_hasLaws_of_canonical R hlu Dₗ Dᵤ L hb
    x fallback z₀ (Λ h) (Kh rate h) (Qh rate h) (Kyh rate h)
    S YS hYS hLowerEq M hLower hLowerK hLowerInit ν hSDER hDriverν hIndν
    (hLiveν.mono fun _ hf t => (hf t).1) (hLiveν.mono fun _ hf t => (hf t).2) hLaws⟩

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
