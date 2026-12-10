module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedLowerKernelProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerYDoob
public import InterlacingDiffusions.Kernel.ProjectedDoob

/-! The actual positive-finite speed-weighted normalizer and Doob links for the finite mixed equal-size source. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 2200000

open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory Interval
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {A : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P) (hB := hB) (ℱ := ℱ) (hBa := hBa)
    (hind := hind) A)
  {E₁ : ScalarOneWallExhaustion (Ioo l u) false u} {E₂ : ScalarOneWallExhaustion (Ioo l u) true l}
  (X : OneWallLifetimeKernelFamily a b E₁ hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a A.dualDrift E₂ hB ℱ hBa hind)
  (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (Y₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind (A.swap Dₗ Dᵤ hlu))
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (RY : ScalarDiffusionRegularOn a A.dualDrift (Ioo l u))
  (DY : ScalarRegularEndpointLimits a A.dualDrift (Ioo l u) l)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (LY : ℝ≥0) (hbY : LipschitzOnWith LY A.dualDrift (Ioo l u))
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

variable (X₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)

local notation "mid" => (l+u)/2
local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "Pos" => Ioi (0 : ℝ)
local notation "pX" => X.actualFiniteMixedDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "pY" => Y.actualFiniteMixedDensity Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "κ" => X.realTimeKernel hNull R Dᵤ L hb hρ hNoise
local notation "ss" => scalarScaleDensity a b mid 1

variable {n : ℕ}
local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "V" => (Fin (n+1) → ℝ)
local notation "Pair" => V × V
local notation "q" => finiteMixedEqualBlockDensity (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "weakₙ" => {z : Pair | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weakₙ I I
local notation "hw" => isClosed_equalInterlacing (n+1)
local notation "speed" => actualPhysicalDualSpeed I a b mid 1
local notation "ν" => terminalInterlacingVolume weakₙ I

local notation "Q" => actualFiniteMixedEqualInteriorKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "Π" => liveYProjectionKernel weakₙ I I
local notation "Ky" => actualFiniteMixedUpperInteriorKernel Y Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise (m := n+1)

local notation "Upper" => interiorStrictChamber I (n+1)
local notation "K" => actualFiniteMixedUpperInteriorKernel (m := n+1)
  X X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "Λ₀" => physicalWeightedFibreKernel R.isOpen hw speed

/-- The actual positive-finite upper normalizer used for the finite mixed
equal convention, defined by the source speed-weighted fibre integral. -/
def actualFiniteMixedEqualNormalizer (h : Upper → ℝ≥0∞) : Upper → ℝ≥0∞ :=
  kernelNormalizer Λ₀ (h ∘ liveYProjection)

local notation "H" => actualFiniteMixedEqualNormalizer (n := n) R

/-- The actual upper normalizer is literally the source initial-fibre
integral of the lower weight times the dual-speed product. -/
theorem actualFiniteMixedEqualNormalizer_eq_lintegral
    (h : Upper → ℝ≥0∞) (hh : Measurable h) :
    ∃ hbar : V → ℝ≥0∞, Measurable hbar ∧ (∀ y : Upper, hbar y.val = h y) ∧
      ∀ x : Upper, H h x =
        ∫⁻ y in equalInitialFibre I x.val, (∏ i, speed (y i)) * hbar y := by
  let e : MeasurableEmbedding (Subtype.val : Upper → V) :=
    MeasurableEmbedding.subtype_coe (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet
  obtain ⟨hbar,hbarM,hbarH⟩ := e.exists_measurable_extend hh (fun _ => ⟨0⟩)
  refine ⟨hbar,hbarM,fun y => congrFun hbarH y,?_⟩
  intro x
  let μ : Measure V := volume.restrict (physicalLiveYFibre (weak := weakₙ) x)
  let lift : V → Pair := Prod.mk x.val
  have hLift : Measurable lift := measurable_const.prodMk measurable_id
  have hInterval : l < u := (x.property.2 0).1.trans (x.property.2 0).2
  have hwM := measurable_actualPhysicalDualSpeed R (show mid ∈ I from ⟨by linarith,by linarith⟩) 1
  have hwY : Measurable (fun y : V => ∏ i, speed (y i)) :=
    Finset.measurable_fun_prod _ (fun i _ => hwM.comp (measurable_pi_apply i))
  have hg (z : Live) : h (liveYProjection z) = hbar z.val.2 :=
    (congrFun hbarH (liveYProjection z)).symm
  calc
    H h x = ∫⁻ z : Live, hbar z.val.2 ∂Λ₀ x := by
      unfold actualFiniteMixedEqualNormalizer kernelNormalizer
      change (∫⁻ z : Live, h (liveYProjection z) ∂Λ₀ x) = _
      exact lintegral_congr hg
    _ = ∫⁻ z : Pair, hbar z.2 ∂Measure.map Subtype.val (Λ₀ x) :=
      (lintegral_map (hbarM.comp measurable_snd) measurable_subtype_coe).symm
    _ = ∫⁻ y, hbar y ∂μ.withDensity (fun y => ∏ i, speed (y i)) := by
      rw [map_physicalWeightedFibreKernel R.isOpen hw hwM
        (fun z => (show speed z ≠ ∞ from actualPhysicalDualSpeed_ne_top z)) x]
      change (∫⁻ z : Pair, hbar z.2 ∂Measure.map lift
        (μ.withDensity (fun y => ∏ i, speed (y i)))) = _
      have hm : Measurable (fun z : Pair => hbar z.2) := hbarM.comp measurable_snd
      exact lintegral_map hm hLift
    _ = _ := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hwY hbarM]
      change (∫⁻ y in physicalLiveYFibre (weak := weakₙ) x,
        (∏ i, speed (y i)) * hbar y) = _
      rw [restrict_physicalLiveYFibre_equal_eq x]

/-- The source speed-weighted fibre normalized by its actual upper
integral on the interior observation carrier. -/
def actualFiniteMixedEqualNormalizedLink (h : Upper → ℝ≥0∞) : Kernel Upper Live :=
  let _ : IsSFiniteKernel Λ₀ := physicalWeightedFibreKernel_isSFinite R.isOpen hw
    (fun z => (show speed z ≠ ∞ from actualPhysicalDualSpeed_ne_top z))
  normalizedLink Λ₀ (h ∘ liveYProjection)

local notation "Λ" => actualFiniteMixedEqualNormalizedLink (n := n) R

/-- The upper killed Karlin–McGregor kernel tilted by the actual
speed-weighted initial-fibre integral. -/
def actualFiniteMixedEqualUpperDoobKernel (rate : ℝ) (h : Upper → ℝ≥0∞)
    (t : ℝ≥0) : Kernel Upper Upper :=
  let _ : IsSFiniteKernel (K t) :=
    actualFiniteMixedUpperInteriorKernel_isSFinite X X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise t
  hTransform (K t) (fellerDoobEigenvalue rate t) (H h)

local notation "Kh" => actualFiniteMixedEqualUpperDoobKernel (n := n) X hlu Dᵤ hNull R L hb hρ hNoise X₀

/-- The actual joint interior source kernel tilted by the lower weight. -/
def actualFiniteMixedEqualJointDoobKernel (rate : ℝ) (h : Upper → ℝ≥0∞)
    (t : ℝ≥0) : Kernel Live Live :=
  let _ : IsSFiniteKernel (Q t) := actualFiniteMixedEqualInteriorKernel_isSFinite
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ t
  hTransform (Q t) (fellerDoobEigenvalue rate t) (h ∘ liveYProjection)

local notation "Qh" => actualFiniteMixedEqualJointDoobKernel (n := n) X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀

include F in
/-- Equation (27) for the finite mixed equal-size block. Both the
actual all-time lower killed eigenrelation and the finite-positive
source initial fibre integral remain explicit assumptions. -/
theorem actualFiniteMixedEqualNormalizedIntertwining
    (rate : ℝ) (h : Upper → ℝ≥0∞) (hh : Measurable h)
    (hhPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x : Upper, 0 < H h x ∧ H h x < ∞) (t : ℝ≥0) :
    IsMarkovKernel (Λ h) ∧ IsMarkovKernel (Kh rate h t) ∧ IsMarkovKernel (Qh rate h t) ∧
      Λ h ∘ₖ Kh rate h t = Qh rate h t ∘ₖ Λ h := by
  let _ : IsSFiniteKernel (K t) :=
    actualFiniteMixedUpperInteriorKernel_isSFinite X X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise t
  let _ : IsSFiniteKernel (Q t) := actualFiniteMixedEqualInteriorKernel_isSFinite
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ t
  let _ : IsSFiniteKernel Λ₀ := physicalWeightedFibreKernel_isSFinite R.isOpen hw
    (fun z => (show speed z ≠ ∞ from actualPhysicalDualSpeed_ne_top z))
  have hProj := actualFiniteMixedEqualInteriorKernel_project_y (n := n) F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ t
  exact normalizedLink_hTransform (K t) (Q t) Λ₀
    (hh.comp measurable_liveYProjection) (fun z => hhPosFin (liveYProjection z)) hH
    (fellerDoobEigenvalue_pos_finite rate t)
    (eigen_comp_projection measurable_liveYProjection (Q t) (Ky t) hProj hh (hEigen t))
    (actualFiniteMixedEqualWeightedKernel_intertwining F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ t)

include F in
/-- Equation (26), the speed-weighted lower projection of the source
joint intertwining, on the interior observation carriers. -/
theorem actualFiniteMixedEqualWeightedY_intertwining
    (t : ℝ≥0) :
    (Π ∘ₖ Λ₀) ∘ₖ K t = Ky t ∘ₖ (Π ∘ₖ Λ₀) := by
  have hLink := actualFiniteMixedEqualWeightedKernel_intertwining (n := n) F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ t
  have hProj := actualFiniteMixedEqualInteriorKernel_project_y (n := n) F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ t
  calc
    _ = Π ∘ₖ (Λ₀ ∘ₖ K t) := Kernel.comp_assoc _ _ _
    _ = (Π ∘ₖ Q t) ∘ₖ Λ₀ := by rw [hLink,Kernel.comp_assoc]
    _ = _ := by rw [hProj,Kernel.comp_assoc]

include F in
/-- The literal source fibre integral inherits the all-time upper
killed eigenrelation before its separate finite-positive assumption. -/
theorem actualFiniteMixedEqualNormalizer_eigen
    (rate : ℝ) (h : Upper → ℝ≥0∞) (hh : Measurable h)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y)
    (t : ℝ≥0) (x : Upper) :
    ∫⁻ x', H h x' ∂K t x = fellerDoobEigenvalue rate t * H h x := by
  have hProj := actualFiniteMixedEqualInteriorKernel_project_y (n := n) F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ t
  exact kernelNormalizer_eigen_of_intertwining (K t) (Q t) Λ₀
    (hh.comp measurable_liveYProjection) _ (eigen_comp_projection
      measurable_liveYProjection (Q t) (Ky t) hProj hh (hEigen t))
    (actualFiniteMixedEqualWeightedKernel_intertwining F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ t) x

/-- The actual finite mixed lower killed determinant tilted by its
given positive finite eigenfunction. -/
def actualFiniteMixedEqualLowerDoobKernel (rate : ℝ) (h : Upper → ℝ≥0∞) (t : ℝ≥0) :
    Kernel Upper Upper :=
  let _ : IsSFiniteKernel (Ky t) :=
    actualFiniteMixedUpperInteriorKernel_isSFinite Y Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise t
  hTransform (Ky t) (fellerDoobEigenvalue rate t) h

local notation "Kyh" => actualFiniteMixedEqualLowerDoobKernel (n := n)
  Y hlu Dₗ Dᵤ Y₀ hNull RY DY LY hbY hρ hNoise

include F in
/-- The tilted actual joint kernel projects onto the actual lower Doob kernel. -/
theorem actualFiniteMixedEqualLowerDoob_projection
    (rate : ℝ) (h : Upper → ℝ≥0∞) (hh : Measurable h)
    (hhPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y) (t : ℝ≥0) :
    IsMarkovKernel (Qh rate h t) ∧ IsMarkovKernel (Kyh rate h t) ∧
      Π ∘ₖ Qh rate h t = Kyh rate h t ∘ₖ Π := by
  let _ : IsSFiniteKernel (Q t) := actualFiniteMixedEqualInteriorKernel_isSFinite
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ t
  let _ : IsSFiniteKernel (Ky t) :=
    actualFiniteMixedUpperInteriorKernel_isSFinite Y Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise t
  exact projected_hTransform measurable_liveYProjection (Q t) (Ky t)
    (actualFiniteMixedEqualInteriorKernel_project_y
      F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ t)
    hh hhPosFin (fellerDoobEigenvalue_pos_finite rate t) (hEigen t)

include F in
/-- The normalized speed-weighted lower link intertwines the two actual
Doob kernels with the positive finite source normalizer. -/
theorem actualFiniteMixedEqualNormalizedY_intertwining
    (rate : ℝ) (h : Upper → ℝ≥0∞) (hh : Measurable h)
    (hhPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x : Upper, 0 < H h x ∧ H h x < ∞) (t : ℝ≥0) :
    (Π ∘ₖ Λ h) ∘ₖ Kh rate h t = Kyh rate h t ∘ₖ (Π ∘ₖ Λ h) := by
  have hLink := (actualFiniteMixedEqualNormalizedIntertwining
    F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ rate h hh hhPosFin hEigen hH t).2.2.2
  have hProj := (actualFiniteMixedEqualLowerDoob_projection
    F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ rate h hh hhPosFin hEigen t).2.2
  calc
    _ = Π ∘ₖ (Λ h ∘ₖ Kh rate h t) := Kernel.comp_assoc _ _ _
    _ = (Π ∘ₖ Qh rate h t) ∘ₖ Λ h := by rw [hLink,Kernel.comp_assoc]
    _ = _ := by rw [hProj,Kernel.comp_assoc]

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
