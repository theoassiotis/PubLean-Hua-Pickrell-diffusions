module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYWeightedKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerYDoob
public import InterlacingDiffusions.Kernel.WeightedFibreUpperSupport

/-! The actual speed-weighted fibre, its finite-positive normalization,
and the opposite unequal Doob intertwinings. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c v : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "kd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "speed" => actualPhysicalDualSpeed I a b c k

variable {n : ℕ}
local notation "Y" => Fin (n+2) → ℝ
local notation "Pair" => (Fin (n+1) → ℝ) × Y
local notation "Upper" => interiorStrictChamber I (n+1)
local notation "Lower" => interiorStrictChamber I (n+2)
local notation "relation" => {z : Pair | greaterYInterlaces z.1 z.2}
local notation "hw" => isClosed_greaterYInterlacing (n+1)
local notation "Live" => GreaterYInitialLive I (n+1)
local notation "Q" => actualGreaterYFellerBlockKernel (n := n+1) F G R hNull hc hk
local notation "K" => actualFellerKMKernel (n := n+1) F R hNull hc hk
local notation "Ky" => actualFellerKMKernel (n := n+2) G R.dual hNull hc kd
local notation "Λ₀" => physicalWeightedFibreKernel R.isOpen hw speed
local notation "Π" => liveYProjectionKernel relation I I

/-- The actual initial fibre integral that normalizes the larger lower row. -/
def actualGreaterYNormalizer (h : Lower → ℝ≥0∞) : Upper → ℝ≥0∞ :=
  kernelNormalizer Λ₀ (h ∘ liveYProjection)

local notation "H" => actualGreaterYNormalizer (n := n) (c := c) (k := k) R

include R hc hk in
/-- This is the source integral over the true lower fibre, including both
exterior intervals. The extension is used only for the null collision set. -/
theorem actualGreaterYNormalizer_eq_lintegral
    (h : Lower → ℝ≥0∞) (hh : Measurable h) :
    ∃ hbar : Y → ℝ≥0∞, Measurable hbar ∧ (∀ y : Lower, hbar y.val = h y) ∧
      ∀ x : Upper, H h x =
        ∫⁻ y in greaterYInitialFibre I x.val,
          ENNReal.ofReal (∏ i, scalarScaleDensity a b c k (y i)) * hbar y := by
  have hwM := measurable_actualPhysicalDualSpeed R hc k
  have hwFin := actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
  obtain ⟨hbar,hbarM,hbarH,hInt⟩ :=
    kernelNormalizer_physicalWeightedFibreKernel_Y R.isOpen hw hwM hwFin hh
  refine ⟨hbar,hbarM,hbarH,fun x => ?_⟩
  unfold actualGreaterYNormalizer
  rw [hInt x,restrict_physicalLiveYFibre_greaterY_eq]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_greaterYInitialFibre R.isOpen.measurableSet x.val)] with y hy
  rw [prod_actualPhysicalDualSpeed hk _ hy.2]

/-- The speed-weighted link tilted by the lower eigenfunction. -/
def actualGreaterYNormalizedLink (h : Lower → ℝ≥0∞) : Kernel Upper Live :=
  let _ : IsSFiniteKernel Λ₀ := physicalWeightedFibreKernel_isSFinite R.isOpen hw
    (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
  normalizedLink Λ₀ (h ∘ liveYProjection)

/-- The literal determinant kernel is s-finite at every nonnegative time. -/
theorem actualGreaterYFellerBlockKernel_isSFinite (t : ℝ≥0) : IsSFiniteKernel (Q t) := by
  let _ : SFinite (interlacingLiveVolume relation I I) := liveVolume_sFinite R relation hw
  rcases eq_zero_or_pos t with rfl | ht
  · rw [actualGreaterYFellerBlockKernel_zero]
    infer_instance
  unfold actualGreaterYFellerBlockKernel actualFellerBlockKernel
  rw [ite_eq_right ht.ne']
  apply densityKernel_isSFinite
  exact fun _ _ => ENNReal.ofReal_ne_top

/-- The literal joint block tilted by the larger lower row's eigenfunction. -/
def actualGreaterYJointDoobKernel (rate : ℝ) (h : Lower → ℝ≥0∞)
    (t : ℝ≥0) : Kernel Live Live :=
  let _ := actualGreaterYFellerBlockKernel_isSFinite (n := n) F G R hNull hc hk t
  hTransform (Q t) (fellerDoobEigenvalue rate t) (h ∘ liveYProjection)

local notation "Λ" => actualGreaterYNormalizedLink (n := n) (c := c) (k := k) R
local notation "Qh" => actualGreaterYJointDoobKernel (n := n) F G R hNull hc hk
local notation "Kh" => fun rate h t =>
  actualFellerKMDoobKernel F R hNull hc hk t (fellerDoobEigenvalue rate t) (H h)
local notation "Kyh" => fun rate h t =>
  actualFellerKMDoobKernel G R.dual hNull hc kd t (fellerDoobEigenvalue rate t) h

/-- The actual fibre normalizer inherits its all-time eigenrelation from
that of the killed lower Karlin–McGregor kernel. -/
theorem actualGreaterYNormalizer_eigen
    (hv : v ∈ I) (hL : scalarFellerLowerN a b I c k v = ⊤) (hU : scalarFellerUpperN a b I c k v = ⊤)
    (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y)
    (t : ℝ≥0) (x : Upper) :
    ∫⁻ x', H h x' ∂K t x = fellerDoobEigenvalue rate t * H h x := by
  exact kernelNormalizer_eigen_of_intertwining (K t) (Q t) Λ₀
    (hh.comp measurable_liveYProjection) _ (eigen_comp_projection measurable_liveYProjection (Q t) (Ky t)
      (actualGreaterYFellerBlockKernel_project_y F G R hNull hc hk hv hL hU t) hh (hEigen t))
    (actualFellerGreaterYWeightedKernel_intertwining F G R hNull hc hk hv hL hU t) x

/-- The normalized intertwining for the opposite unequal carrier. The
exact source normalizer is assumed strictly positive and finite. -/
theorem actualGreaterYNormalizedIntertwining
    (hv : v ∈ I) (hL : scalarFellerLowerN a b I c k v = ⊤) (hU : scalarFellerUpperN a b I c k v = ⊤)
    (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hhPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x : Upper, 0 < H h x ∧ H h x < ∞) (t : ℝ≥0) :
    IsMarkovKernel (Λ h) ∧ IsMarkovKernel (Kh rate h t) ∧ IsMarkovKernel (Qh rate h t) ∧
      Λ h ∘ₖ Kh rate h t = Qh rate h t ∘ₖ Λ h := by
  let _ := actualFellerKMKernel_isFinite (n := n+1) F R hNull hc hk t
  let _ := actualGreaterYFellerBlockKernel_isSFinite (n := n) F G R hNull hc hk t
  let _ : IsSFiniteKernel Λ₀ := physicalWeightedFibreKernel_isSFinite R.isOpen hw
    (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
  exact normalizedLink_hTransform (K t) (Q t) Λ₀
    (hh.comp measurable_liveYProjection) (fun z => hhPosFin (liveYProjection z)) hH
    (fellerDoobEigenvalue_pos_finite rate t)
    (eigen_comp_projection measurable_liveYProjection (Q t) (Ky t)
      (actualGreaterYFellerBlockKernel_project_y F G R hNull hc hk hv hL hU t) hh (hEigen t))
    (actualFellerGreaterYWeightedKernel_intertwining F G R hNull hc hk hv hL hU t)

/-- The joint tilted kernel projects onto the actual lower Doob kernel. -/
theorem actualGreaterYLowerDoob_projection
    (hv : v ∈ I) (hL : scalarFellerLowerN a b I c k v = ⊤) (hU : scalarFellerUpperN a b I c k v = ⊤)
    (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hhPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y) (t : ℝ≥0) :
    IsMarkovKernel (Qh rate h t) ∧ IsMarkovKernel (Kyh rate h t) ∧
      Π ∘ₖ Qh rate h t = Kyh rate h t ∘ₖ Π := by
  let _ := actualGreaterYFellerBlockKernel_isSFinite (n := n) F G R hNull hc hk t
  let _ := actualFellerKMKernel_isFinite (n := n+2) G R.dual hNull hc kd t
  exact projected_hTransform measurable_liveYProjection (Q t) (Ky t)
    (actualGreaterYFellerBlockKernel_project_y F G R hNull hc hk hv hL hU t)
    hh hhPosFin (fellerDoobEigenvalue_pos_finite rate t) (hEigen t)

/-- The normalized lower link intertwines the actual upper and lower Doob
operators, with the same normalization as the joint transition. -/
theorem actualGreaterYNormalizedY_intertwining
    (hv : v ∈ I) (hL : scalarFellerLowerN a b I c k v = ⊤) (hU : scalarFellerUpperN a b I c k v = ⊤)
    (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hhPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x : Upper, 0 < H h x ∧ H h x < ∞) (t : ℝ≥0) :
    (Π ∘ₖ Λ h) ∘ₖ Kh rate h t = Kyh rate h t ∘ₖ (Π ∘ₖ Λ h) := by
  have hLink := (actualGreaterYNormalizedIntertwining F G R hNull hc hk hv hL hU
    rate h hh hhPosFin hEigen hH t).2.2.2
  have hProj := (actualGreaterYLowerDoob_projection F G R hNull hc hk hv hL hU
    rate h hh hhPosFin hEigen t).2.2
  calc
    _ = Π ∘ₖ (Λ h ∘ₖ Kh rate h t) := Kernel.comp_assoc _ _ _
    _ = (Π ∘ₖ Qh rate h t) ∘ₖ Λ h := by rw [hLink,Kernel.comp_assoc]
    _ = _ := by rw [hProj,Kernel.comp_assoc]

/-- The tilted upper Karlin–McGregor operators form a Markov semigroup
with the inherited eigenrelation and the exact finite-positive integral. -/
theorem actualGreaterYUpperDoob_semigroup
    (hv : v ∈ I) (hL : scalarFellerLowerN a b I c k v = ⊤) (hU : scalarFellerUpperN a b I c k v = ⊤)
    (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x : Upper, 0 < H h x ∧ H h x < ∞) :
    Kh rate h 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (Kh rate h t)) ∧
      ∀ s t, Kh rate h (s+t) = Kh rate h t ∘ₖ Kh rate h s := by
  let _ : IsSFiniteKernel Λ₀ := physicalWeightedFibreKernel_isSFinite R.isOpen hw
    (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
  exact actualFellerKMDoobKernel_semigroup F R hNull hc hk (fellerDoobEigenvalue rate)
    (H h) (measurable_kernelNormalizer Λ₀ (hh.comp measurable_liveYProjection)) hH
    (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_add rate)
    (actualGreaterYNormalizer_eigen F G R hNull hc hk hv hL hU rate h hh hEigen)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
