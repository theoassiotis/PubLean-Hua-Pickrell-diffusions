module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularRightNormalizedKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUpperSemigroup

/-! The normalized intertwining for the actual equal-size right-wall
kernel on the strict interior upper observation carrier. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {wall : ℝ} {W : ScalarOneWallExhaustion I false wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hN : scalarFellerLowerN a b I c k q₀ = ⊤)

local notation "p" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
local notation "hkhat" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)

variable {n : ℕ}
local notation "Pair" => (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)
local notation "weakₙ" => {z : Pair | equalInterlaces z.1 z.2}
local notation "Xi" => interiorStrictChamber I (n+1)
local notation "Xw" => interiorStrictChamber (insert wall I) (n+1)
local notation "Y" => interiorStrictChamber I (n+1)
local notation "S" => interlacingLiveSet weakₙ (insert wall I) I
local notation "Π" => liveYProjectionKernel weakₙ (insert wall I) I
local notation "w" => actualPhysicalDualSpeed I a b c k
local notation "hw" => isClosed_equalInterlacing (n+1)
local notation "hJ" => R.isOpen.measurableSet.insert wall
local notation "Lw" => regularWeightedFibreKernel R.isOpen hJ hw w
local notation "Li" => actualEqualRightRegularInteriorWeightedFibreKernel
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen
local notation "H" => actualEqualRightRegularNormalizer
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen
local notation "Λ" => actualEqualRightRegularNormalizedLink
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen
local notation "Qw" => OneWallRegularTwoLevelStage.actualEqualRightRegularSemigroupKernel (n := n)
  F G R D hNull hc hk L hb hρ hNoise u v
local notation "Khat" => actualFellerKMKernel (n := n+1) G R.dual hNull hc hkhat

local notation "Kw" => F.actualOneWallUpperKernel (m := n+1) G R D hNull hc hk L hb hρ hNoise u v
local notation "Ki" => fun t => regularInteriorUpperKernel R.isOpen (Kw t)
local notation "hEnd" => (Or.inr hN)
local notation "Qh" => F.actualEqualRightRegularYDoobKernel (n := n) G R D hNull hc hk
  L hb hρ hNoise q₀ u v huv hN

include q₀ huv hN in
/-- The collision-killed reference upper transition has bounded mass. -/
theorem actualEqualRightRegularUpperKernel_isFinite (t : ℝ≥0) : IsFiniteKernel (Kw t) := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [F.actualOneWallUpperKernel_zero G R D hNull hc hk L hb hρ hNoise u v]
    infer_instance
  refine ⟨⟨1,ENNReal.one_lt_top,?_⟩⟩
  intro x
  exact (F.actualOneWallUpperKernel_properties (n := n) G R D hNull hc hk
    L hb hρ hNoise u v q₀ huv hEnd ht x).2

include q₀ huv hN in
theorem actualEqualRightRegularUpperKernel_supportsInterior (t : ℝ≥0) (x : Xi) :
    ∀ᵐ y ∂Kw t (regularInteriorUpperInclusion x),
      y ∈ range (regularInteriorUpperInclusion (I := I) (wall := wall) (m := n+1)) := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [F.actualOneWallUpperKernel_zero G R D hNull hc hk L hb hρ hNoise u v,Kernel.id_apply]
    exact (ae_dirac_iff
      (measurableEmbedding_regularInteriorUpperInclusion (wall := wall) R.isOpen).measurableSet_range).mpr
      (mem_range_self x)
  · exact ae_regularInteriorUpperInclusion_of_density R.isOpen (Kw t) _ _
      (F.map_actualOneWallUpperKernel_pos G R D hNull hc hk L hb hρ hNoise
        u v q₀ huv hEnd ht (regularInteriorUpperInclusion x))

include q₀ huv hN in
/-- Equation (25) with the upper start and observation in the strict interior. -/
theorem actualEqualRightRegularInteriorWeightedKernel_intertwining (t : ℝ≥0) :
    Li ∘ₖ Ki t = Qw t ∘ₖ Li := by
  let U := (exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind
    (fun N _ => hNull N) R hc E).some
  exact link_intertwining_kernelOnEmbeddedCarrier_of_rows
    (measurableEmbedding_regularInteriorUpperInclusion (wall := wall) R.isOpen) Lw (Kw t) (Qw t)
    (F.actualEqualRightRegularUpperKernel_supportsInterior G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hN t)
    (fun x => F.actualEqualRightRegularWeightedKernel_intertwining G R D hNull L hb hρ hNoise
      hc hk U q₀ u v huv hN t (regularInteriorUpperInclusion x) x.property.2)

include q₀ huv hN in
/-- Equation (26) on the interior upper observation carrier. -/
theorem actualEqualRightRegularInteriorWeightedY_intertwining (t : ℝ≥0) :
    (Π ∘ₖ Li) ∘ₖ Ki t = Khat t ∘ₖ (Π ∘ₖ Li) := by
  have hLink := F.actualEqualRightRegularInteriorWeightedKernel_intertwining (n := n) G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hN t
  have hProj := F.actualEqualRightRegularKernel_project_y (n := n) G R D hNull L hb hρ hNoise
    hc hk q₀ u v huv hN t
  calc
    _ = Π ∘ₖ (Li ∘ₖ Ki t) := Kernel.comp_assoc _ _ _
    _ = (Π ∘ₖ Qw t) ∘ₖ Li := by rw [hLink,Kernel.comp_assoc]
    _ = _ := by rw [hProj,Kernel.comp_assoc]

include q₀ huv hN in
/-- The literal fibre integral inherits the all-time upper killed eigenrelation. -/
theorem actualEqualRightRegularUpperKernel_normalizer_eigen
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y)
    (t : ℝ≥0) (x : Xi) :
    ∫⁻ x', H h x' ∂Ki t x = fellerDoobEigenvalue rate t * H h x := by
  have hProj : Π ∘ₖ Qw t = Khat t ∘ₖ Π :=
    F.actualEqualRightRegularKernel_project_y G R D hNull L hb hρ hNoise hc hk q₀ u v huv hN t
  exact kernelNormalizer_eigen_of_intertwining (Ki t) (Qw t) Li
    (hh.comp measurable_liveYProjection) _ (eigen_comp_projection
      measurable_liveYProjection (Qw t) (Khat t) hProj hh (hEigen t))
    (F.actualEqualRightRegularInteriorWeightedKernel_intertwining G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hN t) x

include q₀ huv hN in
/-- The actual upper Doob transition on strict interior observations. -/
def actualEqualRightRegularUpperDoobKernel (t : ℝ≥0) (rate : ℝ) (h : Y → ℝ≥0∞) : Kernel Xi Xi :=
  letI := F.actualEqualRightRegularUpperKernel_isFinite (n := n) G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hN t
  letI := regularInteriorUpperKernel_isFinite R.isOpen (Kw t)
  hTransform (Ki t) (fellerDoobEigenvalue rate t) (H h)

local notation "Ph" => F.actualEqualRightRegularUpperDoobKernel (n := n) G R D hNull hc hk
  L hb hρ hNoise q₀ u v huv hN

include q₀ huv hN in
theorem actualEqualRightRegularUpperDoobKernel_apply (t : ℝ≥0) (rate : ℝ)
    (h : Y → ℝ≥0∞) (hh : Measurable h) (x : Xi) :
    Ph t rate h x = (Ki t x).withDensity (fun x' =>
      ENNReal.ofReal (Real.exp (-rate*(t:ℝ))) * H h x' / H h x) := by
  let _ := F.actualEqualRightRegularUpperKernel_isFinite (n := n) G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hN t
  let _ := regularInteriorUpperKernel_isFinite R.isOpen (Kw t)
  have hm : Measurable (H h) := measurable_actualEqualRightRegularNormalizer R.isOpen h hh
  simp only [actualEqualRightRegularUpperDoobKernel,hTransform,weightedKernel,fellerDoobEigenvalue_inv]
  exact Kernel.withDensity_apply (Ki t) (measurable_weight hm hm _) x

include q₀ huv hN in
/-- Equation (27) for the actual equal-size right-wall kernels. The
finite positive upper integral is assumed at every strict interior start. -/
theorem actualEqualRightRegularWeightedDoob_intertwining (rate : ℝ)
    (h : Y → ℝ≥0∞) (hh : Measurable h) (hhPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ∞) (t : ℝ≥0) :
    IsMarkovKernel (Λ h) ∧ IsMarkovKernel (Ph t rate h) ∧
      IsMarkovKernel (Qh t (fellerDoobEigenvalue rate t) h) ∧
      Λ h ∘ₖ Ph t rate h = Qh t (fellerDoobEigenvalue rate t) h ∘ₖ Λ h := by
  let _ := F.actualEqualRightRegularUpperKernel_isFinite (n := n)
    G R D hNull hc hk L hb hρ hNoise q₀ u v huv hN t
  let _ := regularInteriorUpperKernel_isFinite R.isOpen (Kw t)
  let _ := F.actualEqualRightRegularSemigroupKernel_isFinite (n := n)
    G R D hNull hc hk L hb hρ hNoise q₀ u v huv hN t
  have hProj : Π ∘ₖ Qw t = Khat t ∘ₖ Π :=
    F.actualEqualRightRegularKernel_project_y G R D hNull L hb hρ hNoise hc hk q₀ u v huv hN t
  exact normalizedLink_hTransform (Ki t) (Qw t) Li
    (hh.comp measurable_liveYProjection) (fun z => hhPosFin (liveYProjection z)) hH
    (fellerDoobEigenvalue_pos_finite rate t)
    (eigen_comp_projection measurable_liveYProjection (Qw t) (Khat t) hProj hh (hEigen t))
    (F.actualEqualRightRegularInteriorWeightedKernel_intertwining G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hN t)

include q₀ huv hN in
/-- The normalized joint link also intertwines the two coordinate Doob kernels. -/
theorem actualEqualRightRegularWeightedYDoob_intertwining (rate : ℝ)
    (h : Y → ℝ≥0∞) (hh : Measurable h) (hhPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ∞) (t : ℝ≥0) :
    let Pd := actualFellerKMDoobKernel G R.dual hNull hc hkhat t (fellerDoobEigenvalue rate t) h
    (Π ∘ₖ Λ h) ∘ₖ Ph t rate h = Pd ∘ₖ (Π ∘ₖ Λ h) := by
  intro Pd
  have hLink := (F.actualEqualRightRegularWeightedDoob_intertwining G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hN rate h hh hhPosFin hEigen hH t).2.2.2
  have hProj : Π ∘ₖ Qh t (fellerDoobEigenvalue rate t) h = Pd ∘ₖ Π :=
    (F.actualEqualRightRegularYDoobKernel_projection G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hN t rate h hh hhPosFin (hEigen t)).2.2
  calc
    _ = Π ∘ₖ (Λ h ∘ₖ Ph t rate h) := Kernel.comp_assoc _ _ _
    _ = (Π ∘ₖ Qh t (fellerDoobEigenvalue rate t) h) ∘ₖ Λ h := by rw [hLink,Kernel.comp_assoc]
    _ = _ := by rw [hProj,Kernel.comp_assoc]

include q₀ huv hN in
theorem actualEqualRightRegularUpperDoobKernel_semigroup (rate : ℝ)
    (h : Y → ℝ≥0∞) (hh : Measurable h)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x : Xi, 0 < H h x ∧ H h x < ∞) :
    Ph 0 rate h = Kernel.id ∧ (∀ t, IsMarkovKernel (Ph t rate h)) ∧
      ∀ s t, Ph (s+t) rate h = Ph t rate h ∘ₖ Ph s rate h := by
  let emb := measurableEmbedding_regularInteriorUpperInclusion (wall := wall) (m := n+1) R.isOpen
  have hSupp (t : ℝ≥0) := F.actualEqualRightRegularUpperKernel_supportsInterior (n := n) G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hN t
  have hZero : Ki 0 = Kernel.id := by
    change kernelOnEmbeddedCarrier emb (Kw 0) = Kernel.id
    rw [F.actualOneWallUpperKernel_zero G R D hNull hc hk L hb hρ hNoise u v]
    exact kernelOnEmbeddedCarrier_id emb
  have hAdd (s t : ℝ≥0) : Ki (s+t) = Ki t ∘ₖ Ki s := by
    change kernelOnEmbeddedCarrier emb (Kw (s+t)) =
      kernelOnEmbeddedCarrier emb (Kw t) ∘ₖ kernelOnEmbeddedCarrier emb (Kw s)
    have hKAdd := F.actualOneWallUpperKernel_add (n := n) G R D hNull hc hk L hb hρ hNoise u v q₀ huv hEnd s t
    rw [hKAdd]
    apply kernelOnEmbeddedCarrier_comp emb _ _ (hSupp s) (hSupp t)
    simpa only [← hKAdd] using hSupp (s+t)
  let _ (t : ℝ≥0) : IsFiniteKernel (Ki t) :=
    letI := F.actualEqualRightRegularUpperKernel_isFinite (n := n)
      G R D hNull hc hk L hb hρ hNoise q₀ u v huv hN t
    regularInteriorUpperKernel_isFinite R.isOpen (Kw t)
  exact hTransform_semigroup Ki (fellerDoobEigenvalue rate)
    (measurable_actualEqualRightRegularNormalizer R.isOpen h hh) hH
    (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
    (fellerDoobEigenvalue_add rate) hZero hAdd
    (F.actualEqualRightRegularUpperKernel_normalizer_eigen G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hN rate h hh hEigen)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
