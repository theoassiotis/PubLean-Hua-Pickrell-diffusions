module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularRightWeighted
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerYDoob
public import InterlacingDiffusions.Kernel.OneWallRegularNormalizedCarrier

/-! Normalized equal-size right-wall kernels. The finite-positive upper
normalizer is required on strict interior initial states. The joint
Doob transform has the full live carrier with its reflecting wall. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

section Links

variable {I : Set ℝ} {wall : ℝ} {a b : ℝ → ℝ} {c k : ℝ} {n : ℕ}
local notation "Xi" => interiorStrictChamber I (n+1)
local notation "Xw" => interiorStrictChamber (insert wall I) (n+1)
local notation "Y" => interiorStrictChamber I (n+1)
local notation "Pair" => (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)
local notation "weakₙ" => {z : Pair | equalInterlaces z.1 z.2}
local notation "S" => interlacingLiveSet weakₙ (insert wall I) I
local notation "w" => actualPhysicalDualSpeed I a b c k

/-- The literal speed-weighted link from strict interior upper starts into
the full one-wall live joint carrier. -/
def actualEqualRightRegularInteriorWeightedFibreKernel (hI : IsOpen I) : Kernel Xi S :=
  (regularWeightedFibreKernel hI (hI.measurableSet.insert wall)
    (isClosed_equalInterlacing (n+1)) w).comap
    regularInteriorUpperInclusion measurable_regularInteriorUpperInclusion

local notation "Li" => actualEqualRightRegularInteriorWeightedFibreKernel
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n)

instance actualEqualRightRegularInteriorWeightedFibreKernel_isSFinite (hI : IsOpen I) :
    IsSFiniteKernel (Li hI) := by
  unfold actualEqualRightRegularInteriorWeightedFibreKernel
  let := regularWeightedFibreKernel_isSFinite hI (hI.measurableSet.insert wall)
    (isClosed_equalInterlacing (n+1))
    (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k))
  infer_instance

/-- The actual upper integral of the lifted lower eigenfunction. -/
def actualEqualRightRegularNormalizer (hI : IsOpen I) (h : Y → ℝ≥0∞) : Xi → ℝ≥0∞ :=
  kernelNormalizer (Li hI) (h ∘ liveYProjection)

local notation "H" => actualEqualRightRegularNormalizer
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n)

/-- Normalize the actual source link by the actual upper integral. -/
def actualEqualRightRegularNormalizedLink (hI : IsOpen I) (h : Y → ℝ≥0∞) : Kernel Xi S :=
  normalizedLink (Li hI) (h ∘ liveYProjection)

local notation "Λ" => actualEqualRightRegularNormalizedLink
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n)

theorem measurable_actualEqualRightRegularNormalizer (hI : IsOpen I) (h : Y → ℝ≥0∞)
    (hh : Measurable h) : Measurable (H hI h) :=
  measurable_kernelNormalizer _ (hh.comp measurable_liveYProjection)

theorem actualEqualRightRegularNormalizedLink_isMarkov (hI : IsOpen I) (h : Y → ℝ≥0∞)
    (hh : Measurable h) (hH : ∀ x, 0 < H hI h x ∧ H hI h x < ∞) :
    IsMarkovKernel (Λ hI h) :=
  isMarkovKernel_normalizedLink _ (hh.comp measurable_liveYProjection) hH

/-- The weighted initial law preserves its upper start exactly, after
embedding the joint observation in the ambient pair. -/
theorem ae_actualEqualRightRegularInteriorWeightedFibreKernel_upper
    (hI : IsOpen I) (hm : Measurable w) (x : Xi) :
    ∀ᵐ z ∂Li hI x, z.val.1 = x.val := by
  let W := regularWeightedFibreKernel hI (hI.measurableSet.insert wall)
    (isClosed_equalInterlacing (n+1)) w
  let xx : Xw := regularInteriorUpperInclusion x
  have hMap : ∀ᵐ z ∂Measure.map (Subtype.val : S → Pair) (Li hI x), z.1 = x.val := by
    change ∀ᵐ z ∂Measure.map (Subtype.val : S → Pair) (W xx), z.1 = x.val
    rw [map_regularWeightedFibreKernel hI (hI.measurableSet.insert wall)
      (isClosed_equalInterlacing (n+1)) hm
      (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)) xx]
    have hLift : Measurable (Prod.mk xx.val : (Fin (n+1) → ℝ) → Pair) :=
      measurable_const.prodMk measurable_id
    have hEvent : MeasurableSet {z : Pair | z.1 = x.val} :=
      measurableSet_eq_fun measurable_fst measurable_const
    exact (ae_map_iff hLift.aemeasurable (p := fun z => z.1 = x.val) hEvent).mpr
      (ae_of_all _ (fun _ => rfl))
  exact ae_of_ae_map (f := Subtype.val) measurable_subtype_coe.aemeasurable hMap

theorem ae_actualEqualRightRegularNormalizedLink_upper (hI : IsOpen I)
    (hm : Measurable w) (h : Y → ℝ≥0∞) (hh : Measurable h) (x : Xi) :
    ∀ᵐ z ∂Λ hI h x, z.val.1 = x.val := by
  unfold actualEqualRightRegularNormalizedLink
  rw [normalizedLink_apply _ (hh.comp measurable_liveYProjection)]
  exact (ae_actualEqualRightRegularInteriorWeightedFibreKernel_upper hI hm x).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

theorem ae_actualEqualRightRegularNormalizedLink_projection (hI : IsOpen I)
    (hm : Measurable w) (h : Y → ℝ≥0∞) (hh : Measurable h) (x₀ x : Xi) :
    ∀ᵐ z ∂Λ hI h x, interiorUpperObservationFst x₀ z = x := by
  filter_upwards [ae_actualEqualRightRegularNormalizedLink_upper hI hm h hh x] with z hz
  apply Subtype.ext
  exact (interiorUpperObservationFst_eq_of_mem x₀ z (hz ▸ x.property)).trans hz

end Links

end InterlacingDiffusions.Stochastic.ScalarStartLaw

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
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c k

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

include R hc in
/-- The normalizer in the source is literally the integral over the
initial interlacing box of the lower weight times the dual-speed product. -/
theorem actualEqualRightRegularNormalizer_eq_lintegral
    (h : Y → ℝ≥0∞) (hh : Measurable h) :
    ∃ hbar : (Fin (n+1) → ℝ) → ℝ≥0∞, Measurable hbar ∧
      (∀ y : Y, hbar y.val = h y) ∧
      ∀ x : Xi, H h x =
        ∫⁻ y in equalInitialFibre I x.val, (∏ i, w (y i)) * hbar y := by
  let e : MeasurableEmbedding (Subtype.val : Y → (Fin (n+1) → ℝ)) :=
    MeasurableEmbedding.subtype_coe (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet
  obtain ⟨hbar,hbarM,hbarH⟩ := e.exists_measurable_extend hh (fun _ => ⟨0⟩)
  refine ⟨hbar,hbarM,fun y => congrFun hbarH y,?_⟩
  intro x
  let xx : Xw := regularInteriorUpperInclusion x
  let ν := (volume : Measure (Fin (n+1) → ℝ)).restrict (regularLiveYFibre (I := I)
    (weak := weakₙ) xx)
  let lift : (Fin (n+1) → ℝ) → Pair := Prod.mk xx.val
  have hLift : Measurable lift := measurable_const.prodMk measurable_id
  have hwM := measurable_actualPhysicalDualSpeed R hc k
  have hwY : Measurable (fun y : Fin (n+1) → ℝ => ∏ i, w (y i)) :=
    Finset.measurable_fun_prod _ (fun i _ => hwM.comp (measurable_pi_apply i))
  have hg (z : S) : h (liveYProjection z) = hbar z.val.2 := (congrFun hbarH (liveYProjection z)).symm
  calc
    H h x = ∫⁻ z : S, hbar z.val.2 ∂Lw xx := by
      unfold actualEqualRightRegularNormalizer kernelNormalizer
      change (∫⁻ z : S, h (liveYProjection z) ∂Lw xx) = _
      exact lintegral_congr hg
    _ = ∫⁻ z : Pair, hbar z.2 ∂Measure.map Subtype.val (Lw xx) :=
      (lintegral_map (hbarM.comp measurable_snd) measurable_subtype_coe).symm
    _ = ∫⁻ y, hbar y ∂ν.withDensity (fun y => ∏ i, w (y i)) := by
      rw [map_regularWeightedFibreKernel R.isOpen hJ hw hwM
        (actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)) xx]
      change (∫⁻ z : Pair, hbar z.2 ∂Measure.map lift (ν.withDensity (fun y => ∏ i, w (y i)))) = _
      have hm : Measurable (fun z : Pair => hbar z.2) := hbarM.comp measurable_snd
      exact lintegral_map hm hLift
    _ = _ := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hwY hbarM]
      have hf : ν = volume.restrict (equalInitialFibre I x.val) :=
        restrict_regularLiveYFibre_equal_eq xx
      rw [hf]
      rfl

include q₀ huv hN in
/-- The all-time half-closed block kernel has subprobability rows. -/
theorem actualEqualRightRegularSemigroupKernel_isFinite (t : ℝ≥0) :
    IsFiniteKernel (Qw t) := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [OneWallRegularTwoLevelStage.actualEqualRightRegularSemigroupKernel_zero]
    infer_instance
  rw [OneWallRegularTwoLevelStage.actualEqualRightRegularSemigroupKernel_pos
    F G R D hNull hc hk L hb hρ hNoise u v t ht]
  exact F.actualEqualRightRegularBlockKernel_isFinite G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hN ⟨t,ht⟩

include q₀ huv hN in
/-- The Doob transform of the original one-wall block weights only the
lower coordinate, on the original half-closed joint carrier. -/
def actualEqualRightRegularYDoobKernel (t : ℝ≥0) (η : ℝ≥0∞) (h : Y → ℝ≥0∞) :
    Kernel S S :=
  letI := F.actualEqualRightRegularSemigroupKernel_isFinite (n := n) G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hN t
  hTransform (Qw t) η (h ∘ liveYProjection)

local notation "Qh" => F.actualEqualRightRegularYDoobKernel (n := n) G R D hNull hc hk
  L hb hρ hNoise q₀ u v huv hN

include q₀ huv hN in
/-- The row of the actual transform has the literal source
factor exp(-λt) h(y') / h(y). -/
theorem actualEqualRightRegularYDoobKernel_apply (t : ℝ≥0) (rate : ℝ)
    (h : Y → ℝ≥0∞) (hh : Measurable h) (z : S) :
    Qh t (fellerDoobEigenvalue rate t) h z =
      (Qw t z).withDensity (fun z' =>
        ENNReal.ofReal (Real.exp (-rate*(t:ℝ))) * h (liveYProjection z') / h (liveYProjection z)) := by
  let _ := F.actualEqualRightRegularSemigroupKernel_isFinite (n := n) G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hN t
  simp only [actualEqualRightRegularYDoobKernel,hTransform,weightedKernel,fellerDoobEigenvalue_inv]
  exact Kernel.withDensity_apply (Qw t)
    (measurable_weight (hh.comp measurable_liveYProjection) (hh.comp measurable_liveYProjection) _) z

include q₀ huv hN in
/-- Positive-time reference rows give full mass to the strict interior
upper observation carrier. -/
theorem actualEqualRightRegularSemigroupKernel_ae_upper_strictInterior
    {t : ℝ≥0} (ht : 0 < t) (z : S) :
    ∀ᵐ z' ∂Qw t z, z'.val.1 ∈ (Xi : Set (Fin (n+1) → ℝ)) := by
  suffices hMap : ∀ᵐ y ∂Measure.map (Subtype.val : S → Pair) (Qw t z),
      y.1 ∈ (Xi : Set (Fin (n+1) → ℝ)) from
    ae_of_ae_map (f := Subtype.val) measurable_subtype_coe.aemeasurable hMap
  rw [OneWallRegularTwoLevelStage.actualEqualRightRegularSemigroupKernel_pos
    F G R D hNull hc hk L hb hρ hNoise u v t ht,
    F.map_actualEqualRightRegularBlockKernel_apply G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hN ⟨t,ht⟩ z]
  apply (ae_terminalInterlacingVolume_strictUpper R.isOpen hw ?_).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le
  intro z hz
  exact Fin.monotone_iff_le_succ.mpr (fun i => (hz.2 i.castSucc i.succ rfl).trans (hz.1 i.succ))

include q₀ huv hN in
/-- Strict interior upper observation persists at positive deterministic
times after the lower Doob transform. -/
theorem actualEqualRightRegularYDoobKernel_ae_upper_strictInterior {t : ℝ≥0} (ht : 0 < t)
    (rate : ℝ) (h : Y → ℝ≥0∞) (hh : Measurable h) (z : S) :
    ∀ᵐ z' ∂Qh t (fellerDoobEigenvalue rate t) h z, z'.val.1 ∈ (Xi : Set (Fin (n+1) → ℝ)) := by
  rw [F.actualEqualRightRegularYDoobKernel_apply G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hN t rate h hh]
  exact (F.actualEqualRightRegularSemigroupKernel_ae_upper_strictInterior G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hN ht z).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

include q₀ huv hN in
/-- The lower Doob semigroup and the actual joint Doob kernel intertwine
using the original lower observation. -/
theorem actualEqualRightRegularYDoobKernel_projection (t : ℝ≥0) (rate : ℝ)
    (h : Y → ℝ≥0∞) (hh : Measurable h) (hhPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y) :
    let Pdual := actualFellerKMDoobKernel G R.dual hNull hc hkhat t (fellerDoobEigenvalue rate t) h
    IsMarkovKernel (Qh t (fellerDoobEigenvalue rate t) h) ∧
      IsMarkovKernel Pdual ∧ Π ∘ₖ Qh t (fellerDoobEigenvalue rate t) h = Pdual ∘ₖ Π := by
  let _ := F.actualEqualRightRegularSemigroupKernel_isFinite (n := n) G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hN t
  let _ := actualFellerKMKernel_isFinite (n := n+1) G R.dual hNull hc hkhat t
  exact projected_hTransform measurable_liveYProjection (Qw t) (Khat t)
    (F.actualEqualRightRegularKernel_project_y G R D hNull L hb hρ hNoise hc hk q₀ u v huv hN t) hh hhPosFin (fellerDoobEigenvalue_pos_finite rate t) hEigen

include q₀ huv hN in
/-- The actual joint Doob transitions form a Markov semigroup on
the full half-closed joint carrier. -/
theorem actualEqualRightRegularYDoobKernel_semigroup (rate : ℝ)
    (h : Y → ℝ≥0∞) (hh : Measurable h) (hhPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Khat t y = fellerDoobEigenvalue rate t * h y) :
    let T (t : ℝ≥0) := Qh t (fellerDoobEigenvalue rate t) h
    T 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (T t)) ∧ ∀ s t, T (s+t) = T t ∘ₖ T s := by
  let _ (t : ℝ≥0) := F.actualEqualRightRegularSemigroupKernel_isFinite (n := n) G R D hNull hc hk
    L hb hρ hNoise q₀ u v huv hN t
  exact hTransform_semigroup Qw (fellerDoobEigenvalue rate) (hh.comp measurable_liveYProjection)
    (fun z => hhPosFin (liveYProjection z)) (fellerDoobEigenvalue_pos_finite rate)
    (fellerDoobEigenvalue_zero rate) (fellerDoobEigenvalue_add rate)
    (OneWallRegularTwoLevelStage.actualEqualRightRegularSemigroupKernel_zero
      F G R D hNull hc hk L hb hρ hNoise u v)
    (OneWallRegularTwoLevelStage.actualEqualRightRegularSemigroupKernel_add
      F G R D hNull hc hk L hb hρ hNoise q₀ u v huv hN)
    (fun t => eigen_comp_projection measurable_liveYProjection (Qw t) (Khat t)
      (F.actualEqualRightRegularKernel_project_y G R D hNull L hb hρ hNoise hc hk q₀ u v huv hN t) hh (hEigen t))

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
