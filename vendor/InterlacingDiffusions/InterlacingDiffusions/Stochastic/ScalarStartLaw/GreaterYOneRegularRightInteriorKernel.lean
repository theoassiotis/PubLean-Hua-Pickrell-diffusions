module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightPairKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightLowerKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightKernelProjection
public import InterlacingDiffusions.Kernel.OneWallRegularNormalizedCarrier
public import InterlacingDiffusions.Kernel.LiveYProjection

/-! The original physical pair can meet the regular endpoint. Positive
deterministic observation times use the interior Borel kernels. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall) (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerLowerN a b I c k q₀.val = ⊤)

variable {n : ℕ}
local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "J" => insert wall I
local notation "weak" => {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "PairI" => interlacingLiveSet weak I I
local notation "Pair" => greaterYOneRegularRightPairState n I wall
local notation "Lower" => interiorStrictChamber J (n+1)
local notation "LowerI" => interiorStrictChamber I (n+1)
local notation "hkd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "Qc" => actualGreaterYOneRegularRightPairKernel (n := n) X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "KYc" => Y.actualOneWallUpperKernel (m := n+1) G R' D' hNull hc hkd L hbd hρ hNoise u v
local notation "κ" => actualGreaterYOneRegularRightAmbientBlockKernel (n := n)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "pack" => greaterYOneRegularRightPackLive (n := n) (I := I) (wall := wall)
local notation "O" => rankedInteriorTerminal (greaterYFlowRankEquiv n) I

/-- Interior observations retain both levels of the physical state. -/
def greaterYOneRegularRightInteriorPairInclusion (z : PairI) : Pair :=
  ⟨z.val,z.property.1,z.property.2.1,
    (fun i => mem_insert_of_mem wall (z.property.2.2.1 i)),
    fun j => mem_insert_of_mem wall (z.property.2.2.2 j)⟩

/-- Lower deterministic observations need no endpoint values for h. -/
def greaterYOneRegularRightInteriorLowerInclusion (z : LowerI) : Lower :=
  ⟨z.val,z.property.1,fun j => mem_insert_of_mem wall (z.property.2 j)⟩

local notation "iP" => greaterYOneRegularRightInteriorPairInclusion (n := n) (I := I) (wall := wall)
local notation "iY" => greaterYOneRegularRightInteriorLowerInclusion (n := n) (I := I) (wall := wall)

theorem range_greaterYOneRegularRightInteriorPairInclusion :
    range iP = (Subtype.val : Pair → ((Fin n → ℝ) × (Fin (n+1) → ℝ))) ⁻¹' PairI := by
  ext z
  exact ⟨fun ⟨v,hv⟩ => hv ▸ v.property,fun hz => ⟨⟨z.val,hz⟩,rfl⟩⟩

theorem range_greaterYOneRegularRightInteriorLowerInclusion :
    range iY = (Subtype.val : Lower → (Fin (n+1) → ℝ)) ⁻¹' LowerI := by
  ext z
  exact ⟨fun ⟨v,hv⟩ => hv ▸ v.property,fun hz => ⟨⟨z.val,hz⟩,rfl⟩⟩

private theorem measurableEmbedding_subtype_inclusion_of_measurable
    {T : Type*} [MeasurableSpace T] {U V : Set T} (hU : MeasurableSet U) (hUV : U ⊆ V) :
    MeasurableEmbedding (Set.inclusion hUV) := by
  let e : V → T := Subtype.val
  have he : MeasurableEmbedding (e ∘ Set.inclusion hUV) := MeasurableEmbedding.subtype_coe hU
  refine ⟨he.injective.of_comp,measurable_subtype_coe.subtype_mk,fun A hA => ?_⟩
  have hImage : Set.inclusion hUV '' A = e ⁻¹' ((e ∘ Set.inclusion hUV) '' A) := by
    ext z
    exact ⟨fun ⟨v,hv,he⟩ => ⟨v,hv,congrArg e he⟩,
      fun ⟨v,hv,he⟩ => ⟨v,hv,Subtype.val_injective he⟩⟩
  rw [hImage]
  exact measurable_subtype_coe (he.measurableSet_image.mpr hA)

theorem measurableEmbedding_greaterYOneRegularRightInteriorPairInclusion (hI : IsOpen I) :
    MeasurableEmbedding iP := by
  have hSub : PairI ⊆ Pair := fun _ hz => ⟨hz.1,hz.2.1,
    (fun i => mem_insert_of_mem wall (hz.2.2.1 i)),fun j => mem_insert_of_mem wall (hz.2.2.2 j)⟩
  exact measurableEmbedding_subtype_inclusion_of_measurable
    (interlacingLiveSet_measurableSet (isClosed_greaterYInterlacing n) hI.isLocallyClosed hI.isLocallyClosed) hSub

theorem measurableEmbedding_greaterYOneRegularRightInteriorLowerInclusion (hI : IsOpen I) :
    MeasurableEmbedding iY := by
  have hSub : LowerI ⊆ Lower := fun _ hx => ⟨hx.1,fun i => mem_insert_of_mem wall (hx.2 i)⟩
  exact measurableEmbedding_subtype_inclusion_of_measurable (isOpen_interiorStrictChamber hI (n+1)).measurableSet hSub

local notation "hP" => measurableEmbedding_greaterYOneRegularRightInteriorPairInclusion (n := n) (wall := wall) R.isOpen
local notation "hY" => measurableEmbedding_greaterYOneRegularRightInteriorLowerInclusion (n := n) (wall := wall) R.isOpen

include D hd q₀ huv hEnd in
theorem actualGreaterYOneRegularRightPairKernel_supportsInterior (t : ℝ≥0) (x : PairI) :
    ∀ᵐ z ∂Qc t (iP x), z ∈ range iP := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [actualGreaterYOneRegularRightPairKernel_zero,Kernel.id_apply]
    exact (ae_dirac_iff (hP).measurableSet_range).mpr (mem_range_self x)
  have hM := (measurableEmbedding_greaterYOneRegularRightPackLive (n := n) (wall := wall) R.isOpen.measurableSet).measurable
  have hO := (isOpen_rankedInteriorTerminal (greaterYFlowRankEquiv n) R.isOpen).measurableSet
  have hA : ∀ᵐ z ∂Measure.map pack (Qc t (iP x)), z ∈ O := by
    rw [map_actualGreaterYOneRegularRightPairKernel X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
      q₀ u v huv hEnd,ae_iff]
    exact actualGreaterYOneRegularRightAmbientBlockKernel_apply_terminalCompl X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd ht (pack (iP x))
  filter_upwards [(ae_map_iff hM.aemeasurable hO).mp hA] with z hz
  rw [range_greaterYOneRegularRightInteriorPairInclusion]
  have hCoords := rankedInteriorTerminal_mem_coordinates (greaterYFlowRankEquiv n) hz
  exact ⟨z.property.1,z.property.2.1,fun i => hCoords (.inl i),fun j => hCoords (.inr j)⟩

include hd q₀ huv hEnd in
theorem actualGreaterYOneRegularRightLowerKernel_supportsInterior (t : ℝ≥0) (x : LowerI) :
    ∀ᵐ z ∂KYc t (iY x), z ∈ range iY := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [Y.actualOneWallUpperKernel_zero G R' D' hNull hc hkd L hbd hρ hNoise u v,Kernel.id_apply]
    exact (ae_dirac_iff (hY).measurableSet_range).mpr (mem_range_self x)
  rw [range_greaterYOneRegularRightInteriorLowerInclusion]
  let hO := (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet
  apply (ae_map_iff measurable_subtype_coe.aemeasurable hO).mp
  rw [Y.map_actualOneWallUpperKernel_pos G R' D' hNull hc hkd L hbd hρ hNoise u v q₀ huv
    (regularAbsorbingRight_dual_opposite_nonregular R R' hd hc hk q₀ hEnd) ht]
  exact (ae_restrict_mem hO).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

/-- The literal pair on the interior observation space. -/
def actualGreaterYOneRegularRightInteriorPairKernel (t : ℝ≥0) : Kernel PairI PairI :=
  kernelOnEmbeddedCarrier hP (Qc t)

/-- The literal killed lower kernel on the interior observation space. -/
def actualGreaterYOneRegularRightInteriorLowerKernel (t : ℝ≥0) : Kernel LowerI LowerI :=
  kernelOnEmbeddedCarrier hY (KYc t)

local notation "Qi" => actualGreaterYOneRegularRightInteriorPairKernel (n := n)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "Yi" => actualGreaterYOneRegularRightInteriorLowerKernel (n := n)
  Y G R R' D' hNull hc hk L hbd hρ hNoise u v

@[simp] theorem actualGreaterYOneRegularRightInteriorPairKernel_zero : Qi 0 = Kernel.id := by
  rw [actualGreaterYOneRegularRightInteriorPairKernel,actualGreaterYOneRegularRightPairKernel_zero,kernelOnEmbeddedCarrier_id]

@[simp] theorem actualGreaterYOneRegularRightInteriorLowerKernel_zero : Yi 0 = Kernel.id := by
  rw [actualGreaterYOneRegularRightInteriorLowerKernel,
    Y.actualOneWallUpperKernel_zero G R' D' hNull hc hkd L hbd hρ hNoise u v,kernelOnEmbeddedCarrier_id]

include D hd q₀ huv hEnd in
theorem map_actualGreaterYOneRegularRightInteriorPairKernel (t : ℝ≥0) (x : PairI) :
    Measure.map iP (Qi t x) = Qc t (iP x) :=
  map_kernelOnEmbeddedCarrier hP (Qc t) x
    (actualGreaterYOneRegularRightPairKernel_supportsInterior X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
      q₀ u v huv hEnd t x)

include hd q₀ huv hEnd in
theorem map_actualGreaterYOneRegularRightInteriorLowerKernel (t : ℝ≥0) (x : LowerI) :
    Measure.map iY (Yi t x) = KYc t (iY x) :=
  map_kernelOnEmbeddedCarrier hY (KYc t) x
    (actualGreaterYOneRegularRightLowerKernel_supportsInterior Y G R R' D' hd hNull hc hk L hbd hρ hNoise
      q₀ u v huv hEnd t x)

include D hd q₀ huv hEnd in
theorem actualGreaterYOneRegularRightInteriorPairKernel_add_of_physical
    (hAdd : ∀ s t, Qc (s+t) = Qc t ∘ₖ Qc s) (s t : ℝ≥0) : Qi (s+t) = Qi t ∘ₖ Qi s := by
  unfold actualGreaterYOneRegularRightInteriorPairKernel
  rw [hAdd]
  let hs := actualGreaterYOneRegularRightPairKernel_supportsInterior (n := n) X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd
  apply kernelOnEmbeddedCarrier_comp hP _ _ (hs s) (hs t)
  simpa only [← hAdd s t] using hs (s+t)

include hd q₀ huv hEnd in
theorem actualGreaterYOneRegularRightInteriorLowerKernel_add (s t : ℝ≥0) : Yi (s+t) = Yi t ∘ₖ Yi s := by
  unfold actualGreaterYOneRegularRightInteriorLowerKernel
  have hOpp := regularAbsorbingRight_dual_opposite_nonregular R R' hd hc hk q₀ hEnd
  have hAdd := Y.actualOneWallUpperKernel_add (n := n) G R' D' hNull hc hkd L hbd hρ hNoise u v q₀ huv hOpp s t
  rw [hAdd]
  let hs := actualGreaterYOneRegularRightLowerKernel_supportsInterior (n := n) Y G R R' D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd
  apply kernelOnEmbeddedCarrier_comp hY _ _ (hs s) (hs t)
  simpa only [← hAdd] using hs (s+t)

include D hd q₀ huv hEnd in
theorem actualGreaterYOneRegularRightInteriorPairKernel_isFinite (t : ℝ≥0) : IsFiniteKernel (Qi t) := by
  have hMass (z : Pair) : Qc t z univ ≤ 1 := by
    rcases eq_zero_or_pos t with rfl | ht
    · rw [actualGreaterYOneRegularRightPairKernel_zero,Kernel.id_apply,Measure.dirac_apply_of_mem (mem_univ _)]
    have h := congrArg (fun μ : Measure (Idx → ℝ) => μ univ)
      (map_actualGreaterYOneRegularRightPairKernel X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd t z)
    rw [Measure.map_apply (measurableEmbedding_greaterYOneRegularRightPackLive
      (n := n) (wall := wall) R.isOpen.measurableSet).measurable MeasurableSet.univ,preimage_univ] at h
    rw [h]
    have hw : pack z ∈ greaterYOneRegularRightLiveState n I wall := by
      rw [← range_greaterYOneRegularRightPackLive]
      exact mem_range_self z
    exact actualGreaterYOneRegularRightAmbientBlockKernel_mass_le_one X Y G R R' D D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd ht hw
  let _ : IsFiniteKernel (Qc t) := ⟨⟨1,ENNReal.one_lt_top,hMass⟩⟩
  exact kernelOnEmbeddedCarrier_isFinite hP (Qc t)

include hd q₀ huv hEnd in
theorem actualGreaterYOneRegularRightInteriorLowerKernel_isFinite (t : ℝ≥0) : IsFiniteKernel (Yi t) := by
  have hMass (z : Lower) : KYc t z univ ≤ 1 := by
    rcases eq_zero_or_pos t with rfl | ht
    · rw [Y.actualOneWallUpperKernel_zero G R' D' hNull hc hkd L hbd hρ hNoise u v,
        Kernel.id_apply,Measure.dirac_apply_of_mem (mem_univ _)]
    exact (Y.actualOneWallUpperKernel_properties G R' D' hNull hc hkd L hbd hρ hNoise u v q₀ huv
      (regularAbsorbingRight_dual_opposite_nonregular R R' hd hc hk q₀ hEnd) ht z).2
  let _ : IsFiniteKernel (KYc t) := ⟨⟨1,ENNReal.one_lt_top,hMass⟩⟩
  exact kernelOnEmbeddedCarrier_isFinite hY (KYc t)

include D hd q₀ huv hEnd in
/-- The lower marginal identity on the interior observation spaces. The
physical lower trajectories still reflect at the regular endpoint. -/
theorem actualGreaterYOneRegularRightInteriorPairKernel_project_y (t : ℝ≥0) :
    liveYProjectionKernel weak I I ∘ₖ Qi t = Yi t ∘ₖ liveYProjectionKernel weak I I := by
  apply liveYProjectionKernel_comp_eq_of_ambient_map R.isOpen (Qi t) (Yi t)
  intro w
  rcases eq_zero_or_pos t with rfl | ht
  · have hp : Measurable (fun z : PairI => z.val.2) := measurable_snd.comp measurable_subtype_coe
    rw [actualGreaterYOneRegularRightInteriorPairKernel_zero,actualGreaterYOneRegularRightInteriorLowerKernel_zero,
      Kernel.id_apply,Kernel.id_apply,Measure.map_dirac' hp,Measure.map_dirac' measurable_subtype_coe]
    rfl
  let p (z : Pair) := z.val.2
  let py (z : Idx → ℝ) (i : Fin (n+1)) := z (.inr i)
  have hp : Measurable p := measurable_snd.comp measurable_subtype_coe
  have hpy : Measurable py := measurable_pi_iff.mpr fun i => measurable_pi_apply (Sum.inr i : Idx)
  have hPack := (measurableEmbedding_greaterYOneRegularRightPackLive (n := n) (wall := wall)
    R.isOpen.measurableSet).measurable
  have hw : pack (iP w) ∈ greaterYOneRegularRightLiveState n I wall := by
    rw [← range_greaterYOneRegularRightPackLive]
    exact mem_range_self _
  change Measure.map (p ∘ iP) (Qi t w) =
    Measure.map (Subtype.val ∘ iY) (Yi t (liveYProjection w))
  rw [← Measure.map_map hp (hP).measurable,← Measure.map_map measurable_subtype_coe (hY).measurable,
    map_actualGreaterYOneRegularRightInteriorPairKernel X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
      q₀ u v huv hEnd,
    map_actualGreaterYOneRegularRightInteriorLowerKernel Y G R R' D' hd hNull hc hk L hbd hρ hNoise
      q₀ u v huv hEnd]
  change Measure.map (py ∘ pack) (Qc t (iP w)) = _
  rw [← Measure.map_map hpy hPack,
    map_actualGreaterYOneRegularRightPairKernel X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
      q₀ u v huv hEnd,
    map_lower_actualGreaterYOneRegularRightAmbientBlockKernel X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
      q₀ u v huv hEnd ht hw]
  rfl

end InterlacingDiffusions.Stochastic.ScalarStartLaw
