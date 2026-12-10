module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularPairSemigroup
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUpperSemigroup
public import InterlacingDiffusions.Kernel.OneWallRegularNormalizedCarrier
public import InterlacingDiffusions.Kernel.LiveYProjection

/-! Untransformed regular greater-Y kernels on the paper's interior
observation carriers. The underlying physical paths still reflect on
the closed interval; only deterministic observation carriers change. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Matrix Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
  (hlu : l < u) (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c k : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u) (hk : 0 < k)

variable {n : ℕ}
local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "Live" => greaterYTwoRegularLiveState n l u
local notation "O" => rankedInteriorTerminal (greaterYFlowRankEquiv n) I
local notation "d" => F.reverseAbsorbedBlockDensity hlu hNull L hb R G hc hk (greaterYRankStep n)

local notation "Pair" => twoRegularGreaterYBlockLiveSet l u n
local notation "merge" => fun z : Pair => Sum.elim z.val.1 z.val.2

local notation "weak" => {z : (Fin n → ℝ) × (Fin (n+1) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "PairI" => interlacingLiveSet weak I I
local notation "Lower" => interiorStrictChamber J (n+1)
local notation "LowerI" => interiorStrictChamber I (n+1)
local notation "Q" => F.actualGreaterYTwoRegularPairSemigroup (n := n) hlu hNull L hb R G hc hk
local notation "KY" => F.actualTwoRegularUpperKernel (m := n+1) hlu hNull L hb R

/-- Spatially interior observations embed into the unchanged physical pair carrier. -/
def greaterYTwoRegularInteriorPairInclusion (z : PairI) : Pair :=
  ⟨z.val,z.property.1,z.property.2.1,
    (fun i => Ioo_subset_Icc_self (z.property.2.2.1 i)),
    fun j => Ioo_subset_Icc_self (z.property.2.2.2 j)⟩

/-- The autonomous lower observation has only interior coordinates. -/
def greaterYTwoRegularInteriorLowerInclusion (z : LowerI) : Lower :=
  ⟨z.val,z.property.1,fun j => Ioo_subset_Icc_self (z.property.2 j)⟩

local notation "iP" => greaterYTwoRegularInteriorPairInclusion (l := l) (u := u) (n := n)
local notation "iY" => greaterYTwoRegularInteriorLowerInclusion (l := l) (u := u) (n := n)

theorem range_greaterYTwoRegularInteriorPairInclusion :
    range iP = (Subtype.val : Pair → ((Fin n → ℝ) × (Fin (n+1) → ℝ))) ⁻¹' PairI := by
  ext z
  exact ⟨fun ⟨v,hv⟩ => hv ▸ v.property,fun hz => ⟨⟨z.val,hz⟩,rfl⟩⟩

theorem range_greaterYTwoRegularInteriorLowerInclusion :
    range iY = (Subtype.val : Lower → (Fin (n+1) → ℝ)) ⁻¹' LowerI := by
  ext z
  exact ⟨fun ⟨v,hv⟩ => hv ▸ v.property,fun hz => ⟨⟨z.val,hz⟩,rfl⟩⟩

theorem measurableEmbedding_greaterYTwoRegularInteriorPairInclusion : MeasurableEmbedding iP := by
  let cp : Pair → ((Fin n → ℝ) × (Fin (n+1) → ℝ)) := Subtype.val
  have hm : MeasurableSet PairI := interlacingLiveSet_measurableSet
    (isClosed_greaterYInterlacing n) isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed
  have he : MeasurableEmbedding (cp ∘ iP) := MeasurableEmbedding.subtype_coe hm
  refine ⟨he.injective.of_comp,measurable_subtype_coe.subtype_mk,fun A hA => ?_⟩
  have hImage : iP '' A = cp ⁻¹' ((cp ∘ iP) '' A) := by
    ext z
    exact ⟨fun ⟨v,hv,he⟩ => ⟨v,hv,congrArg cp he⟩,
      fun ⟨v,hv,he⟩ => ⟨v,hv,Subtype.val_injective he⟩⟩
  rw [hImage]
  exact measurable_subtype_coe (he.measurableSet_image.mpr hA)

theorem measurableEmbedding_greaterYTwoRegularInteriorLowerInclusion : MeasurableEmbedding iY := by
  let cp : Lower → (Fin (n+1) → ℝ) := Subtype.val
  have he : MeasurableEmbedding (cp ∘ iY) := MeasurableEmbedding.subtype_coe
    (isOpen_interiorStrictChamber (isOpen_Ioo : IsOpen I) (n+1)).measurableSet
  refine ⟨he.injective.of_comp,measurable_subtype_coe.subtype_mk,fun A hA => ?_⟩
  have hImage : iY '' A = cp ⁻¹' ((cp ∘ iY) '' A) := by
    ext z
    exact ⟨fun ⟨v,hv,he⟩ => ⟨v,hv,congrArg cp he⟩,
      fun ⟨v,hv,he⟩ => ⟨v,hv,Subtype.val_injective he⟩⟩
  rw [hImage]
  exact measurable_subtype_coe (he.measurableSet_image.mpr hA)

local notation "hP" => measurableEmbedding_greaterYTwoRegularInteriorPairInclusion (l := l) (u := u) (n := n)
local notation "hY" => measurableEmbedding_greaterYTwoRegularInteriorLowerInclusion (l := l) (u := u) (n := n)

/-- Each actual joint row remains in the interior observation carrier,
with the identity row handled separately at time zero. -/
theorem actualGreaterYTwoRegularPairSemigroup_supportsInterior (t : ℝ≥0) (x : PairI) :
    ∀ᵐ z ∂Q t (iP x), z ∈ range iP := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [F.actualGreaterYTwoRegularPairSemigroup_zero hlu hNull L hb R G hc hk,Kernel.id_apply]
    exact (ae_dirac_iff (hP).measurableSet_range).mpr (mem_range_self x)
  rw [actualGreaterYTwoRegularPairSemigroup,dite_eq_left ht,actualTwoRegularGreaterYBlockKernel]
  have hp := F.actualReverseAbsorbedBlockKernel_ae_terminalInterior hlu hNull L hb R G hc hk
    weak (isClosed_greaterYInterlacing n) (greaterYRankStep n) ⟨t,ht⟩ (iP x) (greaterYFlowRankEquiv n)
  filter_upwards [hp] with z hz
  rw [range_greaterYTwoRegularInteriorPairInclusion]
  refine ⟨z.property.1,z.property.2.1,?_,?_⟩
  · intro i
    simpa only [Function.comp_apply,Equiv.apply_symm_apply,Sum.elim_inl] using
      hz ((greaterYFlowRankEquiv n).symm (.inl i))
  · intro j
    simpa only [Function.comp_apply,Equiv.apply_symm_apply,Sum.elim_inr] using
      hz ((greaterYFlowRankEquiv n).symm (.inr j))

theorem actualGreaterYTwoRegularLowerKernel_supportsInterior (t : ℝ≥0) (x : LowerI) :
    ∀ᵐ z ∂KY t (iY x), z ∈ range iY := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [F.actualTwoRegularUpperKernel_zero hlu hNull L hb R,Kernel.id_apply]
    exact (ae_dirac_iff (hY).measurableSet_range).mpr (mem_range_self x)
  · rw [range_greaterYTwoRegularInteriorLowerInclusion]
    exact F.actualTwoRegularUpperKernel_ae_terminalInterior hlu hNull L hb R ht (iY x)

/-- The untransformed killed pair transition on the paper's interior observation carrier. -/
def actualGreaterYTwoRegularInteriorPairKernel (t : ℝ≥0) : Kernel PairI PairI :=
  kernelOnEmbeddedCarrier hP (Q t)

/-- The untransformed autonomous lower transition on interior observations. -/
def actualGreaterYTwoRegularInteriorLowerKernel (t : ℝ≥0) : Kernel LowerI LowerI :=
  kernelOnEmbeddedCarrier hY (KY t)

local notation "Qi" => F.actualGreaterYTwoRegularInteriorPairKernel (n := n) hlu hNull L hb R G hc hk
local notation "Yi" => F.actualGreaterYTwoRegularInteriorLowerKernel (n := n) hlu hNull L hb R

theorem actualGreaterYTwoRegularInteriorPairKernel_isSFinite (t : ℝ≥0) : IsSFiniteKernel (Qi t) := by
  let _ := F.actualGreaterYTwoRegularPairSemigroup_isSFinite hlu hNull L hb R G hc hk (n := n) t
  unfold actualGreaterYTwoRegularInteriorPairKernel kernelOnEmbeddedCarrier
  infer_instance

@[simp] theorem actualGreaterYTwoRegularInteriorPairKernel_zero : Qi 0 = Kernel.id := by
  rw [actualGreaterYTwoRegularInteriorPairKernel,F.actualGreaterYTwoRegularPairSemigroup_zero hlu hNull L hb R G hc hk,
    kernelOnEmbeddedCarrier_id]

@[simp] theorem actualGreaterYTwoRegularInteriorLowerKernel_zero : Yi 0 = Kernel.id := by
  rw [actualGreaterYTwoRegularInteriorLowerKernel,F.actualTwoRegularUpperKernel_zero hlu hNull L hb R,
    kernelOnEmbeddedCarrier_id]

theorem map_actualGreaterYTwoRegularInteriorPairKernel (t : ℝ≥0) (x : PairI) :
    Measure.map iP (Qi t x) = Q t (iP x) :=
  map_kernelOnEmbeddedCarrier hP (Q t) x
    (F.actualGreaterYTwoRegularPairSemigroup_supportsInterior hlu hNull L hb R G hc hk t x)

theorem map_actualGreaterYTwoRegularInteriorLowerKernel (t : ℝ≥0) (x : LowerI) :
    Measure.map iY (Yi t x) = KY t (iY x) :=
  map_kernelOnEmbeddedCarrier hY (KY t) x
    (F.actualGreaterYTwoRegularLowerKernel_supportsInterior hlu hNull L hb R t x)

theorem deterministic_comp_actualGreaterYTwoRegularInteriorPairKernel (t : ℝ≥0) :
    Kernel.deterministic iP (hP).measurable ∘ₖ Qi t =
      Q t ∘ₖ Kernel.deterministic iP (hP).measurable :=
  deterministic_comp_kernelOnEmbeddedCarrier hP (Q t)
    (F.actualGreaterYTwoRegularPairSemigroup_supportsInterior hlu hNull L hb R G hc hk t)

theorem deterministic_comp_actualGreaterYTwoRegularInteriorLowerKernel (t : ℝ≥0) :
    Kernel.deterministic iY (hY).measurable ∘ₖ Yi t =
      KY t ∘ₖ Kernel.deterministic iY (hY).measurable :=
  deterministic_comp_kernelOnEmbeddedCarrier hY (KY t)
    (F.actualGreaterYTwoRegularLowerKernel_supportsInterior hlu hNull L hb R t)

/-- Exact joint Chapman--Kolmogorov transports from the already checked
closed physical kernel; no endpoint eigenfunction values are involved. -/
theorem actualGreaterYTwoRegularInteriorPairKernel_add_of_closed
    (hAdd : ∀ s t, Q (s+t) = Q t ∘ₖ Q s) (s t : ℝ≥0) : Qi (s+t) = Qi t ∘ₖ Qi s := by
  unfold actualGreaterYTwoRegularInteriorPairKernel
  rw [hAdd]
  apply kernelOnEmbeddedCarrier_comp hP _ _
    (F.actualGreaterYTwoRegularPairSemigroup_supportsInterior hlu hNull L hb R G hc hk s)
    (F.actualGreaterYTwoRegularPairSemigroup_supportsInterior hlu hNull L hb R G hc hk t)
  simpa only [← hAdd s t] using
    F.actualGreaterYTwoRegularPairSemigroup_supportsInterior hlu hNull L hb R G hc hk (s+t)

theorem actualGreaterYTwoRegularInteriorLowerKernel_add (s t : ℝ≥0) : Yi (s+t) = Yi t ∘ₖ Yi s := by
  unfold actualGreaterYTwoRegularInteriorLowerKernel
  have hAdd := F.actualTwoRegularUpperKernel_add (n := n) hlu hNull L hb R s t
  rw [hAdd]
  apply kernelOnEmbeddedCarrier_comp hY _ _
    (F.actualGreaterYTwoRegularLowerKernel_supportsInterior hlu hNull L hb R s)
    (F.actualGreaterYTwoRegularLowerKernel_supportsInterior hlu hNull L hb R t)
  simpa only [← hAdd] using F.actualGreaterYTwoRegularLowerKernel_supportsInterior hlu hNull L hb R (s+t)

theorem actualGreaterYTwoRegularInteriorPairKernel_isFinite_of_closed
    (hMass : ∀ t w, Q t w univ ≤ 1) (t : ℝ≥0) : IsFiniteKernel (Qi t) := by
  let _ : IsFiniteKernel (Q t) := ⟨⟨1,ENNReal.one_lt_top,hMass t⟩⟩
  exact kernelOnEmbeddedCarrier_isFinite hP (Q t)

theorem actualGreaterYTwoRegularInteriorLowerKernel_isFinite (t : ℝ≥0) : IsFiniteKernel (Yi t) := by
  let _ := F.actualTwoRegularUpperKernel_isFinite (n := n) hlu hNull L hb R t
  exact kernelOnEmbeddedCarrier_isFinite hY (KY t)

/-- The actual lower projection transfers to interior observations from
its named closed physical identity, without extending any eigenfunction
to a physical endpoint. -/
theorem actualGreaterYTwoRegularInterior_projection_of_closed
    (hProj : ∀ t, liveYProjectionKernel weak J J ∘ₖ Q t = KY t ∘ₖ liveYProjectionKernel weak J J)
    (t : ℝ≥0) :
    liveYProjectionKernel weak I I ∘ₖ Qi t = Yi t ∘ₖ liveYProjectionKernel weak I I := by
  apply liveYProjectionKernel_comp_eq_of_ambient_map isOpen_Ioo (Qi t) (Yi t)
  intro z
  have hClosed : Measure.map liveYProjection (Q t (iP z)) = KY t (liveYProjection (iP z)) := by
    have h := hProj t
    unfold liveYProjectionKernel at h
    rw [Kernel.deterministic_comp_eq_map,Kernel.comp_deterministic_eq_comap] at h
    have hr := congrArg (fun K => K (iP z)) h
    rw [Kernel.map_apply _ measurable_liveYProjection,Kernel.comap_apply] at hr
    exact hr
  have hm : Measurable (fun w : Pair => w.val.2) := measurable_snd.comp measurable_subtype_coe
  calc
    _ = Measure.map (fun w : Pair => w.val.2) (Measure.map iP (Qi t z)) := by
      rw [Measure.map_map hm (hP).measurable]
      rfl
    _ = Measure.map (fun w : Pair => w.val.2) (Q t (iP z)) := by
      rw [F.map_actualGreaterYTwoRegularInteriorPairKernel hlu hNull L hb R G hc hk]
    _ = Measure.map Subtype.val (Measure.map liveYProjection (Q t (iP z))) := by
      rw [Measure.map_map measurable_subtype_coe measurable_liveYProjection]
      rfl
    _ = Measure.map Subtype.val (KY t (liveYProjection (iP z))) := by rw [hClosed]
    _ = Measure.map Subtype.val (Measure.map iY (Yi t (liveYProjection z))) := by
      rw [F.map_actualGreaterYTwoRegularInteriorLowerKernel hlu hNull L hb R]
      rfl
    _ = _ := by
      rw [Measure.map_map measurable_subtype_coe (hY).measurable]
      rfl

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
