module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYNormalizedKernel
public import InterlacingDiffusions.Stochastic.InitialProductFiltration

/-! Sample the actual normalized opposite unequal link on the strict
initial fibre and completed product with the original Brownian sample. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1700000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators

namespace InterlacingDiffusions.Stochastic

variable {I : Set ℝ} {n : ℕ}

/-- Remove all X/Y contacts from the actual fixed-upper live fibre. -/
def strictGreaterYInitialSupport (x : interiorStrictChamber I n) : Set (GreaterYInitialLive I n) :=
  {z | z.val.1 = x.val ∧ ∀ i j, z.val.2 i ≠ x.val j}

abbrev StrictGreaterYInitialFibre (x : interiorStrictChamber I n) := ↥(strictGreaterYInitialSupport x)

namespace StrictGreaterYInitialFibre

variable {x : interiorStrictChamber I n}

local notation "Live" => GreaterYInitialLive I n
local notation "Pair" => (Fin n → ℝ) × (Fin (n+1) → ℝ)
local notation "relation" => {z : Pair | greaterYInterlaces z.1 z.2}
local notation "hw" => isClosed_greaterYInterlacing n

theorem measurableSet_support : MeasurableSet (strictGreaterYInitialSupport x) := by
  have hX : Measurable (fun z : Live => z.val.1) := measurable_fst.comp measurable_subtype_coe
  have hY (i : Fin (n+1)) : Measurable (fun z : Live => z.val.2 i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_subtype_coe)
  simp only [strictGreaterYInitialSupport,ofPred_and,ofPred_forall]
  exact (measurableSet_eq_fun hX measurable_const).inter (MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun j => (measurableSet_eq_fun (hY i) measurable_const).compl)

abbrev pair (z : StrictGreaterYInitialFibre x) : GreaterYInitialLive I n := z.val

def lowerState (z : StrictGreaterYInitialFibre x) : Fin (n+1) → ℝ := z.val.val.2

theorem pair_embedding : MeasurableEmbedding (pair : StrictGreaterYInitialFibre x → GreaterYInitialLive I n) :=
  MeasurableEmbedding.subtype_coe measurableSet_support

theorem lowerState_measurable : Measurable (lowerState : StrictGreaterYInitialFibre x → (Fin (n+1) → ℝ)) :=
  measurable_snd.comp (measurable_subtype_coe.comp measurable_subtype_coe)

theorem upper_eq (z : StrictGreaterYInitialFibre x) : z.pair.val.1 = x.val := z.property.1

theorem interlaces (z : StrictGreaterYInitialFibre x) : greaterYInterlaces x.val z.lowerState :=
  z.upper_eq ▸ z.pair.property.1

theorem strictMono (z : StrictGreaterYInitialFibre x) : StrictMono z.lowerState := z.pair.property.2.1

theorem lower_mem_interval (z : StrictGreaterYInitialFibre x) (i : Fin (n+1)) : z.lowerState i ∈ I :=
  z.pair.property.2.2.2 i

theorem strict_rank (z : StrictGreaterYInitialFibre x) :
    StrictMono (Sum.elim x.val z.lowerState ∘ greaterYFlowRankEquiv n) :=
  strictMono_greaterYFlowRankEquiv _ _ (fun i =>
    ⟨lt_of_le_of_ne (z.interlaces i).1 (z.property.2 i.castSucc i),
      lt_of_le_of_ne (z.interlaces i).2 (z.property.2 i.succ i).symm⟩)

variable (hI : IsOpen I) {w : ℝ → ℝ≥0∞}
  (hm : Measurable w) (hf : ∀ z, w z ≠ ⊤)
local notation "L" => physicalWeightedFibreKernel hI hw w

include hm hf in
private theorem ae_weighted_support : ∀ᵐ z ∂L x, z ∈ strictGreaterYInitialSupport x := by
  let μ := (volume : Measure (Fin (n+1) → ℝ)).restrict (physicalLiveYFibre (weak := relation) x)
  have hNoTie : ∀ᵐ y ∂μ, ∀ i j, y i ≠ x.val j := by
    apply ae_restrict_of_ae
    rw [volume_pi]
    exact ae_all_iff.mpr (fun i => ae_all_iff.mpr fun j =>
      Measure.ae_eval_ne (fun _ : Fin (n+1) => (volume : Measure ℝ)) i (x.val j))
  have hMap : ∀ᵐ z ∂(L x).map Subtype.val, z.1 = x.val ∧ ∀ i j, z.2 i ≠ x.val j := by
    rw [map_physicalWeightedFibreKernel hI hw hm hf x]
    have hLift : Measurable (Prod.mk x.val : (Fin (n+1) → ℝ) → Pair) :=
      measurable_const.prodMk measurable_id
    have hY (i : Fin (n+1)) : Measurable (fun z : Pair => z.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have hSet : MeasurableSet {z : Pair | z.1 = x.val ∧ ∀ i j, z.2 i ≠ x.val j} := by
      simp only [ofPred_and,ofPred_forall]
      exact (measurableSet_eq_fun measurable_fst measurable_const).inter (MeasurableSet.iInter fun i =>
        MeasurableSet.iInter fun j => (measurableSet_eq_fun (hY i) measurable_const).compl)
    apply (ae_map_iff hLift.aemeasurable hSet).mpr
    change ∀ᵐ y ∂μ.withDensity (fun y => ∏ i, w (y i)), x.val = x.val ∧ ∀ i j, y i ≠ x.val j
    exact (hNoTie.filter_mono (withDensity_absolutelyContinuous _ _).ae_le).mono fun _ h => ⟨rfl,h⟩
  exact ae_of_ae_map (f := Subtype.val) measurable_subtype_coe.aemeasurable hMap

variable (h : GreaterYInitialLive I n → ℝ≥0∞)

/-- The normalized source row carried by a pointwise strict fibre draw. -/
def measure : Measure (StrictGreaterYInitialFibre x) := by
  letI := physicalWeightedFibreKernel_isSFinite hI hw hf
  exact Measure.comap pair (normalizedLink L h x)

include hm in
theorem map_measure :
    letI := physicalWeightedFibreKernel_isSFinite hI hw hf
    (measure (x := x) hI hf h).map pair = normalizedLink L h x := by
  let _ := physicalWeightedFibreKernel_isSFinite hI hw hf
  change (Measure.comap pair (normalizedLink L h x)).map pair = _
  rw [pair_embedding.map_comap, show range (pair : StrictGreaterYInitialFibre x → _) =
      strictGreaterYInitialSupport x from Subtype.range_coe]
  apply Measure.restrict_eq_self_of_ae_mem
  exact (ae_weighted_support (x := x) hI hm hf).filter_mono
    (normalizedLink_absolutelyContinuous L h x).ae_le

include hm in
theorem isProbabilityMeasure_measure (hh : Measurable h)
    (hH : 0 < kernelNormalizer L h x ∧ kernelNormalizer L h x < ⊤) :
    IsProbabilityMeasure (measure (x := x) hI hf h) := by
  let _ := physicalWeightedFibreKernel_isSFinite hI hw hf
  constructor
  have hTotal := congrArg (fun μ : Measure Live => μ univ) (map_measure (x := x) hI hm hf h)
  change ((measure (x := x) hI hf h).map pair) univ = normalizedLink L h x univ at hTotal
  rw [Measure.map_apply pair_embedding.measurable MeasurableSet.univ,preimage_univ] at hTotal
  rw [hTotal,normalizedLink_apply_set L hh,setLIntegral_univ]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ hh]
  exact ENNReal.mul_inv_cancel hH.1.ne' hH.2.ne

include hm in
theorem product_initial_hasLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    letI := physicalWeightedFibreKernel_isSFinite hI hw hf
    let μ := measure (x := x) hI hf h
    HasLaw (fun p : InitialProductSpace μ P => p.1.pair) (normalizedLink L h x) (μ.prod P).completion := by
  let _ := physicalWeightedFibreKernel_isSFinite hI hw hf
  have hPair : HasLaw (pair : StrictGreaterYInitialFibre x → GreaterYInitialLive I n)
      (normalizedLink L h x) (measure (x := x) hI hf h) :=
    ⟨pair_embedding.measurable.aemeasurable,map_measure hI hm hf h⟩
  exact hPair.fun_comp (initialProductCompleteFiltration_initial_hasLaw _ P)

end StrictGreaterYInitialFibre

open ScalarStartLaw

/-- The exact normalized opposite unequal initial law on a completed
independent product with a probability space carrying the driving noises. -/
theorem greaterYStrictFibre_product_start {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {a b : ℝ → ℝ} {c k : ℝ}
    (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I)
    (h : interiorStrictChamber I (n+2) → ℝ≥0∞) (hh : Measurable h)
    (x : interiorStrictChamber I (n+1))
    (hH : 0 < actualGreaterYNormalizer (c := c) (k := k) R h x ∧
      actualGreaterYNormalizer (c := c) (k := k) R h x < ∞) :
    let hf (z : ℝ) : actualPhysicalDualSpeed I a b c k z ≠ ∞ := actualPhysicalDualSpeed_ne_top z
    let μ := StrictGreaterYInitialFibre.measure (x := x) R.isOpen hf
      (h ∘ (liveYProjection : GreaterYInitialLive I (n+1) → _))
    IsProbabilityMeasure μ ∧ HasLaw (fun p : InitialProductSpace μ P => p.1.pair)
      (actualGreaterYNormalizedLink (c := c) (k := k) R h x) (μ.prod P).completion := by
  intro hf μ
  exact ⟨StrictGreaterYInitialFibre.isProbabilityMeasure_measure R.isOpen
    (measurable_actualPhysicalDualSpeed R hc k) hf (h ∘ liveYProjection) (hh.comp measurable_liveYProjection) hH,
    StrictGreaterYInitialFibre.product_initial_hasLaw R.isOpen
      (measurable_actualPhysicalDualSpeed R hc k) hf (h ∘ liveYProjection) P⟩

end InterlacingDiffusions.Stochastic
