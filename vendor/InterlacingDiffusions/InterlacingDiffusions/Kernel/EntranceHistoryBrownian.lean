module

public import InterlacingDiffusions.Kernel.EntranceHistoryNatural
public import InterlacingDiffusions.Kernel.EntranceHistoryInput
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonArrayKernels
public import InterlacingDiffusions.Analysis.BrownianEntranceConsistency
import Mathlib.Tactic

/-! The supplied-process law conclusion of printed Proposition3.3: the actual
whole-line Brownian pair Doob family, its genuine normalized lifted link and
the actual Gaussian Dyson entrance measure. No entrance path or zero-time
regulator construction is asserted. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis InterlacingDiffusions.Multilevel
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open ContinuousPathHorizon

attribute [local instance] gaussianSequenceMeasure_probability completion_probability

variable (n : ℕ)
local notation "D" => brownianGTAdjacentData n
local notation "S" => UnequalInitialLive (univ : Set ℝ) (n+1)
local notation "A" => GTInteriorRow (univ : Set ℝ) (n+1)
local notation "w" => actualPhysicalDualSpeed (univ : Set ℝ) fullLineBrownianA fullLineBrownianB 0 1
local notation "speedFinite" => actualPhysicalDualSpeed_ne_top (I := univ) (a := fullLineBrownianA) (b := fullLineBrownianB) (c := 0) (k := 1)
local notation "L" => physicalWeightedFibreKernel fullLineBrownianR.isOpen (isClosed_unequalInterlacing (n+1)) w
local notation "h" => fullLineBrownianWeight (n+1)

/-- The actual normalized Brownian link on the full live pair, retaining the
upper coordinate and its literal lower-row Brownian Gibbs distribution. -/
def brownianEntranceJointLink : Kernel A S := by
  let := physicalWeightedFibreKernel_isSFinite fullLineBrownianR.isOpen (isClosed_unequalInterlacing (n+1)) speedFinite
  exact normalizedLink L (h ∘ liveYProjection)

instance brownianEntranceJointLink_markov : IsMarkovKernel (brownianEntranceJointLink n) := by
  let := physicalWeightedFibreKernel_isSFinite fullLineBrownianR.isOpen (isClosed_unequalInterlacing (n+1)) speedFinite
  exact isMarkovKernel_normalizedLink L ((measurable_fullLineBrownianWeight (n+1)).comp measurable_liveYProjection)
    (brownianGTAdjacentData n).upper_normalizer_pos_fin

/-- The actual normalized link's lower marginal is the recognized Brownian
Gibbs link in the physical strict-row carrier. -/
lemma brownianEntranceJointLink_lower :
    (brownianEntranceJointLink n).map (liveYProjection : S → GTInteriorRow (univ : Set ℝ) n) = brownianGTLink n := rfl

lemma brownianEntranceJointLink_support (x : A) :
    ∀ᵐ z ∂brownianEntranceJointLink n x, physicalUpperProjection (brownianGTPoint (n+1)) z = x := by
  exact ae_normalizedPhysicalWeightedFibreKernel_projection fullLineBrownianR.isOpen
    (isClosed_unequalInterlacing (n+1)) (measurable_actualPhysicalDualSpeed fullLineBrownianR (mem_univ 0) 1)
    speedFinite ((measurable_fullLineBrownianWeight (n+1)).comp measurable_liveYProjection) (brownianGTPoint (n+1)) x

/-- The genuine actual Brownian block Doob transition family, with all
nonregular endpoint and all-time killed eigenrelation obligations discharged. -/
def brownianEntranceJointTransitions : MarkovTransitionFamily S :=
  actualNonregularJointDoobTransitionFamily (brownianGTAdjacentData n).primal (brownianGTAdjacentData n).dual fullLineBrownianR (brownianGTAdjacentData n).null_complete
    (mem_univ 0) one_pos 0 h (mem_univ 0) fullLineBrownian_lowerSigma fullLineBrownian_upperSigma
    0 0 (LipschitzWith.const (0 : ℝ)).lipschitzOnWith scalarLinearYWModulus
    (by intros; simp [brownianGTRegularity,fullLineBrownianA]) (measurable_fullLineBrownianWeight (n+1))
    (fullLineBrownianWeight_pos_fin (n+1)) (brownianGTAdjacentData n).lower_eigen

/-- The actual lifted link intertwines the recognized Gaussian Dyson upper
family and the actual Brownian pair family. -/
lemma brownianEntranceJoint_intertwining (s t : ℝ≥0) (hst : s ≤ t) :
    brownianEntranceJointLink n ∘ₖ (brownianGTTransitions (n+1)).kernel s t =
      (brownianEntranceJointTransitions n).kernel s t ∘ₖ brownianEntranceJointLink n := by
  rw [(brownianGTAdjacentData n).upper_kernel s t hst]
  exact (actualFellerUnequalWeightedDoob_intertwining (brownianGTAdjacentData n).primal (brownianGTAdjacentData n).dual fullLineBrownianR (brownianGTAdjacentData n).null_complete
    (mem_univ 0) one_pos (mem_univ 0) fullLineBrownian_lowerSigma fullLineBrownian_upperSigma
    (t-s) 0 h (measurable_fullLineBrownianWeight (n+1)) (fullLineBrownianWeight_pos_fin (n+1))
    ((brownianGTAdjacentData n).lower_eigen (t-s)) (brownianGTAdjacentData n).upper_normalizer_pos_fin).2.2.2

/-- The actual centered Brownian entrance measure, transported to the strict
physical upper-row carrier. The unused value at time zero is zero measure. -/
def brownianEntranceUpperMeasure (t : ℝ≥0) : Measure A :=
  if ht : 0 < t then (brownianEntranceMeasure (n+2) ⟨t,ht⟩).map
    (fullLineBrownianChamberEquiv (n+2)).symm else 0

lemma brownianEntranceUpperMeasure_positive (t : ℝ≥0) (ht : 0 < t) :
    IsProbabilityMeasure (brownianEntranceUpperMeasure n t) := by
  rw [brownianEntranceUpperMeasure,dite_eq_left ht]
  exact (Measure.isProbabilityMeasure_map_iff
    (fullLineBrownianChamberEquiv (n+2)).symm.measurable.aemeasurable).mpr inferInstance

lemma brownianEntranceUpperMeasure_gaussian (t : ℝ≥0) (ht : 0 < t) :
    (brownianEntranceUpperMeasure n t).map (fullLineBrownianChamberEquiv (n+2)) =
      brownianEntranceMeasure (n+2) ⟨t,ht⟩ := by
  rw [brownianEntranceUpperMeasure,dite_eq_left ht,Measure.map_map
    (fullLineBrownianChamberEquiv (n+2)).measurable (fullLineBrownianChamberEquiv (n+2)).symm.measurable]
  simp

lemma brownianEntranceUpperMeasure_physical (t : ℝ≥0) (ht : 0 < t) :
    (brownianEntranceUpperMeasure n t).map (Subtype.val : A → Fin (n+2) → ℝ) =
      (brownianEntranceMeasure (n+2) ⟨t,ht⟩).map (Subtype.val : StrictY (n+2) → Fin (n+2) → ℝ) := by
  rw [brownianEntranceUpperMeasure,dite_eq_left ht,Measure.map_map measurable_subtype_coe
    (fullLineBrownianChamberEquiv (n+2)).symm.measurable]
  rfl

/-- Actual consistency of the Brownian upper entrance measures with the
recognized Gaussian Dyson transition family. -/
lemma brownianEntranceUpperMeasure_consistency (s t : ℝ≥0) (hs : 0 < s) (hst : s ≤ t) :
    (brownianGTTransitions (n+1)).kernel s t ∘ₘ brownianEntranceUpperMeasure n s =
      brownianEntranceUpperMeasure n t := by
  let e := fullLineBrownianChamberEquiv (n+2)
  apply e.measurableEmbedding.map_injective
  have hK : ((brownianGTTransitions (n+1)).kernel s t).map e =
      (gaussianDyson (n+2) (t-s)).comap e e.measurable := by
    ext x V hV
    rw [Kernel.map_apply _ e.measurable,Kernel.comap_apply]
    exact congrArg (fun η : Measure (StrictY (n+2)) => η V) (brownianGTTransitions_kernel (n+1) s t x)
  rw [Measure.map_comp _ _ e.measurable,hK,← Kernel.comp_deterministic_eq_comap,
    ← Measure.comp_assoc,Measure.deterministic_comp_eq_map,
    brownianEntranceUpperMeasure_gaussian n s hs,brownianEntranceUpperMeasure_gaussian n t (hs.trans_le hst)]
  have he : positiveBrownianTimeAdd (t-s) ⟨s,hs⟩ = ⟨t,hs.trans_le hst⟩ :=
    Subtype.ext (add_tsub_cancel_of_le hst)
  exact (brownianEntranceMeasure_consistency (n+2) ⟨s,hs⟩ (t-s)).trans (congrArg _ he)

lemma integral_brownianGTTransitions_physical (s t : ℝ≥0) (x : A)
    (f : (Fin (n+2) → ℝ) → ℝ) (hfun : Measurable f) :
    (∫ a : A, f a.val ∂(brownianGTTransitions (n+1)).kernel s t x) =
      ∫ a : StrictY (n+2), f a.val ∂gaussianDyson (n+2) (t-s) (fullLineBrownianChamberEquiv (n+2) x) := by
  rw [← brownianGTTransitions_kernel (n+1) s t x]
  exact (integral_map (fullLineBrownianChamberEquiv (n+2)).measurable.aemeasurable
    (hfun.comp measurable_subtype_coe).aestronglyMeasurable).symm

/-- The actual linked entrance marginal itself discharges the positive-time
strict upper readout, even if the joint carrier contains weak upper faces. -/
lemma brownianEntrance_actual_upper
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : ℝ≥0 → Ω → S) (hZ : ∀ t, Measurable (Z t))
    (hFDD : HasEntranceFiniteDimensionalLaws μ Z
      (fun e => brownianEntranceJointLink n ∘ₘ brownianEntranceUpperMeasure n e) (brownianEntranceJointTransitions n))
    (t : ℝ≥0) (ht : 0 < t) :
    (fun ω => (physicalUpperProjection (brownianGTPoint (n+1)) (Z t ω)).val) =ᵐ[μ]
      fun ω => (Z t ω).val.1 := by
  let := brownianEntranceUpperMeasure_positive n t ht
  let p : S → Prop := fun z => (physicalUpperProjection (brownianGTPoint (n+1)) z).val = z.val.1
  have hm : MeasurableSet {z | p z} := measurableSet_eq_fun
    (measurable_subtype_coe.comp (measurable_physicalUpperProjection fullLineBrownianR.isOpen (brownianGTPoint (n+1))))
    (measurable_fst.comp measurable_subtype_coe)
  have hker (x : A) : ∀ᵐ z ∂brownianEntranceJointLink n x, p z := by
    have hh := ae_normalizedPhysicalWeightedFibreKernel_upper fullLineBrownianR.isOpen
      (isClosed_unequalInterlacing (n+1)) (measurable_actualPhysicalDualSpeed fullLineBrownianR (mem_univ 0) 1)
      speedFinite ((measurable_fullLineBrownianWeight (n+1)).comp measurable_liveYProjection) x
    filter_upwards [hh] with z hz
    apply physicalUpperProjection_eq_of_mem
    rw [hz]
    exact x.property
  have hMarg := (hFDD t ht).initial
  simp only [add_zero] at hMarg
  have hh : ∀ᵐ z ∂μ.map (Z t), p z := by
    rw [hMarg]
    exact (Measure.ae_comp_iff hm).mpr (Eventually.of_forall hker)
  exact ae_of_ae_map (hZ t).aemeasurable hh

/-- Total strict-row retraction, used only at fixed positive times where the
actual entrance law puts the physical upper row in the strict chamber. -/
def brownianEntrancePhysicalRetraction (x : Fin (n+2) → ℝ) : A :=
  observationIn (brownianGTPoint (n+1)) id x

lemma measurable_brownianEntrancePhysicalRetraction : Measurable (brownianEntrancePhysicalRetraction n) :=
  measurable_observationIn (isOpen_interiorStrictChamber isOpen_univ (n+2)).measurableSet
    (brownianGTPoint (n+1)) measurable_id

def brownianEntranceUpperObservation (x : Fin (n+2) → ℝ) : StrictY (n+2) :=
  fullLineBrownianChamberEquiv (n+2) (brownianEntrancePhysicalRetraction n x)

lemma brownianEntranceUpperObservation_val (x : Fin (n+2) → ℝ) (hx : StrictMono x) :
    (brownianEntranceUpperObservation n x).val = x := by
  exact observationIn_coe_of_mem (brownianGTPoint (n+1)) id x ⟨hx,fun _ => mem_univ _⟩

set_option maxHeartbeats 1500000 in
/-- Printed Proposition3.3, as a law conclusion for a supplied actual Brownian
pair initialized with the linked entrance law. The positive-time joint
semigroup, link and upper Gaussian Dyson kernel are the recognized actual
ones. Actual physical paths, their origin and continuity are supplied; no
entrance-path construction or zero-time regulator conclusion is claimed. -/
theorem proposition33_of_supplied_brownian_entrance_law
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℝ≥0 → Ω → S) (hZ : ∀ t, Measurable (Z t))
    (hFDD : HasEntranceFiniteDimensionalLaws μ Z
      (fun e => brownianEntranceJointLink n ∘ₘ brownianEntranceUpperMeasure n e) (brownianEntranceJointTransitions n))
    (X : ℝ≥0 → Ω → (Fin (n+2) → ℝ)) (hX : ∀ t, StronglyMeasurable (X t))
    (hRead : ∀ t : ℝ≥0, 0 < t → (fun ω => (Z t ω).val.1) =ᵐ[μ] X t)
    (hOrigin : ∀ᵐ ω ∂μ, X 0 ω = 0) (hc : ∀ ω, ContinuousAt (fun t => X t ω) 0) :
    μ.map (X 0) = Measure.dirac 0 ∧
      (∀ t : ℝ≥0, ∀ ht : 0 < t, μ.map (X t) =
        (brownianEntranceMeasure (n+2) ⟨t,ht⟩).map (Subtype.val : StrictY (n+2) → Fin (n+2) → ℝ)) ∧
      ∀ s t : ℝ≥0, 0 < s → s ≤ t →
        ∀ f : (Fin (n+2) → ℝ) → ℝ, Measurable f →
          ∀ C : ℝ≥0, (∀ x, ‖f x‖ ≤ (C : ℝ)) →
            μ[(fun ω => f (X t ω)) | Filtration.natural X hX s] =ᵐ[μ]
              fun ω => ∫ a : StrictY (n+2), f a.val
                ∂gaussianDyson (n+2) (t-s) (brownianEntranceUpperObservation n (X s ω)) := by
  let φ : S → A := physicalUpperProjection (brownianGTPoint (n+1))
  have hφ : Measurable φ := measurable_physicalUpperProjection fullLineBrownianR.isOpen (brownianGTPoint (n+1))
  have hTyped : ∀ t, StronglyMeasurable (φ ∘ Z t) := fun t => (hφ.comp (hZ t)).stronglyMeasurable
  have hLeft : Function.LeftInverse (brownianEntrancePhysicalRetraction n) (Subtype.val : A → Fin (n+2) → ℝ) := by
    intro a
    exact Subtype.ext (observationIn_coe_of_mem (brownianGTPoint (n+1)) id a.val a.property)
  have hEq : ∀ t : ℝ≥0, 0 < t → (Subtype.val : A → Fin (n+2) → ℝ) ∘ φ ∘ Z t =ᵐ[μ] X t := by
    intro t ht
    exact (brownianEntrance_actual_upper n μ Z hZ hFDD t ht).trans (hRead t ht)
  obtain ⟨hMarg,hM,_⟩ := entranceHistory_ambient_full_history μ (brownianEntranceUpperMeasure n)
    (brownianEntranceUpperMeasure_positive n) (brownianGTTransitions (n+1)) (brownianEntranceJointTransitions n)
    (brownianEntranceJointLink n) φ hφ (brownianEntranceJointLink_support n)
    (fun s t _ hst => brownianEntranceJoint_intertwining n s t hst) Z hZ hTyped hFDD X hX
    Subtype.val measurable_subtype_coe (brownianEntrancePhysicalRetraction n)
    (measurable_brownianEntrancePhysicalRetraction n) hLeft hEq hc
  refine ⟨?_,?_,?_⟩
  · rw [Measure.map_congr hOrigin]
    simp
  · intro t ht
    exact (hMarg t ht).trans (brownianEntranceUpperMeasure_physical n t ht)
  · intro s t hs hst f hfun C hC
    filter_upwards [hM s t hs hst f hfun C hC] with ω hω
    exact hω.trans (integral_brownianGTTransitions_physical n s t (brownianEntrancePhysicalRetraction n (X s ω)) f hfun)

/-- Equivalent source-facing input: a supplied actual positive-time Markov
pair has the actual joint semigroup on every earlier-filtration event and the
linked Brownian entrance marginal. Its physical upper row has the printed
Dyson entrance law and full positive-time natural-history transition law. -/
theorem proposition33_of_supplied_brownian_markov_pair
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → S) (hZ : ∀ t, Measurable (Z t))
    (hZa : ∀ t : ℝ≥0, 0 < t → Measurable[ℱ t] (Z t))
    (hMarg : ∀ t : ℝ≥0, 0 < t → μ.map (Z t) =
      brownianEntranceJointLink n ∘ₘ brownianEntranceUpperMeasure n t)
    (hTransition : ∀ s t : ℝ≥0, 0 < s → s ≤ t → ∀ C, MeasurableSet[ℱ s] C →
      (μ.restrict C).map (Z t) = (brownianEntranceJointTransitions n).kernel s t ∘ₘ (μ.restrict C).map (Z s))
    (X : ℝ≥0 → Ω → (Fin (n+2) → ℝ)) (hX : ∀ t, StronglyMeasurable (X t))
    (hRead : ∀ t : ℝ≥0, 0 < t → (fun ω => (Z t ω).val.1) =ᵐ[μ] X t)
    (hOrigin : ∀ᵐ ω ∂μ, X 0 ω = 0) (hc : ∀ ω, ContinuousAt (fun t => X t ω) 0) :
    μ.map (X 0) = Measure.dirac 0 ∧
      (∀ t : ℝ≥0, ∀ ht : 0 < t, μ.map (X t) =
        (brownianEntranceMeasure (n+2) ⟨t,ht⟩).map (Subtype.val : StrictY (n+2) → Fin (n+2) → ℝ)) ∧
      ∀ s t : ℝ≥0, 0 < s → s ≤ t →
        ∀ f : (Fin (n+2) → ℝ) → ℝ, Measurable f →
          ∀ C : ℝ≥0, (∀ x, ‖f x‖ ≤ (C : ℝ)) →
            μ[(fun ω => f (X t ω)) | Filtration.natural X hX s] =ᵐ[μ]
              fun ω => ∫ a : StrictY (n+2), f a.val
                ∂gaussianDyson (n+2) (t-s) (brownianEntranceUpperObservation n (X s ω)) :=
  proposition33_of_supplied_brownian_entrance_law n μ Z hZ
    (hasEntranceFiniteDimensionalLaws_of_earlier_event μ _ (brownianEntranceJointTransitions n) ℱ Z hZa hMarg hTransition)
    X hX hRead hOrigin hc

end InterlacingDiffusions.Stochastic.ScalarStartLaw
