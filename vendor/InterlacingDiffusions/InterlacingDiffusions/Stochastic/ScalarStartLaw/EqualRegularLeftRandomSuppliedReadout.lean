module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularRightSuppliedReadout
public import InterlacingDiffusions.Stochastic.CanonicalEqualInteriorCoupling

/-! Transfer the equal-size normalized laws to an original supplied
physical pair with the same path law. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw ContinuousPathHorizon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {I IX IY : Set ℝ}

local notation "Row" => (Fin (n+1) → ℝ)
local notation "Pair" => Row × Row
local notation "Xi" => interiorStrictChamber I (n+1)
local notation "weak" => {z : Pair | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak I I
local notation "Physical" => interlacingLiveSet weak IX IY
local notation "V" => ReflectedPathValues (Fin (n+1)) (Fin (n+1))
local notation "CPath" => C(ℝ≥0,V)

/-- The supplied physical path may include regular boundary visits. Its
normalized joint and coordinate laws use the interior observations at
each deterministic time and the physical upper observation history. -/
def HasSuppliedEqualInteriorCouplingLaws (x : Xi) (z₀ : Live)
    (Λ : Kernel Xi Live) (KX : ℝ≥0 → Kernel Xi Xi) (K : ℝ≥0 → Kernel Live Live)
    (Z : ℝ≥0 → Ω → Pair) (hZ : ∀ t, Measurable (Z t)) (YS : ℝ≥0 → Ω → Xi) : Prop :=
  let J (t : ℝ≥0) (ω : Ω) := observationIn z₀ id (Z t ω)
  let X (t : ℝ≥0) (ω : Ω) := (Z t ω).1
  let U (t : ℝ≥0) (ω : Ω) := physicalUpperProjection x (J t ω)
  let hX (t : ℝ≥0) : StronglyMeasurable (X t) := (measurable_fst.comp (hZ t)).stronglyMeasurable
  (∀ᵐ ω ∂P, ∀ t, Z t ω ∈ Physical ∧ StrictMono (X t ω)) ∧
  (∀ t, ∀ᵐ ω ∂P, X t ω ∈ Xi ∧ (J t ω).val = Z t ω) ∧
  P.map (X 0) = Measure.dirac x.val ∧
  P.map (J 0) = Λ x ∧
  (∃ (M : MarkovTransitionFamily Live) (hJ : ∀ t, StronglyMeasurable (J t)),
    (∀ s t, M.kernel s t = K (t-s)) ∧ HasNaturalMarkovProperty P J hJ M) ∧
  (∃ (M : MarkovTransitionFamily Xi) (hU : ∀ t, StronglyMeasurable (U t)),
    (∀ s t, M.kernel s t = KX (t-s)) ∧ P.map (U 0) = Measure.dirac x ∧
    HasNaturalMarkovProperty P U hU M ∧ ∀ t, ∀ᵐ ω ∂P, (U t ω).val = X t ω) ∧
  (∀ (s t : ℝ≥0), s ≤ t → ∀ (f : Row → ℝ), Measurable f →
    ∀ C : ℝ≥0, (∀ z, ‖f z‖ ≤ (C : ℝ)) →
    P[(fun ω => f (X t ω)) | Filtration.natural X hX s] =ᵐ[P]
      fun ω => ∫ z, f z.val ∂KX (t-s) (observationIn x id (X s ω))) ∧
  (∀ (t : ℝ≥0) (f : Xi → ℝ), Measurable f → ∀ C : ℝ≥0, (∀ y, ‖f y‖ ≤ (C : ℝ)) →
    P[(fun ω => f (YS t ω)) | Filtration.natural X hX t] =ᵐ[P]
      fun ω => ∫ y, f y ∂(Λ (observationIn x id (X t ω))).map (liveYProjection : Live → Xi))

/-- The whole pair law identifies the supplied joint link, the upper
Doob transitions and the lower posterior given the physical upper history. -/
theorem hasSuppliedEqualInteriorCouplingLaws_of_identDistrib
    (hI : IsOpen I) (x : Xi) (z₀ : Live)
    (Λ : Kernel Xi Live) [IsMarkovKernel Λ]
    (KX : ℝ≥0 → Kernel Xi Xi) [∀ t, IsMarkovKernel (KX t)]
    (K : ℝ≥0 → Kernel Live Live) (KY : ℝ≥0 → Kernel Xi Xi)
    (Z : ℝ≥0 → Ω → Pair) (hZ : ∀ t, Measurable (Z t))
    (hPhysical : ∀ᵐ ω ∂P, ∀ t, Z t ω ∈ Physical)
    (hXC : ∀ᵐ ω ∂P, Continuous (fun t => (Z t ω).1))
    (YS : ℝ≥0 → Ω → Xi) (hY : ∀ t, (fun ω => (YS t ω).val) =ᵐ[P] fun ω => (Z t ω).2)
    (ν : Measure CPath) [IsProbabilityMeasure ν]
    (hLaws : HasCanonicalEqualInteriorCouplingLaws ν z₀ x Λ K KX KY)
    (hUpperRank : ∀ᵐ f ∂ν, ∀ t : ℝ≥0, StrictMono (f t).1.1)
    (hLaw : IdentDistrib (fun ω t => Z t ω)
      (fun f : CPath => fun t => (f t).1) P ν) :
    HasSuppliedEqualInteriorCouplingLaws (P := P) (IX := IX) (IY := IY) x z₀ Λ KX K Z hZ YS := by
  let read (z : Pair) : Live := observationIn z₀ id z
  let J (t : ℝ≥0) (ω : Ω) := read (Z t ω)
  let E (t : ℝ≥0) (f : CPath) := read (f t).1
  let X' (t : ℝ≥0) (f : CPath) := (f t).1.1
  let X (t : ℝ≥0) (ω : Ω) := (Z t ω).1
  have hX (t : ℝ≥0) : StronglyMeasurable (X t) := (measurable_fst.comp (hZ t)).stronglyMeasurable
  have hXν (t : ℝ≥0) : StronglyMeasurable (X' t) :=
    (measurable_fst.comp (measurable_fst.comp (ContinuousMap.measurable_eval t))).stronglyMeasurable
  have hν (t : ℝ≥0) : Measurable (fun f : CPath => (f t).1) :=
    measurable_fst.comp (ContinuousMap.measurable_eval t)
  have hS : MeasurableSet (Live : Set Pair) := interlacingLiveSet_measurableSet
    (isClosed_equalInterlacing (n+1)) hI.isLocallyClosed hI.isLocallyClosed
  have hRead : Measurable read := measurable_observationIn hS z₀ measurable_id
  have hJ (t : ℝ≥0) : StronglyMeasurable (J t) :=
    (hRead.comp (hZ t)).stronglyMeasurable
  have hE (t : ℝ≥0) : Measurable (E t) := hRead.comp (hν t)
  have hSame : IdentDistrib (fun ω t => J t ω) (fun f t => E t f) P ν :=
    hLaw.comp (Measurable.of_eval fun t => hRead.comp (measurable_pi_apply t))
  obtain ⟨M,hM,hFDD⟩ := hLaws.joint_markov
  have hJoint : HasMarkovFiniteDimensionalLaws P J (Λ x) M :=
    hasMarkovFiniteDimensionalLaws_of_identDistrib (fun t => (hJ t).measurable) hE hSame hFDD
  have hUpperLaw : IdentDistrib (fun ω t => X t ω) (fun f t => X' t f) P ν :=
    hLaw.comp (Measurable.of_eval fun t => measurable_fst.comp (measurable_pi_apply t))
  have hRank : ∀ᵐ ω ∂P, ∀ t, StrictMono (X t ω) :=
    ae_forall_mem_open_of_identDistrib (fun t => (hX t).measurable)
      (fun t => (hXν t).measurable) hXC
      (Eventually.of_forall fun f => (continuous_fst.comp continuous_fst).comp f.continuous)
      hUpperLaw (isOpen_strictChamber (n+1)) hUpperRank
  have hInterior (t : ℝ≥0) : ∀ᵐ ω ∂P, X t ω ∈ Xi :=
    (hUpperLaw.comp (measurable_pi_apply t)).symm.ae_mem_snd
      (isOpen_interiorStrictChamber hI (n+1)).measurableSet (hLaws.upper_fixedTime t)
  have hPair (t : ℝ≥0) : ∀ᵐ ω ∂P, (J t ω).val = Z t ω := by
    filter_upwards [hPhysical,hInterior t,hY t] with ω hp hx hy
    apply observationIn_coe_of_mem z₀ id
    exact ⟨(hp t).1,(hp t).2.1,hx.2,fun i => by
      change (Z t ω).2 i ∈ I
      rw [← hy]
      exact (YS t ω).property.2 i⟩
  have hInit : P.map (X 0) = Measure.dirac x.val :=
    (hUpperLaw.comp (measurable_pi_apply 0)).map_eq.trans hLaws.upper_initial
  let φ : Live → Xi := physicalUpperProjection x
  have hφ : Measurable φ := measurable_physicalUpperProjection hI x
  let U (t : ℝ≥0) (ω : Ω) := φ (J t ω)
  let U' (t : ℝ≥0) (f : CPath) := φ (E t f)
  have hU (t : ℝ≥0) : StronglyMeasurable (U t) := (hφ.comp (hJ t).measurable).stronglyMeasurable
  have hSameU : IdentDistrib (fun ω t => U t ω) (fun f t => U' t f) P ν :=
    hSame.comp (Measurable.of_eval fun t => hφ.comp (measurable_pi_apply t))
  obtain ⟨M',hU',hM',hInitU',hMarkovU',_⟩ := hLaws.upper_markov
  have hCanonicalU : HasMarkovFiniteDimensionalLaws ν U' (Measure.dirac x) M' := by
    have hF := markovFDD_of_natural_markov ν U' hU' M' hMarkovU'
    have hi : ν.map (U' 0) = Measure.dirac x := hInitU'
    rwa [hi] at hF
  have hFDDU : HasMarkovFiniteDimensionalLaws P U (Measure.dirac x) M' :=
    hasMarkovFiniteDimensionalLaws_of_identDistrib (fun t => (hU t).measurable)
      (fun t => (hU' t).measurable) hSameU hCanonicalU
  have hLiteralU (t : ℝ≥0) : ∀ᵐ ω ∂P, (U t ω).val = X t ω := by
    filter_upwards [hPair t,hInterior t] with ω hp hx
    have hx' : (J t ω).val.1 ∈ Xi := (congrArg Prod.fst hp).symm ▸ hx
    exact (physicalUpperProjection_eq_of_mem x (J t ω) hx').trans (congrArg Prod.fst hp)
  let r : Row → Xi := observationIn x id
  have hr : Measurable r :=
    measurable_observationIn (isOpen_interiorStrictChamber hI (n+1)).measurableSet x measurable_id
  refine ⟨?_,fun t => (hInterior t).and (hPair t),hInit,hJoint.initial,
    ⟨M,hJ,hM,hasNaturalMarkovProperty_of_markovFDD P (Λ x) M J hJ hJoint⟩,
    ⟨M',hU,hM',hFDDU.initial,hasNaturalMarkovProperty_of_markovFDD P (Measure.dirac x) M' U hU hFDDU,hLiteralU⟩,
    ?_,?_⟩
  · filter_upwards [hPhysical,hRank] with ω hp hx t
    exact ⟨hp t,hx t⟩
  · intro s t hst f hf C hC
    let F : Pair → ℝ := fun z => f z.1
    let g : Xi → ℝ := fun x' => ∫ z, f z.val ∂ KX (t-s) x'
    have hg : Measurable g := (hf.comp measurable_subtype_coe).stronglyMeasurable.integral_kernel.measurable
    have hgb (x' : Xi) : ‖g x'‖ ≤ (C : ℝ) :=
      markov_kernel_integral_bound (KX (t-s)) (fun z => f z.val) C (fun z => hC z.val) x'
    exact condExp_natural_fst_of_pairPath_identDistrib P ν Z (fun t f => (f t).1)
      hX hXν hZ hν hLaw s t F (g ∘ r) (hf.comp measurable_fst)
      (hg.comp hr) C C (fun z => hC z.1) (fun a' => hgb (r a')) (hLaws.upper_condExp s t hst f hf C hC)
  · intro t f hf C hC
    let F : Pair → ℝ := fun z => f (liveYProjection (read z))
    let g : Xi → ℝ := fun x' => ∫ z, f (liveYProjection z) ∂Λ x'
    have hg : Measurable g := (hf.comp measurable_liveYProjection).stronglyMeasurable.integral_kernel.measurable
    have hgb (x' : Xi) : ‖g x'‖ ≤ (C : ℝ) := by
      simpa only [probReal_univ,mul_one] using
        norm_integral_le_of_norm_le_const (μ := Λ x')
          (Eventually.of_forall fun z : Live => hC (liveYProjection z))
    have hCond : ν[(fun ω => F (ω t).1) | Filtration.natural X' hXν t] =ᵐ[ν]
        fun ω => g (r (X' t ω)) :=
      (hLaws.posterior t f hf C hC).trans (Eventually.of_forall fun _ =>
        integral_map_of_stronglyMeasurable measurable_liveYProjection hf.stronglyMeasurable)
    have hTransfer := condExp_natural_fst_of_pairPath_identDistrib
      P ν Z (fun t f => (f t).1) hX hXν hZ hν hLaw t t
      F (g ∘ r) (hf.comp (measurable_liveYProjection.comp hRead)) (hg.comp hr)
      C C (fun z => hC (liveYProjection (read z))) (fun a' => hgb (r a')) hCond
    have hY' : (fun ω => f (YS t ω)) =ᵐ[P] fun ω => F (Z t ω) := by
      filter_upwards [hPair t,hY t] with ω hp hy
      exact congrArg f (Subtype.ext (hy.trans (congrArg Prod.snd hp).symm))
    refine (condExp_congr_ae hY').trans (hTransfer.trans (Eventually.of_forall fun ω => ?_))
    exact (integral_map_of_stronglyMeasurable measurable_liveYProjection hf.stronglyMeasurable).symm

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
