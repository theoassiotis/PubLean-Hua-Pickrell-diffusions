module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularBorelBlockKernel
public import InterlacingDiffusions.Kernel.MarkovFunctionsNatural
public import InterlacingDiffusions.Kernel.ProcessDoobFuture
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalObservations
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ContinuousPathSupportTransport
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularSuppliedTransformedSystem

/-! Transport of equal-size right-regular readout laws to the supplied paths. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw ContinuousPathHorizon

/-- Full paired path law transfers a bounded conditional-expectation identity
to the original natural filtration of the first coordinate. -/
theorem condExp_natural_fst_of_pairPath_identDistrib
    {Ω Ω' A B : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    [MeasurableSpace A] [MeasurableSpace B] [TopologicalSpace A]
    [MetrizableSpace A] [BorelSpace A]
    (P : Measure Ω) [IsFiniteMeasure P] (Q : Measure Ω') [IsFiniteMeasure Q]
    (Z : ℝ≥0 → Ω → A × B) (Z' : ℝ≥0 → Ω' → A × B)
    (hX : ∀ r, StronglyMeasurable (fun ω => (Z r ω).1))
    (hX' : ∀ r, StronglyMeasurable (fun ω => (Z' r ω).1))
    (hZ : ∀ r, Measurable (Z r)) (hZ' : ∀ r, Measurable (Z' r))
    (hLaw : IdentDistrib (fun ω r => Z r ω) (fun ω r => Z' r ω) P Q)
    (s t : ℝ≥0) (f : A × B → ℝ) (g : A → ℝ)
    (hf : Measurable f) (hg : Measurable g) (C D : ℝ≥0)
    (hfC : ∀ z, ‖f z‖ ≤ (C : ℝ)) (hgD : ∀ a, ‖g a‖ ≤ (D : ℝ))
    (hCond : Q[(fun ω => f (Z' t ω)) |
        Filtration.natural (fun r ω => (Z' r ω).1) hX' s] =ᵐ[Q] fun ω => g (Z' s ω).1) :
    P[(fun ω => f (Z t ω)) |
      Filtration.natural (fun r ω => (Z r ω).1) hX s] =ᵐ[P] fun ω => g (Z s ω).1 := by
  classical
  let X : ℝ≥0 → Ω → A := fun r ω => (Z r ω).1
  let X' : ℝ≥0 → Ω' → A := fun r ω => (Z' r ω).1
  let p : Ω → (ℝ≥0 → A × B) := fun ω r => Z r ω
  let p' : Ω' → (ℝ≥0 → A × B) := fun ω r => Z' r ω
  have hF := markov_bounded_integrable P _ (hf.comp (hZ t)) C (fun ω => hfC (Z t ω))
  have hF' := markov_bounded_integrable Q _ (hf.comp (hZ' t)) C (fun ω => hfC (Z' t ω))
  have hG := markov_bounded_integrable P _ (hg.comp (hX s).measurable) D (fun ω => hgD (X s ω))
  have hGm : AEStronglyMeasurable[Filtration.natural X hX s] (fun ω => g (X s ω)) P :=
    (hg.stronglyMeasurable.comp_measurable ((Filtration.stronglyAdapted_natural hX s).measurable)).aestronglyMeasurable
  refine condExp_natural_of_finite_intersections P X hX s _ _ hF hG hGm ?_
  intro J v hv
  obtain ⟨ts, _, hBefore, U, hU, heq⟩ :=
    observation_intersection_eq_markovCylinder X s J v hv
  let E : Set (ℝ≥0 → A × B) := markovCylinder (fun r z => (z r).1) ts U
  let Γ := markovCylinder X' ts U
  have hE : MeasurableSet E :=
    measurableSet_markovCylinder _ (fun r => measurable_fst.comp (measurable_pi_apply r)) ts U hU
  have hΓ : MeasurableSet[Filtration.natural X' hX' s] Γ := by
    have he : Γ = ⋂ r ∈ ts.toFinset, X' r ⁻¹' U r := by
      ext ω
      simp only [Γ, markovCylinder, mem_ofPred_eq, mem_iInter, List.mem_toFinset, mem_preimage]
    rw [he]
    apply Finset.measurableSet_biInter
    intro r hr
    exact (((Filtration.stronglyAdapted_natural hX' r).measurable).mono
      ((Filtration.natural X' hX').mono (hBefore r (List.mem_toFinset.mp hr))) le_rfl) (hU r)
  have hTransfer (F : (ℝ≥0 → A × B) → ℝ) (hM : Measurable F) :
      (∫ ω in markovCylinder X ts U, F (p ω) ∂P) = ∫ ω in Γ, F (p' ω) ∂Q := by
    change (∫ ω in p ⁻¹' E, F (p ω) ∂P) = ∫ ω in p' ⁻¹' E, F (p' ω) ∂Q
    rw [← setIntegral_map hE hM.stronglyMeasurable.aestronglyMeasurable hLaw.aemeasurable_fst,
      ← setIntegral_map hE hM.stronglyMeasurable.aestronglyMeasurable hLaw.aemeasurable_snd,
      hLaw.map_eq]
  rw [heq]
  calc
    (∫ ω in markovCylinder X ts U, g (X s ω) ∂P) = ∫ ω in Γ, g (X' s ω) ∂Q :=
      hTransfer (fun z => g (z s).1) (hg.comp (measurable_fst.comp (measurable_pi_apply s)))
    _ = ∫ ω in Γ, Q[fun ω => f (Z' t ω) | Filtration.natural X' hX' s] ω ∂Q :=
      integral_congr_ae (ae_restrict_of_ae hCond.symm)
    _ = ∫ ω in Γ, f (Z' t ω) ∂Q :=
      setIntegral_condExp ((Filtration.natural X' hX').le s) hF' hΓ
    _ = ∫ ω in markovCylinder X ts U, f (Z t ω) ∂P :=
      (hTransfer (fun z => f (z t)) (hf.comp (measurable_pi_apply t))).symm


section EqualRight

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {a b : ℝ → ℝ} {I : Set ℝ} {wall : ℝ}
  {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}

local notation "XA" => (Fin (n+1) → ℝ)
local notation "A" => XA × XA
local notation "Xi" => interiorStrictChamber I (n+1)
local notation "weak" => {z : A | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak (insert wall I) I
local notation "w" => InterlacingWallIndices.equal (n+1)
local notation "V" => ReflectedPathValues (Fin (n+1)) (Fin (n+1))
local notation "CPath" => C(ℝ≥0,V)

/-- The normalized joint and upper laws and the lower posterior for the equal-size
supplied SDER, stated on its original probability space. Each conditioning
sigma-algebra uses the indicated physical observation history. -/
def HasSuppliedEqualRightRegularDoobLaw (x : Xi) (z₀ : Live)
    (Λ : Kernel Xi Live) (KX : ℝ≥0 → Kernel Xi Xi) (K : ℝ≥0 → Kernel Live Live)
    (S : SuppliedOneWallTransformedSystem P B hB ℱ hBa hind a b I w false wall x.val) : Prop :=
  let J (t : ℝ≥0) (ω : Ω) := observationIn z₀ id (S.observation t ω)
  let X := S.upper
  let hX (t : ℝ≥0) : StronglyMeasurable (X t) := (S.upper_adapted t).mono (ℱ.le t)
  (∀ᵐ ω ∂P, ∀ t, S.observation t ω ∈ Live ∧ StrictMono (X t ω) ∧
    (J t ω).val = S.observation t ω) ∧
  (∀ t, ∀ᵐ ω ∂P, X t ω ∈ (Xi : Set XA)) ∧
  P.map (X 0) = Measure.dirac x.val ∧
  P.map (J 0) = Λ x ∧
  (∃ (M : MarkovTransitionFamily Live) (hJ : ∀ t, StronglyMeasurable (J t)),
    (∀ s t, M.kernel s t = K (t-s)) ∧ HasNaturalMarkovProperty P J hJ M) ∧
  (∀ (s t : ℝ≥0), s ≤ t → ∀ (f : XA → ℝ), Measurable f →
    ∀ C : ℝ≥0, (∀ a, ‖f a‖ ≤ (C : ℝ)) →
    P[(fun ω => f (X t ω)) | Filtration.natural X hX s] =ᵐ[P]
      fun ω => ∫ a, f a.val ∂KX (t-s) (observationIn x id (X s ω))) ∧
  (∀ (t : ℝ≥0) (f : Xi → ℝ), Measurable f → ∀ C : ℝ≥0, (∀ y, ‖f y‖ ≤ (C : ℝ)) →
    P[(fun ω => f (S.lower t ω)) | Filtration.natural X hX t] =ᵐ[P]
      fun ω => ∫ y, f y ∂(Λ (observationIn x id (X t ω))).map (liveYProjection : Live → Xi))

/-- An equality of full physical pair laws identifies the supplied joint initial
link, the joint and upper transition laws, and the lower posterior. The ambient
upper history includes visits to the right reflecting endpoint. -/
theorem hasSuppliedEqualRightRegularDoobLaw_of_identDistrib
    (hI : IsOpen I) (x : Xi) (z₀ : Live)
    (Λ : Kernel Xi Live) [IsMarkovKernel Λ]
    (KX : ℝ≥0 → Kernel Xi Xi) [∀ t, IsMarkovKernel (KX t)]
    (K : ℝ≥0 → Kernel Live Live)
    (S : SuppliedOneWallTransformedSystem P B hB ℱ hBa hind a b I w false wall x.val)
    (ν : Measure CPath) [IsProbabilityMeasure ν]
    (M : MarkovTransitionFamily Live) (hM : ∀ s t, M.kernel s t = K (t-s))
    (hFDD : HasMarkovFiniteDimensionalLaws ν
      (fun t f => observationIn z₀ (fun z : V => z.1) (f t)) (Λ x) M)
    (hStrict : ∀ᵐ f ∂ν, ∀ t, StrictMono (f t).1.1)
    (hInterior : ∀ t, ∀ᵐ f ∂ν, (f t).1.1 ∈ (Xi : Set XA))
    (hInit : ν.map (fun f : CPath => (f 0).1.1) = Measure.dirac x.val)
    (hLaw : IdentDistrib (fun ω t => S.observation t ω)
      (fun f : CPath => fun t => (f t).1) P ν)
    (hXν : ∀ t : ℝ≥0, StronglyMeasurable (fun f : CPath => (f t).1.1))
    (hUpper : ∀ (s t : ℝ≥0), s ≤ t → ∀ (f : XA → ℝ), Measurable f →
      ∀ C : ℝ≥0, (∀ a, ‖f a‖ ≤ (C : ℝ)) →
      ν[(fun ω => f (ω t).1.1) | Filtration.natural (fun r (ω : CPath) => (ω r).1.1) hXν s] =ᵐ[ν]
        fun ω => ∫ a, f a.val ∂KX (t-s) (observationIn x id (ω s).1.1))
    (hPosterior : ∀ (t : ℝ≥0) (f : Xi → ℝ), Measurable f → ∀ C : ℝ≥0, (∀ y, ‖f y‖ ≤ (C : ℝ)) →
      ν[(fun ω => f (liveYProjection (observationIn z₀ (fun z : V => z.1) (ω t)))) |
          Filtration.natural (fun r (ω : CPath) => (ω r).1.1) hXν t] =ᵐ[ν]
        fun ω => ∫ y, f y ∂(Λ (observationIn x id (ω t).1.1)).map (liveYProjection : Live → Xi)) :
    HasSuppliedEqualRightRegularDoobLaw x z₀ Λ KX K S := by
  let read (z : A) : Live := observationIn z₀ id z
  let J (t : ℝ≥0) (ω : Ω) := read (S.observation t ω)
  let E (t : ℝ≥0) (f : CPath) := read (f t).1
  let X' (t : ℝ≥0) (f : CPath) := (f t).1.1
  have hX (t : ℝ≥0) : StronglyMeasurable (S.upper t) := (S.upper_adapted t).mono (ℱ.le t)
  have hν (t : ℝ≥0) : Measurable (fun f : CPath => (f t).1) :=
    measurable_fst.comp (ContinuousMap.measurable_eval t)
  have hS : MeasurableSet (Live : Set A) :=
    OneWallLifetimeKernelFamily.measurableSet_oneWallBlockLiveCarrier weak hI
      (isClosed_equalInterlacing (n+1))
  have hRead : Measurable read := measurable_observationIn hS z₀ measurable_id
  have hJ (t : ℝ≥0) : StronglyMeasurable (J t) :=
    (hRead.comp (S.observation_measurable t)).stronglyMeasurable
  have hE (t : ℝ≥0) : Measurable (E t) := hRead.comp (hν t)
  have hSame : IdentDistrib (fun ω t => J t ω) (fun f t => E t f) P ν :=
    hLaw.comp (Measurable.of_eval fun t => hRead.comp (measurable_pi_apply t))
  have hJoint : HasMarkovFiniteDimensionalLaws P J (Λ x) M :=
    hasMarkovFiniteDimensionalLaws_of_identDistrib (fun t => (hJ t).measurable) hE hSame hFDD
  have hPhysical : ∀ᵐ ω ∂P, ∀ t, S.observation t ω ∈ Live :=
    S.actual_geometry.mono fun _ ho t => by
      obtain ⟨hY,hYI,hX,hLo,hUp⟩ := ho t
      exact ⟨InterlacingWallIndices.equalInterlaces_of_incidence _ _ hLo hUp,hY,hX,hYI⟩
  have hPair : ∀ᵐ ω ∂P, ∀ t, (J t ω).val = S.observation t ω :=
    hPhysical.mono fun ω ho t => observationIn_coe_of_mem z₀ id _ (ho t)
  have hUpperPath : IdentDistrib (fun ω t => S.upper t ω) (fun f t => X' t f) P ν :=
    hLaw.comp (Measurable.of_eval fun t => measurable_fst.comp (measurable_pi_apply t))
  have hRank : ∀ᵐ ω ∂P, ∀ t, StrictMono (S.upper t ω) :=
    ae_forall_mem_open_of_identDistrib (fun t => (hX t).measurable)
      (fun t => (hXν t).measurable) S.upper_continuous
      (Eventually.of_forall fun f => (continuous_fst.comp continuous_fst).comp f.continuous)
      hUpperPath (isOpen_strictChamber (n+1)) hStrict
  have hInterior' (t : ℝ≥0) : ∀ᵐ ω ∂P, S.upper t ω ∈ (Xi : Set XA) :=
    (hUpperPath.comp (measurable_pi_apply t)).symm.ae_mem_snd
      (isOpen_interiorStrictChamber hI (n+1)).measurableSet (hInterior t)
  have hInit' : P.map (S.upper 0) = Measure.dirac x.val :=
    (hUpperPath.comp (measurable_pi_apply 0)).map_eq.trans hInit
  let r : XA → Xi := observationIn x id
  have hr : Measurable r :=
    measurable_observationIn (isOpen_interiorStrictChamber hI (n+1)).measurableSet x measurable_id
  refine ⟨?_,hInterior',hInit',hJoint.initial,
    ⟨M,hJ,hM,hasNaturalMarkovProperty_of_markovFDD P (Λ x) M J hJ hJoint⟩,?_,?_⟩
  · filter_upwards [hPhysical,hRank,hPair] with ω hp hr hv t
    exact ⟨hp t,hr t,hv t⟩
  · intro s t hst f hf C hC
    let F : A → ℝ := fun z => f z.1
    let g : Xi → ℝ := fun x' => ∫ a, f a.val ∂ KX (t-s) x'
    have hg : Measurable g := (hf.comp measurable_subtype_coe).stronglyMeasurable.integral_kernel.measurable
    have hgb (x' : Xi) : ‖g x'‖ ≤ (C : ℝ) :=
      markov_kernel_integral_bound (KX (t-s)) (fun z => f z.val) C (fun z => hC z.val) x'
    exact condExp_natural_fst_of_pairPath_identDistrib P ν S.observation (fun t f => (f t).1)
      hX hXν S.observation_measurable hν hLaw s t F (g ∘ r) (hf.comp measurable_fst)
      (hg.comp hr) C C (fun z => hC z.1) (fun a' => hgb (r a')) (hUpper s t hst f hf C hC)
  · intro t f hf C hC
    let F : A → ℝ := fun z => f (liveYProjection (read z))
    let g : Xi → ℝ := fun x' => ∫ z, f (liveYProjection z) ∂Λ x'
    have hg : Measurable g := (hf.comp measurable_liveYProjection).stronglyMeasurable.integral_kernel.measurable
    have hgb (x' : Xi) : ‖g x'‖ ≤ (C : ℝ) := by
      simpa only [probReal_univ,mul_one] using
        norm_integral_le_of_norm_le_const (μ := Λ x')
          (Eventually.of_forall fun z : Live => hC (liveYProjection z))
    have hCond : ν[(fun ω => F (ω t).1) | Filtration.natural X' hXν t] =ᵐ[ν]
        fun ω => g (r (X' t ω)) :=
      (hPosterior t f hf C hC).trans (Eventually.of_forall fun _ =>
        integral_map_of_stronglyMeasurable measurable_liveYProjection hf.stronglyMeasurable)
    have hTransfer := condExp_natural_fst_of_pairPath_identDistrib
      P ν S.observation (fun t f => (f t).1) hX hXν S.observation_measurable hν hLaw t t
      F (g ∘ r) (hf.comp (measurable_liveYProjection.comp hRead)) (hg.comp hr)
      C C (fun z => hC (liveYProjection (read z))) (fun a' => hgb (r a')) hCond
    have hY : (fun ω => f (S.lower t ω)) =ᵐ[P] fun ω => F (S.observation t ω) :=
      hPair.mono fun ω ho => congrArg f (Subtype.ext (congrArg Prod.snd (ho t).symm))
    refine (condExp_congr_ae hY).trans (hTransfer.trans (Eventually.of_forall fun ω => ?_))
    exact (integral_map_of_stronglyMeasurable measurable_liveYProjection hf.stronglyMeasurable).symm

end EqualRight

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
