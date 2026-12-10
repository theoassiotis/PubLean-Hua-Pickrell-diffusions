module

public import InterlacingDiffusions.Stochastic.RandomInitialFixedTimeDoobHorizons
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularInitialFibre
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularSourceReadout
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularCanonicalCouplingLaw
public import InterlacingDiffusions.Stochastic.RandomInitialUpperStrictHorizons
public import InterlacingDiffusions.Kernel.RandomKilledDoobMarkovFunctions

/-! The normalized random-fibre continuous coupling for two regular
absorbing primal endpoints. The lower row may physically reflect at
both endpoints and has its interior Doob law at deterministic times. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2700000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ScalarTwoRegularSiegmundFamily ContinuousPathHorizon
open TwoRegularJointRandomStage (twoRegularLowerContactGap twoRegularUpperContactGap)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {m : ℕ}
local notation "Idx" => Fin (m+1) ⊕ Fin (m+2)

variable (B : (Fin (m+1) ⊕ Fin (m+2)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {a b : ℝ → ℝ} {l u : ℝ} {hlu : l < u}
  {Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l}
  {Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u}
  {Ld : ℝ≥0} {x : Fin (m+1) → ℝ} {y : Fin (m+2) → ℝ}
  (S : GreaterYTwoRegularSourceSetup (P := P)
    (YB := fun i => B (.inr i)) (hYB := fun i => hB (.inr i))
    (ℱ := ℱ) (hYBa := fun i => hBa (.inr i)) (hindY := fun i => hind (.inr i))
    (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) hlu Dₗ Dᵤ Ld x y)

variable
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hcross : ∀ i j : (Fin (m+1) ⊕ Fin (m+2)), i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
  (hjoint : ∀ i j : (Fin (m+1) ⊕ Fin (m+2)), i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω =>
      (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
  (hInd : ∀ i k, IndepFun (fun ω v => B (.inl i) v ω) (fun ω v => B (.inr k) v ω) P)

local notation "I" => Ioo l u
local notation "weak" => {z : (Fin (m+1) → ℝ) × (Fin (m+2) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "Pair" => interlacingLiveSet weak I I
local notation "Upper" => interiorStrictChamber I (m+1)
local notation "Lower" => interiorStrictChamber I (m+2)
local notation "Q" => S.scalar.actualGreaterYTwoRegularInteriorPairKernel (n := m+1)
  hlu hNull Ld S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
local notation "Kᵞ" => S.scalar.actualGreaterYTwoRegularInteriorLowerKernel (n := m+1)
  hlu hNull Ld S.reflectedLipschitz S.reflectedRegular
local notation "Π" => liveYProjectionKernel weak I I
local notation "Qh" => S.scalar.actualGreaterYTwoRegularInteriorJointDoob (n := m+1)
  hlu hNull Ld S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
local notation "KYh" => S.scalar.actualGreaterYTwoRegularInteriorLowerDoob (n := m+1)
  hlu hNull Ld S.reflectedLipschitz S.reflectedRegular
local notation "KXh" => actualGreaterYTwoRegularInteriorUpperDoob (E := S.swapped) (n := m+1)
  hNull S.lifetime S.anchor_mem S.normalization_pos
local notation "Λh" => actualGreaterYTwoRegularInteriorNormalizedLink (E := S.swapped) (n := m+1)
local notation "H" => actualGreaterYTwoRegularInteriorNormalizer (n := m+1) S.swapped
local notation "η" => fellerDoobEigenvalue

variable {Ωp : Type*} {mΩp : MeasurableSpace Ωp} (Pp : Measure Ωp) [IsProbabilityMeasure Pp]
  (D : (Fin (m+1) ⊕ Fin (m+2)) → ℝ≥0 → Ωp → ℝ)
  (hD : ∀ i, IsBrownianReal (D i) Pp) (hDm : ∀ i t, Measurable (D i t))
  (hDi : iIndepFun (fun i ω t => D i t ω) Pp)

local notation "V" => ReflectedPathValues (Fin (m+1)) (Fin (m+2))
local notation "Path" => C(ℝ≥0,V)
local notation "Phys" => twoRegularGreaterYBlockLiveSet l u (m+1)
local notation "w" => InterlacingWallIndices.greaterY (m+1)

include hNull hcross hjoint hInd hD hDm hDi in
/-- An actual continuous reflected coupling from the normalized source
fibre. It retains the two original upper pushes and independent upper
Brownian drivers. The position laws and posterior use the original
interior eigenfunction, with the full normalizing fibre integral. -/
theorem actualGreaterYTwoRegularContinuousCoupling_of_reference
    (R : ScalarDiffusionRegularOn a b I)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (x₀ : Upper) (rate : ℝ) (h : Lower → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hNormalizer : ∀ x : Upper, 0 < H h x ∧ H h x < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kᵞ t y = η rate t * h y)
    (hBasis :
      let hf : Pair → ℝ≥0∞ := h ∘ liveYProjection
      let speedFin := reverseAbsorbedPhysicalDualSpeed_ne_top S.swapped
      let μ := StrictGreaterYInitialFibre.measure (x := x₀) isOpen_Ioo speedFin hf
      let Pj := (μ.prod Pp).completion
      letI : IsProbabilityMeasure μ :=
        (greaterYTwoRegularStrictFibre_product_start S.swapped Pp h hh x₀ (hNormalizer x₀)).1
      letI : IsProbabilityMeasure Pj := completion_probability (μ.prod Pp)
      let ℱj := initialProductCompleteFiltration μ Pp (driverVectorNaturalFiltration D hDm)
      let ℱl := initialProductCompleteFiltration μ Pp
        (driverVectorNaturalFiltration (D ∘ Sum.inr) (fun i => hDm (.inr i)))
      let Ξ := InitialProductSpace μ Pp
      ∃ C : ReflectedFixedTimeKernelBasis Pj ℱj ℱl (fun i t (ω : Ξ) => D (.inl i) t ω.2)
          a b (twoRegularLowerContactGap w l) (twoRegularUpperContactGap w u)
          x₀.val (fun ω : Ξ => ω.1.lowerState) Q,
        (∀ᵐ ω ∂Pj, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.lifetime ω → C.observation t ω ∈ Phys) ∧
        ∀ t : ℝ≥0, ∀ᵐ ω ∂Pj, (t : WithTop ℝ≥0) < C.lifetime ω → (C.observation t ω).1 ∈ Upper) :
    ∃ (ν : Measure Path) (hν : IsProbabilityMeasure ν) (z₀ : Pair),
      letI := hν
      HasCanonicalTwoRegularReflectedSDER ν a b l u w ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : Path =>
          canonicalReflectedDriverVector (f t)-canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) ν) ∧
      iIndepFun (fun i (f : Path) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : Path => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ Phys ∧ (f t).1.1 ∈ Upper) ∧
      HasCanonicalGreaterYInteriorCouplingLaws ν z₀ x₀ (Λh h) (Qh rate h) (KXh rate h) (KYh rate h) := by
  let hf : Pair → ℝ≥0∞ := h ∘ liveYProjection
  have hfm : Measurable hf := hh.comp measurable_liveYProjection
  have hfp (z : Pair) : 0 < hf z ∧ hf z < ∞ := hPos _
  let e := η rate
  have he₀ := fellerDoobEigenvalue_zero rate
  have he := fellerDoobEigenvalue_pos_finite rate
  have heAdd := fellerDoobEigenvalue_add rate
  let speed := reverseAbsorbedPhysicalDualSpeed S.swapped
  have hSpeed (r : ℝ) : speed r ≠ ∞ := reverseAbsorbedPhysicalDualSpeed_ne_top S.swapped r
  let μ := StrictGreaterYInitialFibre.measure (x := x₀) isOpen_Ioo hSpeed hf
  have hStart := greaterYTwoRegularStrictFibre_product_start S.swapped Pp h hh x₀ (hNormalizer x₀)
  let _ : IsProbabilityMeasure μ := hStart.1
  let Pj := (μ.prod Pp).completion
  let _ : IsProbabilityMeasure Pj := completion_probability (μ.prod Pp)
  let Ξ := InitialProductSpace μ Pp
  let ℱj := initialProductCompleteFiltration μ Pp (driverVectorNaturalFiltration D hDm)
  let XB (i : Fin (m+1)) (t : ℝ≥0) (ω : Ξ) := D (.inl i) t ω.2
  let z₀ : Pair := (Classical.choice (MeasureTheory.nonempty_of_isProbabilityMeasure μ)).pair
  obtain ⟨C,hPhysical,hStrictFixed⟩ := hBasis
  let Z := C.observation
  let τ := C.lifetime
  let _ (t : ℝ≥0) : IsSFiniteKernel (Q t) :=
    S.scalar.actualGreaterYTwoRegularInteriorPairKernel_isSFinite hlu hNull Ld S.reflectedLipschitz
      S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos t
  have hS : MeasurableSet Pair := interlacingLiveSet_measurableSet (isClosed_greaterYInterlacing (m+1))
    isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed
  obtain ⟨hAdd,hProj,hWeighted⟩ := greaterYTwoRegular_source_physicalKernelAlgebra
    B hB ℱ hBa hind S hNull hcross hjoint hInd R Lb hb
  have hK₀ := S.scalar.actualGreaterYTwoRegularInteriorPairKernel_zero (n := m+1)
    hlu hNull Ld S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
  have hKAdd := S.scalar.actualGreaterYTwoRegularInteriorPairKernel_add_of_closed
    hlu hNull Ld S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos hAdd
  have hPr := S.scalar.actualGreaterYTwoRegularInterior_projection_of_closed
    hlu hNull Ld S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos hProj
  have hEig (t : ℝ≥0) (z : Pair) : ∫⁻ z', hf z' ∂Q t z = e t * hf z :=
    eigen_comp_projection measurable_liveYProjection (Q t) (Kᵞ t) (hPr t) hh (hEigen t) z
  obtain ⟨hCoherent,hHorizons⟩ := ReflectedFixedTimeKernelBasis.lowerDoob_horizons
    μ Pp D hD hDm hDi isOpen_Ioo Q hK₀ hKAdd z₀ hS h hh hPos e he₀ he heAdd hEig C
  let TQ (k : ℕ) := nnrealKilledRandomInitialDoobMeasure Pj z₀ Z τ hf e (k : ℝ≥0)
  have hData (k : ℕ) := hHorizons (k : ℝ≥0)
  choose hProb tilt hSurvive hDrivers hLower A hPush using hData
  let _ (k : ℕ) : IsProbabilityMeasure (TQ k) := hProb k
  have hAC (k : ℕ) : TQ k ≪ Pj := (tilt k).absolutelyContinuous
  have hNullJ (N : Set Ξ) (_ : MeasurableSet N) (hN : Pj N = 0) : MeasurableSet[ℱj 0] N :=
    initialProductCompleteFiltration_null_initial μ Pp _ N hN
  have hBc (i : Fin (m+1)) : ∀ᵐ ω ∂Pj, Continuous (fun t => XB i t ω) :=
    ((initialProductComplete_brownian μ Pp (driverVectorNaturalFiltration D hDm)
      (D (.inl i)) (hD (.inl i)) (driverVectorNaturalFiltration_adapted D hDm (.inl i))).1).cont
  have hPhysicalQ (k : ℕ) : ∀ᵐ ω ∂TQ k, ∀ t ≤ (k : ℝ≥0), Z t ω ∈ Phys := by
    filter_upwards [(hAC k).ae_le hPhysical,hSurvive k] with ω hw hs t ht
    exact hw t ((WithTop.coe_le_coe.mpr ht).trans_lt hs)
  obtain ⟨ν,F,hν,hSDER,hVInd,hDInd,hYInd,hF,hWindow,hLaw⟩ :=
    exists_twoRegularCanonicalReflectedLaw_of_horizons S.extension w Pj ℱj Z
      C.lowerPush C.upperPush XB τ C.lifetime_isStoppingTime hNullJ C.adapted
      C.lowerPush_adapted C.upperPush_adapted (tilt 0).adapted C.continuous_live
      C.regulator_continuous_live hBc TQ hAC hSurvive
      (fun j k hj => hCoherent j k (Nat.cast_le.mpr hj))
      (fun k => (tilt k).brownian) (fun k => (tilt k).coordinate_increment_indep)
      (fun k => (tilt k).vector_increment_indep) hDrivers hLower A
      (fun k => ⟨(hPush k).1,(hPush k).2⟩)
      (fun k => (hPhysicalQ k).mono fun _ hp t ht => (hp t ht).2.2.1)
  let _ : IsProbabilityMeasure ν := hν
  let Wr := reflectedPathValues Z C.lowerPush C.upperPush XB
  have hFm (k : ℕ) : Measurable (F k) := (hF k).mono (ℱj.le _) le_rfl
  have hEq (k : ℕ) : ∀ᵐ ω ∂TQ k, ∀ t : Iic (k : ℝ≥0), F k ω t = Wr t ω := by
    filter_upwards [(hAC k).ae_le hWindow,hSurvive k] with ω hw hs t
    exact hw k hs t
  have hDist (k : ℕ) : IdentDistrib (F k) (ContinuousPathHorizon.restrict k) (TQ k) ν :=
    ⟨(hFm k).aemeasurable,(measurable_restrict k).aemeasurable,(hLaw k).symm⟩
  have hCarrier : IsLocallyClosed Phys :=
    interlacingLiveSet_isLocallyClosed (isClosed_greaterYInterlacing (m+1))
      isClosed_Icc.isLocallyClosed isClosed_Icc.isLocallyClosed
  have hPhys : ∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ Phys :=
    ae_all_time_mem_locallyClosed_of_windows TQ Wr F hEq hDist
      (hCarrier.preimage continuous_fst) hPhysicalQ
  have hInitial : Pj.map (liveCarrierPath z₀ Z 0) = Λh h x₀ := by
    have he₁ : liveCarrierPath z₀ Z 0 = fun ω : Ξ => ω.1.pair := by
      funext ω
      apply Subtype.ext
      have hp : Z 0 ω = ω.1.pair.val :=
        (C.initial ω).trans (Prod.ext ω.1.upper_eq.symm rfl)
      exact (liveCarrierPath_coe_of_mem z₀ Z 0 ω (by
        rw [Real.toNNReal_zero,hp]
        exact ω.1.pair.property)).trans (by simpa only [Real.toNNReal_zero] using hp)
    rw [he₁]
    exact hStart.2.map_eq
  obtain ⟨hRead,hI,M,hJ,hM,hMarkov⟩ := canonicalJointDoobMarkov_of_fixedTime_horizons
    hS z₀ (fun z : V => z.1) measurable_fst Pj ℱj Wr Z (fun _ _ => rfl) τ
    C.lifetime_isStoppingTime C.adapted C.fixedTime_live Q hK₀ hKAdd
    hf hfm hfp e he₀ he heAdd hEig (C.killed z₀) C.lifetime_pos ν F hFm hLaw hEq
  have hFD := markovFDD_of_natural_markov ν _ _ M hMarkov
  rw [hI,hInitial] at hFD
  have hReadout := greaterYTwoRegular_source_markovReadout B hB ℱ hBa hind S
    hNull hcross hjoint hInd R Lb hb rate h hh hPos hNormalizer hEigen x₀ z₀ ν M hM hFD hRead
  obtain ⟨_,_,hUpper,hΛ,hInter,_,hFibre⟩ := greaterYTwoRegular_source_doobSemigroups
    B hB ℱ hBa hind S hNull hcross hjoint hInd R Lb hb rate h hh hPos hNormalizer hEigen
  let _ : IsMarkovKernel (Λh h) := hΛ
  have hSupport (a : Upper) : ∀ᵐ z ∂Λh h a, physicalUpperProjection x₀ z = a := by
    filter_upwards [hFibre a] with z hz
    exact Subtype.ext ((physicalUpperProjection_eq_of_mem x₀ z (hz ▸ a.property)).trans hz)
  have hTau (t : ℝ≥0) : MeasurableSet {ω | (t : WithTop ℝ≥0) < τ ω} :=
    ℱj.le t _ (C.lifetime_isStoppingTime.measurableSet_gt t)
  have hAdapt (t : ℝ≥0) : Measurable[ℱj t] (liveCarrierPath z₀ Z t) :=
    @liveCarrierPath_measurable_at Ξ _ (ℱj t) _ _ hS z₀ Z t (C.adapted t).measurable
  have hInit : Pj.map (liveCarrierPath z₀ Z 0) = Λh h ∘ₘ Measure.dirac x₀ := by
    rw [Measure.dirac_bind (Λh h).measurable]
    exact hInitial
  let Xobs (k : ℕ) (t : ℝ≥0) (ω : Ξ) :=
    physicalUpperProjection x₀ (liveCarrierPath z₀ Z (min t (k : ℝ≥0) : ℝ≥0) ω)
  have hXlaw (k : ℕ) := markovFunctions_randomKilledDoob_at_horizon Pj z₀ Z τ ℱj hTau hAdapt
    Q hK₀ hKAdd hf hfm hfp e he₀ he heAdd hEig (C.killed z₀) C.lifetime_pos
    (KXh rate h) hUpper.2.1 hUpper.1 hUpper.2.2 (Measure.dirac x₀) (Λh h)
    (physicalUpperProjection x₀) (measurable_physicalUpperProjection isOpen_Ioo x₀)
    hSupport hInter hInit (k : ℝ≥0)
  let raw : C(V,Fin (m+1) → ℝ) := ⟨fun q => q.1.1,continuous_fst.comp continuous_fst⟩
  have hXphysical (k : ℕ) (t : ℝ≥0) (ht : t ≤ (k : ℝ≥0)) :
      ∀ᵐ ω ∂TQ k, (Xobs k t ω).val = raw (F k ω ⟨t,ht⟩) := by
    filter_upwards [(hAC k).ae_le (C.fixedTime_live t),(hAC k).ae_le (hStrictFixed t),
      hSurvive k,hEq k] with ω hl hx hs heq
    have htau : (t : WithTop ℝ≥0) < τ ω := (WithTop.coe_le_coe.mpr ht).trans_lt hs
    have hz : (liveCarrierPath z₀ Z t ω).val = Z t ω :=
      (liveCarrierPath_coe_of_mem z₀ Z t ω (by simpa only [Real.toNNReal_coe] using hl htau)).trans
        (by rw [Real.toNNReal_coe])
    have hRow : (liveCarrierPath z₀ Z t ω).val.1 ∈ Upper := (congrArg Prod.fst hz).symm ▸ hx htau
    rw [show Xobs k t ω = physicalUpperProjection x₀ (liveCarrierPath z₀ Z t ω) by
      simp only [Xobs,min_eq_left ht]]
    rw [physicalUpperProjection_eq_of_mem x₀ _ hRow,hz,heq ⟨t,ht⟩]
    rfl
  let Γ := actualGreaterYTwoRegularInteriorWeightedLink (n := m+1) S.swapped
  let _ : IsSFiniteKernel Γ := actualGreaterYTwoRegularInteriorWeightedLink_isSFinite S.swapped
  have hHm : Measurable (H h) := measurable_kernelNormalizer Γ hfm
  let KX := actualFellerKMKernel (n := m+1) S.lifetime (dualInteriorRegular (E := S.swapped))
    hNull S.anchor_mem S.normalization_pos
  have hHEn (t : ℝ≥0) (x : Upper) : ∫⁻ x', H h x' ∂KX t x = e t * H h x := by
    apply kernelNormalizer_eigen_of_intertwining (KX t) (Q t) Γ hfm (e t) (hEig t)
    exact actualGreaterYTwoRegularInteriorWeightedLink_intertwining_of_closed S.swapped S.scalar
      hlu hNull Ld S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos
      t (hWeighted t)
  have hStrict := ae_canonical_upperStrict_of_actualFellerKMDoob_horizons
    S.lifetime (dualInteriorRegular (E := S.swapped)) hNull S.anchor_mem S.normalization_pos μ Pp
    (D ∘ Sum.inl) (fun i => hD (.inl i)) (fun i => hDm (.inl i))
    (hDi.precomp Sum.inl_injective) x₀ (H h) hHm hNormalizer e he₀ he heAdd hHEn ν TQ F hFm hLaw
    Wr hEq raw Xobs hXphysical (fun k => (hXlaw k).2.1) (fun k => by
      obtain ⟨hX,hMarkovX⟩ := (hXlaw k).2.2
      exact ⟨_,hX,fun _ _ => rfl,hMarkovX⟩)
  refine ⟨ν,hν,z₀,hSDER,hVInd,hDInd,hYInd,?_,hReadout⟩
  filter_upwards [hPhys,hStrict] with f hp hs t
  exact ⟨hp t,hs t⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
