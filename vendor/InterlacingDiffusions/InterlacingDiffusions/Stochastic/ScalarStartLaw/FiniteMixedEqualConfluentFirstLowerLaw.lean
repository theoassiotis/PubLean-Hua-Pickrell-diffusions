module

public import InterlacingDiffusions.Kernel.CompactCdfConvergence
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedFirstLowerFibre
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualConfluentAttachPositions

/-! The first lower entrance marginal has a weak limit even before a
pathwise time-zero attachment is constructed. Its cumulative probabilities
at the interior continuity points are the literal confluent fibre ratio. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

open Set Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ContinuousPathHorizon PositiveTimePathLaw ScalarStartLaw OneWallLifetimeKernelFamily

variable {n : ℕ} {l u : ℝ}

local notation "Row" => Fin (n+1) → ℝ
local notation "Pair" => Row × Row
local notation "weak" => {z : Pair | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak (Ioo l u) (Ioo l u)
local notation "Xi" => interiorStrictChamber (Ioo l u) (n+1)
local notation "Xphysical" => interiorStrictChamber (Ioc l u) (n+1)
local notation "Tail" => C(PositiveTime,Pair)

local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace

local instance : zeroGerm.IsCountablyGenerated := by
  unfold zeroGerm
  infer_instance

private theorem measurable_firstLower : Measurable (fun p : Live => p.val.2 0) :=
  ((measurable_pi_apply 0).comp measurable_snd).comp measurable_subtype_coe

private theorem measure_firstLower_mixture_cdf
    (L : Kernel Xi Live) [IsMarkovKernel L]
    (hL : ∀ x, ∀ᵐ z ∂L x, z.val.1 = x.val)
    (joint : Measure Tail) (ν : ℝ≥0 → Measure Xi) (t : PositiveTime)
    (xRef : Xi) (zRef : Live) (M : MarkovTransitionFamily Live)
    (hFDD : HasEntranceFiniteDimensionalLaws joint (observe (observationIn zRef id) zRef)
      (fun s => L ∘ₘ ν s) M)
    (hRead : (fun p => (observationIn zRef id (p t)).val) =ᵐ[joint] fun p => p t)
    (z : ℝ) :
    ((L ∘ₘ ν t.val).map (fun q : Live => q.val.2 0)) (Iic z) =
      ∫⁻ p, L (observationIn xRef Prod.fst (p t)) ((fun q : Live => q.val.2 0) ⁻¹' Iic z)
        ∂joint := by
  let O (p : Tail) : Live := observationIn zRef id (p t)
  let X (p : Tail) : Xi := observationIn xRef Prod.fst (p t)
  let W : Live → Xi := physicalUpperProjection xRef
  have hLiveM : MeasurableSet (Live : Set Pair) :=
    interlacingLiveSet_measurableSet (isClosed_equalInterlacing (n+1))
      isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed
  have hO : Measurable O :=
    (measurable_observationIn hLiveM zRef measurable_id).comp (ContinuousMap.measurable_eval t)
  have hX : Measurable X :=
    (measurable_observationIn (isOpen_interiorStrictChamber isOpen_Ioo _).measurableSet
      xRef measurable_fst).comp (ContinuousMap.measurable_eval t)
  have hW : Measurable W := measurable_physicalUpperProjection isOpen_Ioo xRef
  have hMapL : L.map W = Kernel.id := by
    apply Kernel.ext_fun
    intro x
    rw [Kernel.map_apply _ hW,Kernel.id_apply]
    have hSame : W =ᵐ[L x] fun _ => x := by
      filter_upwards [hL x] with v hv
      apply Subtype.ext
      exact (physicalUpperProjection_eq_of_mem xRef v (hv.symm ▸ x.property)).trans hv
    rw [Measure.map_congr hSame,Measure.map_const,measure_univ,one_smul]
    intros
    rfl
  have hTyped : joint.map O = L ∘ₘ ν t.val := by
    have he : O = observe (observationIn zRef id) zRef t.val := by
      funext p
      exact (observe_pos (observationIn zRef (id : Pair → Pair)) zRef t p).symm
    rw [he]
    simpa only [add_zero] using (hFDD t.val t.property).initial
  have hUpper : joint.map X = ν t.val := by
    have hWX : X =ᵐ[joint] W ∘ O := by
      filter_upwards [hRead] with p hp
      change observationIn xRef Prod.fst (p t) = physicalUpperProjection xRef (O p)
      unfold physicalUpperProjection observationIn
      erw [hp]
    rw [Measure.map_congr hWX,← Measure.map_map hW hO,hTyped,Measure.map_comp _ _ hW,
      hMapL,Measure.id_comp]
  let cut := (fun q : Live => q.val.2 0) ⁻¹' Iic z
  have hCut : MeasurableSet cut := measurable_firstLower measurableSet_Iic
  rw [Measure.map_apply measurable_firstLower measurableSet_Iic,
    Measure.bind_apply hCut (Kernel.aemeasurable _),← hUpper]
  exact lintegral_map (Kernel.measurable_coe _ hCut) hX

private def firstLowerCumulativeProfile (l x₀ : ℝ) (profile : ℝ → ℝ≥0∞) (z : ℝ) : ℝ≥0∞ :=
  if z < l then 0 else if x₀ < z then 1 else profile z

/-- The exact normalized fibre at strict upper starts determines a weak
first lower limit for the open-time entrance. The compactness argument
retains the correct cumulative inequalities at any possible atom. -/
theorem exists_finiteMixedEqualFirstLowerEntranceMarginal_weakLimit
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo l u)
    (L : Kernel Xi Live) [IsMarkovKernel L]
    (hL : ∀ x, ∀ᵐ z ∂L x, z.val.1 = x.val)
    (joint : Measure Tail) [IsProbabilityMeasure joint]
    (ν : ℝ≥0 → Measure Xi) (hν : ∀ t > 0, IsProbabilityMeasure (ν t))
    (xRef : Xi) (zRef : Live) (M : MarkovTransitionFamily Live)
    (hFDD : HasEntranceFiniteDimensionalLaws joint (observe (observationIn zRef id) zRef)
      (fun s => L ∘ₘ ν s) M)
    (hRead : ∀ t : PositiveTime,
      (fun p => (observationIn zRef id (p t)).val) =ᵐ[joint] fun p => p t)
    (hGeom : ∀ᵐ p ∂joint, ∀ t : PositiveTime, (p t).1 ∈ Xphysical)
    (hUpper : ∀ᵐ p ∂joint, Tendsto (fun t : PositiveTime => (p t).1)
      zeroGerm (𝓝 (fun _ => x₀)))
    (profile : ℝ → ℝ≥0∞)
    (hProfile : ∀ z ∈ Ioo l x₀, ∃ f : Row → ℝ≥0∞,
      Tendsto f (coalescingStarts (n+1) x₀) (𝓝 (profile z)) ∧
      ∀ x : Xi, z < x.val 0 → L x ((fun q : Live => q.val.2 0) ⁻¹' Iic z) = f x.val) :
    let hβ : ∀ t > 0, IsProbabilityMeasure (L ∘ₘ ν t) := fun t ht => by
      let := hν t ht
      infer_instance
    ∃ q : ProbabilityMeasure ℝ,
      Tendsto (finiteMixedEqualFirstLowerEntranceMarginal (fun s => L ∘ₘ ν s) hβ)
        zeroGerm (𝓝 q) ∧
      (∀ᵐ y ∂(q : Measure ℝ), y ∈ Icc l x₀) ∧
      (∀ z ∈ Ioo l x₀, (q : Measure ℝ) (Iio z) ≤ profile z ∧
        profile z ≤ (q : Measure ℝ) (Iic z)) := by
  intro hβ
  let μ := finiteMixedEqualFirstLowerEntranceMarginal (fun s => L ∘ₘ ν s) hβ
  let D : Set ℝ := {l}ᶜ ∩ {x₀}ᶜ
  have hD : Dense D := (dense_compl_singleton l).inter_of_isOpen_right
    (dense_compl_singleton x₀) isOpen_compl_singleton
  have hμ (t : PositiveTime) : ∀ᵐ y ∂(μ t : Measure ℝ), y ∈ Icc l u :=
    (ae_map_iff measurable_firstLower.aemeasurable measurableSet_Icc).2
      (ae_of_all _ fun q => mem_Icc_of_Ioo (q.property.2.2.2 0))
  let : NeBot zeroGerm := zeroGerm_neBot
  have hCDF (z : ℝ) (hz : z ∈ D) :
      Tendsto (fun t => (μ t : Measure ℝ) (Iic z)) zeroGerm
        (𝓝 (firstLowerCumulativeProfile l x₀ profile z)) := by
    let cut := (fun q : Live => q.val.2 0) ⁻¹' Iic z
    have hCut : MeasurableSet cut := measurable_firstLower measurableSet_Iic
    let X (t : PositiveTime) (p : Tail) := observationIn xRef Prod.fst (p t)
    have hX (t : PositiveTime) : Measurable (X t) :=
      (measurable_observationIn (isOpen_interiorStrictChamber isOpen_Ioo _).measurableSet
        xRef measurable_fst).comp (ContinuousMap.measurable_eval t)
    have hMix (t : PositiveTime) :
        (μ t : Measure ℝ) (Iic z) = ∫⁻ p, L (X t p) cut ∂joint :=
      measure_firstLower_mixture_cdf L hL joint ν t xRef zRef M hFDD (hRead t) z
    have hzL : z ≠ l := hz.1
    have hzX : z ≠ x₀ := hz.2
    rw [show (fun t => (μ t : Measure ℝ) (Iic z)) = fun t => ∫⁻ p, L (X t p) cut ∂joint
      from funext hMix]
    rw [← show (∫⁻ _ : Tail, firstLowerCumulativeProfile l x₀ profile z ∂joint) =
      firstLowerCumulativeProfile l x₀ profile z by simp]
    apply tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1)
    · exact Eventually.of_forall fun t => (Kernel.measurable_coe _ hCut).comp (hX t)
    · exact Eventually.of_forall fun t => ae_of_all _ fun p => prob_le_one
    · simp
    · filter_upwards [hGeom,hUpper] with p hp hLim
      have hInt : ∀ᶠ t in zeroGerm, (p t).1 ∈ scalarInteriorProduct (Ioo l u) (n+1) :=
        hLim.eventually ((isOpen_scalarInteriorProduct isOpen_Ioo _).mem_nhds fun _ => hx₀)
      have hStrict : Tendsto (fun t => (p t).1) zeroGerm (coalescingStarts (n+1) x₀) :=
        tendsto_nhdsWithin_iff.2 ⟨hLim, Eventually.of_forall fun t => (hp t).1⟩
      have hReadX : ∀ᶠ t in zeroGerm, (X t p).val = (p t).1 := by
        filter_upwards [hInt] with t ht
        exact observationIn_coe_of_mem xRef Prod.fst (p t) ⟨(hp t).1,ht⟩
      have hCoord := ((continuous_apply (0 : Fin (n+1))).tendsto fun _ => x₀).comp hLim
      rcases lt_or_gt_of_ne hzL with hlt | hgt
      · simp only [firstLowerCumulativeProfile,ite_eq_left hlt]
        refine tendsto_const_nhds.congr fun t => ?_
        have h0 : cut = ∅ := by
          ext q
          exact ⟨fun hq => False.elim (not_le_of_gt ((q.property.2.2.2 0).1.trans' hlt) hq),
            fun hq => False.elim hq⟩
        rw [h0,measure_empty]
      · simp only [firstLowerCumulativeProfile,ite_eq_right hgt.not_gt]
        rcases lt_or_gt_of_ne hzX with hlt | hgt'
        · simp only [ite_eq_right hlt.not_gt]
          obtain ⟨f,hf,hEq⟩ := hProfile z ⟨hgt,hlt⟩
          apply (hf.comp hStrict).congr'
          filter_upwards [hReadX,hCoord.eventually (Ioi_mem_nhds hlt)] with t ht htz
          change z < (p t).1 0 at htz
          have hzX' : z < (X t p).val 0 := ht ▸ htz
          change f (p t).1 = L (X t p) cut
          rw [hEq (X t p) hzX',ht]
        · simp only [ite_eq_left hgt']
          apply tendsto_const_nhds.congr'
          filter_upwards [hReadX,hCoord.eventually (Iio_mem_nhds hgt')] with t ht htz
          have hc : ∀ᵐ q ∂L (X t p), q ∈ cut := by
            filter_upwards [hL (X t p)] with q hq
            have hl := q.property.1.1 0
            rw [hq,ht] at hl
            exact hl.trans htz.le
          exact ((mem_ae_iff_prob_eq_one hCut).1 hc).symm
  obtain ⟨q,hq,hsupp,hCut⟩ := exists_tendsto_probabilityMeasure_of_supported_cdf
    isCompact_Icc (⟨x₀,mem_Icc_of_Ioo hx₀⟩ : Icc l u) μ hμ hD
    (firstLowerCumulativeProfile l x₀ profile) hCDF
  have hOne (z : ℝ) (hz : x₀ < z) : (q : Measure ℝ) (Iic z) = 1 := by
    have hzl := hx₀.1.trans hz
    have h := (hCut z ⟨hzl.ne',hz.ne'⟩).2
    simp only [firstLowerCumulativeProfile,ite_eq_right hzl.not_gt,ite_eq_left hz] at h
    exact le_antisymm prob_le_one h
  have hAtX : (q : Measure ℝ) (Iic x₀) = 1 := by
    apply tendsto_nhds_unique (tendsto_measure_Iic_from_right _ _)
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi x₀) (a := x₀)] with z hz
    exact (hOne z hz).symm
  have hxSupp : ∀ᵐ y ∂(q : Measure ℝ), y ∈ Iic x₀ :=
    (mem_ae_iff_prob_eq_one measurableSet_Iic).2 hAtX
  refine ⟨q,hq,hsupp.mp (hxSupp.mono fun _ hx hy => ⟨hy.1,hx⟩),?_⟩
  intro z hz
  simpa only [firstLowerCumulativeProfile,ite_eq_right hz.1.not_gt,ite_eq_right hz.2.not_gt] using
    hCut z ⟨hz.1.ne',hz.2.ne⟩

local notation "H" => actualFiniteMixedEqualNormalizer (n := n)
local notation "Λ" => actualFiniteMixedEqualNormalizedLink (n := n)

/-- For the actual finite mixed equal-size entrance, the first lower
marginal converges weakly to the law specified by the confluent Wronskian
cut ratio at its interior continuity points. -/
theorem exists_actualFiniteMixedEqualFirstLowerEntranceMarginal_weakLimit
    {a b : ℝ → ℝ} (R : ScalarDiffusionRegularOn a b (Ioo l u))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo l u)
    (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hH : ∀ x : Xi, 0 < H R h x ∧ H R h x < ∞)
    (g : Fin (n+1) → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hDet : ∀ x : Xi, ENNReal.ofReal (evaluationDeterminant g x.val) = H R h x)
    (joint : Measure Tail) [IsProbabilityMeasure joint]
    (ν : ℝ≥0 → Measure Xi) (hν : ∀ t > 0, IsProbabilityMeasure (ν t))
    (xRef : Xi) (zRef : Live) (M : MarkovTransitionFamily Live)
    (hFDD : HasEntranceFiniteDimensionalLaws joint (observe (observationIn zRef id) zRef)
      (fun s => Λ R h ∘ₘ ν s) M)
    (hRead : ∀ t : PositiveTime,
      (fun p => (observationIn zRef id (p t)).val) =ᵐ[joint] fun p => p t)
    (hGeom : ∀ᵐ p ∂joint, ∀ t : PositiveTime, (p t).1 ∈ Xphysical)
    (hUpper : ∀ᵐ p ∂joint, Tendsto (fun t : PositiveTime => (p t).1)
      zeroGerm (𝓝 (fun _ => x₀))) :
    ∃ (hβ : ∀ t > 0, IsProbabilityMeasure (Λ R h ∘ₘ ν t))
      (q : ProbabilityMeasure ℝ),
      Tendsto (finiteMixedEqualFirstLowerEntranceMarginal (fun s => Λ R h ∘ₘ ν s) hβ)
        zeroGerm (𝓝 q) ∧
      (∀ᵐ y ∂(q : Measure ℝ), y ∈ Icc l x₀) ∧
      (∀ z ∈ Ioo l x₀, (q : Measure ℝ) (Iio z) ≤
        ENNReal.ofReal (firstLowerConfluentWronskianRatio g x₀ z) ∧
        ENNReal.ofReal (firstLowerConfluentWronskianRatio g x₀ z) ≤ (q : Measure ℝ) (Iic z)) := by
  have hlu := hx₀.1.trans hx₀.2
  let c : ℝ := (l+u)/2
  have hc : c ∈ Ioo l u := by
    change l < (l+u)/2 ∧ (l+u)/2 < u
    constructor <;> linarith
  let speed := actualPhysicalDualSpeed (Ioo l u) a b c 1
  have hSpeedM : Measurable speed := measurable_actualPhysicalDualSpeed R hc 1
  have hSpeedF (z : ℝ) : speed z ≠ ∞ := actualPhysicalDualSpeed_ne_top z
  let raw : Kernel Xi Live := physicalWeightedFibreKernel R.isOpen
    (isClosed_equalInterlacing (n+1)) speed
  let : IsSFiniteKernel raw := physicalWeightedFibreKernel_isSFinite R.isOpen
    (isClosed_equalInterlacing (n+1)) hSpeedF
  let : IsMarkovKernel (Λ R h) :=
    isMarkovKernel_normalizedLink raw (hh.comp measurable_liveYProjection) hH
  have hL (x : Xi) : ∀ᵐ v ∂Λ R h x, v.val.1 = x.val :=
    ae_normalizedPhysicalWeightedFibreKernel_upper R.isOpen
      (isClosed_equalInterlacing (n+1)) hSpeedM hSpeedF (hh.comp measurable_liveYProjection) x
  have hβ (t : ℝ≥0) (ht : 0 < t) : IsProbabilityMeasure (Λ R h ∘ₘ ν t) := by
    let := hν t ht
    infer_instance
  refine ⟨hβ, exists_finiteMixedEqualFirstLowerEntranceMarginal_weakLimit hx₀ _
    hL joint ν hν xRef zRef M hFDD hRead hGeom hUpper
      (fun z => ENNReal.ofReal (firstLowerConfluentWronskianRatio g x₀ z)) ?_⟩
  intro z hz
  let f (w : Row) := (evaluationDeterminant (fun j t => g j t + g j z) w -
    evaluationDeterminant g w) / evaluationDeterminant g w
  refine ⟨ENNReal.ofReal ∘ f, (ENNReal.continuous_ofReal.tendsto _).comp
    (tendsto_evaluationDeterminant_firstLower_cutRatio z hg hW),?_⟩
  intro x hx
  have hSet : ((Λ R h x).map (fun p : Live => p.val.2 0)) (Iic z) =
      (Λ R h x) ((fun p : Live => p.val.2 0) ⁻¹' Iic z) :=
    Measure.map_apply measurable_firstLower measurableSet_Iic
  have hcdf := actualFiniteMixedEqualNormalizedLink_firstLower_cdf R hlu h hh hH g hDet x
    ⟨hz.1,hz.2.trans hx₀.2⟩ hx
  have he : ((Λ R h x) ((fun p : Live => p.val.2 0) ⁻¹' Iic z)).toReal = f x.val := by
    rw [← hSet]
    exact hcdf
  change _ = ENNReal.ofReal (f x.val)
  calc
    _ = ENNReal.ofReal (((Λ R h x) ((fun p : Live => p.val.2 0) ⁻¹' Iic z)).toReal) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ = _ := congrArg ENNReal.ofReal he

section ActualEntrance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {A : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P) (hB := hB) (ℱ := ℱ) (hBa := hBa)
    (hind := hind) A)
  {E₁ : ScalarOneWallExhaustion (Ioo l u) false u}
  {E₂ : ScalarOneWallExhaustion (Ioo l u) true l}
  (X : OneWallLifetimeKernelFamily a b E₁ hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a A.dualDrift E₂ hB ℱ hBa hind)
  (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (Y₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind (A.swap Dₗ Dᵤ hlu))
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (RY : ScalarDiffusionRegularOn a A.dualDrift (Ioo l u))
  (DY : ScalarRegularEndpointLimits a A.dualDrift (Ioo l u) l)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (LY : ℝ≥0) (hbY : LipschitzOnWith LY A.dualDrift (Ioo l u))
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y)) ^ 2 ≤ ρ |x-y|)
  (X₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)

local notation "Kdual" => actualFiniteMixedUpperInteriorKernel (m := n+1) Y Y₀ rfl hlu
  hNull RY DY LY hbY hρ hNoise
local notation "scalarP" => X.actualFiniteMixedDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "density" => X.finiteMixedConfluentScalarDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "ref" => interiorChamberReferenceMeasure (n := n+1) volume (Ioo l u)

include F in
/-- The literal Appendix entrance and normalized first lower marginal
converge under the original determinant premises for the finite mixed
equal-size case. The resulting law is carried by the initial fibre. -/
theorem exists_finiteMixedEqualDoob_firstLowerWeakLimit_from_coincidence
    {Cd : ℝ≥0}
    (hDual : LipschitzOnWith Cd (fun z => deriv a z-b z) (Ioo l u))
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x : Xi, 0 < H R h x ∧ H R h x < ∞)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo l u) (g : Fin (n+1) → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ ((n+1)-1 : ℕ) (g j) x₀)
    (hW : derivativeDeterminant g x₀ ≠ 0)
    (hJet : ∀ t > 0, ∀ y ∈ Ioo l u,
      ContDiffAt ℝ ((n+1)-1 : ℕ) (fun z => scalarP t z y) x₀)
    (hDet : ∀ x : Xi, ENNReal.ofReal (evaluationDeterminant g x.val) = H R h x)
    (xRef : Xi) (zRef : Live) :
    let ν := confluentDoobDeterminantMeasure ref density g rate x₀
    ∃ (hβ : ∀ t > 0, IsProbabilityMeasure (Λ R h ∘ₘ ν t))
      (q : ProbabilityMeasure ℝ),
      Tendsto (finiteMixedEqualFirstLowerEntranceMarginal (fun s => Λ R h ∘ₘ ν s) hβ)
        zeroGerm (𝓝 q) ∧
      (∀ᵐ y ∂(q : Measure ℝ), y ∈ Icc l x₀) ∧
      ∀ z ∈ Ioo l x₀, (q : Measure ℝ) (Iio z) ≤
        ENNReal.ofReal (firstLowerConfluentWronskianRatio g x₀ z) ∧
        ENNReal.ofReal (firstLowerConfluentWronskianRatio g x₀ z) ≤ (q : Measure ℝ) (Iic z) := by
  intro ν
  obtain ⟨hν,κ,joint,Q,M,hκ,hjoint,hQ,hStart,hView,_hM,hRows,hTail,hFDD,_hReadRows,hRead⟩ :=
    F.exists_finiteMixedEqualDoob_continuousUpper_from_coincidence_with_readout X Y hlu Dₗ Dᵤ Y₀
      hNull R RY DY L hb LY hbY hρ hNoise X₀ hDual rate h hh hPos hEigen hH
      hx₀ g hg hW hJet hDet xRef zRef
  let : IsProbabilityMeasure joint := hjoint
  let : IsMarkovKernel κ := hκ
  have hGeom := ae_finiteMixedEqual_positiveTime_geometry κ ν joint (fun x => (hRows x).1) hTail
  have hUpper := ae_tendsto_equalUpper_at_coincidence_of_punctureLaw x₀ joint Q hStart hView
  exact exists_actualFiniteMixedEqualFirstLowerEntranceMarginal_weakLimit R hx₀ h hh hH
    g hg hW hDet joint ν hν xRef zRef M hFDD hRead
    (hGeom.mono fun _ hp t => (hp t).2) hUpper

end ActualEntrance

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
