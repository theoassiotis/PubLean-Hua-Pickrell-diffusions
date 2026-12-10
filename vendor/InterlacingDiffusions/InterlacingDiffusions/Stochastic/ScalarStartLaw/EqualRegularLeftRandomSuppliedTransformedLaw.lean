module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftDoobContinuousCoupling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomSuppliedReadout
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomSuppliedCanonicalComparison
public import InterlacingDiffusions.Stochastic.FiniteIndependentBrownian

/-! The actual supplied absorbing-left transformed equations have the
canonical pair law, its normalized transitions and the lower posterior. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw ContinuousPathHorizon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I true wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)

variable {n : ℕ}
local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "weak" => {z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak I I
local notation "Upper" => interiorStrictChamber I (n+1)
local notation "Q" => actualAbsorbingLeftEqualInteriorKernel (n := n)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

local notation "V" => ReflectedPathValues (Fin (n+1)) (Fin (n+1))
local notation "w" => InterlacingWallIndices.equal (n+1)
local notation "Kw" => Y.actualOneWallUpperKernel (m := n+1) G R' D' hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) L hbd hρ hNoise u v
local notation "Ky" => fun t => regularInteriorUpperKernel R.isOpen (Kw t)
local notation "H" => actualAbsorbingLeftEqualNormalizer (n := n) (c := c) (k := k) R
local notation "Λ" => actualAbsorbingLeftEqualNormalizedLink (n := n) (c := c) (k := k) R
local notation "Qh" => actualAbsorbingLeftEqualJointDoobKernel (n := n) X Y G R R' D'
  hNull hc hk L hbd hρ hNoise u v
local notation "Kh" => actualAbsorbingLeftEqualUpperDoobKernel (n := n) X R hNull hc hk
local notation "Kyh" => actualAbsorbingLeftEqualLowerDoobKernel (n := n) Y G R R' D' hd hNull
  hc hk L hbd hρ hNoise q₀ u v huv

variable {Ωₛ : Type*} {mΩₛ : MeasurableSpace Ωₛ} {Pₛ : Measure Ωₛ} [IsProbabilityMeasure Pₛ]
  {Bₛ : Fin (n+1) → ℝ≥0 → Ωₛ → ℝ} {hBₛ : ∀ i, IsBrownianReal (Bₛ i) Pₛ}
  {ℱₛ : Filtration ℝ≥0 mΩₛ} {hBₛa : ∀ i, StronglyAdapted ℱₛ (Bₛ i)}
  {hindₛ : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => Bₛ i t ω-Bₛ i s ω) inferInstance) (ℱₛ s) Pₛ}

include D hd q₀ huv in
/-- A supplied transformed absorbing-left system with the prescribed
lower Doob initial and transition laws has the actual joint law and
upper-history conditional laws. Both paths retain their physical values
when a lower coordinate visits the reflecting left wall. -/
theorem suppliedAbsorbingLeftEqualDoob_markov
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (x : Upper) (rate : ℝ) (h : Upper → ℝ≥0∞) (hh : Measurable h)
    (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x' : Upper, 0 < H h x' ∧ H h x' < ∞)
    (S : SuppliedOneWallTransformedSystem Pₛ Bₛ hBₛ ℱₛ hBₛa hindₛ a b
      (insert wall I) w true wall x.val)
    (YS : ℝ≥0 → Ωₛ → Upper) (hYS : ∀ t, StronglyMeasurable (YS t))
    (hYSEq : ∀ t, (fun ω => (YS t ω).val) =ᵐ[Pₛ] fun ω => (S.lower t ω).val)
    (M : MarkovTransitionFamily Upper)
    (hLower : HasNaturalMarkovProperty Pₛ YS hYS M)
    (hLowerK : ∀ s t, s ≤ t → M.kernel s t = Kyh hSigma rate h (t-s))
    (hLowerInit : Pₛ.map (YS 0) = (Λ h x).map (liveYProjection : Live → Upper)) :
    ∃ z₀ : Live,
      HasSuppliedEqualInteriorCouplingLaws (P := Pₛ) (IX := insert wall I) (IY := insert wall I)
        x z₀ (Λ h) (Kh rate h) (Qh rate h) S.observation S.observation_measurable YS ∧
      (∀ᵐ ω ∂Pₛ, ∀ t : ℝ≥0, S.upper t ω ∈ Upper) := by
  let Pnew := Measure.pi (fun _ : ι => P)
  let Bnew : ι → ℝ≥0 → (ι → Ω) → ℝ := finiteBrownianCopy B
  let _ : IsProbabilityMeasure Pnew := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have hBm (t : ℝ≥0) : Measurable (B t) := ((hBa t).mono (ℱ.le t)).measurable
  have hBnew (i : ι) : IsBrownianReal (Bnew i) Pnew := finiteBrownianCopy_isBrownianReal P B hB i
  have hBnewm (i : ι) (t : ℝ≥0) : Measurable (Bnew i t) := (hBm t).comp (measurable_pi_apply i)
  have hBnewi : iIndepFun (fun i ω t => Bnew i t ω) Pnew := finiteBrownianCopy_iIndepFun_paths P B hBm
  obtain ⟨ν,hν,z₀,hSDER,_,hDriverν,hIndν,hPath,hLaws⟩ := actualAbsorbingLeftEqualContinuousCoupling
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv Pnew Bnew hBnew hBnewm hBnewi
    hSigma Lb hb x rate h hh hPosFin hEigen hH
  let _ : IsProbabilityMeasure ν := hν
  let speed := actualPhysicalDualSpeed I a b c k
  have hSpeedFin (r : ℝ) : speed r ≠ ∞ := actualPhysicalDualSpeed_ne_top r
  let hf : Live → ℝ≥0∞ := h ∘ liveYProjection
  let μ := StrictEqualInitialFibre.measure (x := x) R.isOpen hSpeedFin hf
  let _ : IsProbabilityMeasure μ := (absorbingLeftEqualStrictFibre_product_start Pnew R hc h hh x (hH x)).1
  let fallback : StrictEqualInitialFibre x := Classical.choice (nonempty_of_isProbabilityMeasure μ)
  let Yν (t : ℝ≥0) (f : C(ℝ≥0,V)) : Upper :=
    liveYProjection (observationIn z₀ (fun z : V => z.1) (f t))
  obtain ⟨Mν,hYν,hKν,hMarkovν⟩ := hLaws.lower_markov
  have hLaw := suppliedAbsorbingLeftEqual_pair_identDistrib_of_lowerMarkov W R D Lb hb hρ hNoise
    x fallback S ν hSDER (hPath.mono fun _ hω t => (hω t).1) hLaws.upper_initial
    YS hYS hYSEq Yν hYν hLaws.lower_observation (hLowerInit.trans hLaws.lower_initial.symm)
    M Mν (fun s t hst => (hKν s t).trans (hLowerK s t hst).symm) hLower hMarkovν hDriverν hIndν
  let _ : IsMarkovKernel (Λ h) := (actualAbsorbingLeftEqualNormalizedIntertwining
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hSigma Lb hb rate h hh hPosFin hEigen hH 0).1
  let _ (t : ℝ≥0) : IsMarkovKernel (Kh rate h t) := (actualAbsorbingLeftEqualNormalizedIntertwining
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hSigma Lb hb rate h hh hPosFin hEigen hH t).2.1
  have hPhys : ∀ᵐ ω ∂Pₛ, ∀ t, S.observation t ω ∈ interlacingLiveSet weak (insert wall I) (insert wall I) :=
    S.actual_geometry.mono fun _ hω t => by
      obtain ⟨hYrank,hYrange,hXrange,hL,hU⟩ := hω t
      exact ⟨InterlacingWallIndices.equalInterlaces_of_incidence _ _ hL hU,hYrank,
        fun i => by
          change S.upper t _ i ∈ insert wall I
          simpa only [insert_idem] using hXrange i,hYrange⟩
  refine ⟨z₀,hasSuppliedEqualInteriorCouplingLaws_of_identDistrib R.isOpen x z₀ (Λ h)
    (Kh rate h) (Qh rate h) (Kyh hSigma rate h) S.observation S.observation_measurable
    hPhys S.upper_continuous YS hYSEq ν hLaws (hPath.mono fun _ hω t => (hω t).2.1) hLaw,?_⟩
  have hUpperLaw : IdentDistrib (fun ω t => S.upper t ω) (fun (f : C(ℝ≥0,V)) t => (f t).1.1) Pₛ ν :=
    hLaw.comp (Measurable.of_eval fun t => measurable_fst.comp (measurable_pi_apply t))
  exact ae_forall_mem_open_of_identDistrib
    (fun t => measurable_fst.comp (S.observation_measurable t))
    (fun t => measurable_fst.comp (measurable_fst.comp (ContinuousMap.measurable_eval t)))
    S.upper_continuous (Eventually.of_forall fun f => (continuous_fst.comp continuous_fst).comp f.continuous)
    hUpperLaw (isOpen_interiorStrictChamber R.isOpen (n+1)) (hPath.mono fun _ hω t => (hω t).2)

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
