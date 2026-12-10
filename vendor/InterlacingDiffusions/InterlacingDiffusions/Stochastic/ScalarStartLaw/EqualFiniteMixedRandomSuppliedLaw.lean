module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedRandomSuppliedCanonicalComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftRandomSuppliedReadout

/-! Supplied finite mixed systems inherit the canonical joint and upper
Doob laws and the lower posterior on the supplied upper history. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2700000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.TwoRegularJointStage

open ScalarStartLaw ContinuousPathHorizon OneWallRegularTwoLevelStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {ℱ : Filtration ℝ≥0 mΩ}
  {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ}

local notation "Row" => (Fin (n+1) → ℝ)
local notation "Pair" => Row × Row
local notation "I" => Ioo l u
local notation "Xi" => interiorStrictChamber (Ioo l u) (n+1)
local notation "weak" => {z : Pair | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak I I
local notation "Phys" => interlacingLiveSet weak (Icc l u) (Ico l u)
local notation "ranked" => InterlacingWallIndices.equal (n+1)
local notation "V" => ReflectedPathValues (Fin (n+1)) (Fin (n+1))
local notation "CPath" => C(ℝ≥0,V)

/-- Given the prescribed lower Doob initial and transition laws, the
supplied continuous finite mixed pair has the same joint, upper and
posterior laws as the canonical pair. Lower left wall visits remain in
the physical history. -/
theorem suppliedFiniteMixedEqual_hasLaws_of_canonical
    (R : ScalarDiffusionRegularOn a b I) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b I l)
    (Dᵤ : ScalarRegularEndpointLimits a b I u)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    (x : Xi) (fallback : StrictEqualInitialFibre x) (z₀ : Live)
    (Λ : Kernel Xi Live) [IsMarkovKernel Λ]
    (KX : ℝ≥0 → Kernel Xi Xi) [∀ t, IsMarkovKernel (KX t)]
    (K : ℝ≥0 → Kernel Live Live) (KY : ℝ≥0 → Kernel Xi Xi)
    (S : SuppliedFiniteMixedTransformedSystem P B hB ℱ hBa hind a b l u x.val)
    (YS : ℝ≥0 → Ω → Xi) (hYS : ∀ t, StronglyMeasurable (YS t))
    (hLowerEq : ∀ t, (fun ω => (YS t ω).val) =ᵐ[P] S.lower t)
    (M : MarkovTransitionFamily Xi)
    (hLower : HasNaturalMarkovProperty P YS hYS M)
    (hLowerK : ∀ s t, s ≤ t → M.kernel s t = KY (t-s))
    (hLowerInit : P.map (YS 0) = (Λ x).map (liveYProjection : Live → Xi))
    (ν : Measure CPath) [IsProbabilityMeasure ν]
    (hSDER : HasCanonicalTwoRegularReflectedSDER ν a b l u ranked)
    (hDriverν : iIndepFun (fun (i : Fin (n+1)) (f : CPath) =>
      (canonicalReflectedDriver i).comp f) ν)
    (hIndν : IndepFun (fun f => canonicalReflectedDriverVector.comp f)
      (fun f => canonicalReflectedLowerRow.comp f) ν)
    (hLiveν : ∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ Phys)
    (hRankν : ∀ᵐ f ∂ν, ∀ t : ℝ≥0,
      (f t).1.1 ∈ interiorStrictChamber (Ioc l u) (n+1))
    (hLaws : HasCanonicalEqualInteriorCouplingLaws ν z₀ x Λ K KX KY) :
    HasSuppliedEqualInteriorCouplingLaws (P := P) (IX := Ioc l u) (IY := Ico l u)
      x z₀ Λ KX K S.observation S.observation_measurable YS := by
  obtain ⟨Mν,hYν,hKν,hLowerν⟩ := hLaws.lower_markov
  let Yν (t : ℝ≥0) (f : CPath) := liveYProjection
    (observationIn z₀ (fun z : V => z.1) (f t))
  have hLaw := suppliedFiniteMixedEqual_pair_identDistrib_of_lowerMarkov R hlu Dₗ Dᵤ L hb
    x fallback S ν hSDER hLiveν hLaws.upper_initial YS hYS hLowerEq Yν hYν
    hLaws.lower_observation (hLowerInit.trans hLaws.lower_initial.symm)
    M Mν (fun s t hst => (hKν s t).trans (hLowerK s t hst).symm)
    hLower hLowerν hDriverν hIndν
  let O : Set Row := {z | ∀ i, l < z i}
  have hO : IsOpen O := by
    change IsOpen {z : Row | ∀ i, l < z i}
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hUpperLaw : IdentDistrib (fun ω t => S.upper t ω)
      (fun (f : CPath) t => (f t).1.1) P ν :=
    hLaw.comp (Measurable.of_eval fun t => measurable_fst.comp (measurable_pi_apply t))
  have hAvoid : ∀ᵐ ω ∂P, ∀ t, S.upper t ω ∈ O :=
    ae_forall_mem_open_of_identDistrib
      (fun t => measurable_fst.comp (S.observation_measurable t))
      (fun t => measurable_fst.comp (measurable_fst.comp (ContinuousMap.measurable_eval t)))
      S.upper_continuous (Eventually.of_forall fun f => (continuous_fst.comp continuous_fst).comp f.continuous)
      hUpperLaw hO (hRankν.mono fun _ hf t i => ((hf t).2 i).1)
  have hPhysical : ∀ᵐ ω ∂P, ∀ t, S.observation t ω ∈ interlacingLiveSet weak (Ioc l u) (Ico l u) := by
    filter_upwards [S.physical,hAvoid] with ω h hₗ t
    obtain ⟨hWeak,hRankY,hUpper,hLower⟩ := h t
    exact ⟨hWeak,hRankY,fun i => ⟨hₗ t i,(hUpper i).2⟩,hLower⟩
  exact hasSuppliedEqualInteriorCouplingLaws_of_identDistrib
    (IX := Ioc l u) (IY := Ico l u) R.isOpen x z₀ Λ KX K KY
    S.observation S.observation_measurable hPhysical S.upper_continuous YS hLowerEq
    ν hLaws (hRankν.mono fun _ hf t => (hf t).1) hLaw

end InterlacingDiffusions.Stochastic.TwoRegularJointStage
