module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYBlockKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualUnequalWeightedIntertwiningMeasure

/-! The signed opposite unequal determinant has nonnegative integrable
terminal rows, with the actual projection and the same terminal measure. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions

/-- Regrouping the ranked coordinates leaves the extra coordinate in Y. -/
theorem mem_weakChamber_iff_rankedTerminalGreaterY {n : ℕ} (z : Fin (2*n+1) → ℝ) :
    z ∈ weakChamber (2*n+1) ↔
      greaterYInterlaces (rankedTerminalPairEquiv (greaterYFlowRankEquiv n) z).1
        (rankedTerminalPairEquiv (greaterYFlowRankEquiv n) z).2 := by
  rw [show (rankedTerminalPairEquiv (greaterYFlowRankEquiv n) z).1 =
      (rankedTerminalPairEquiv (unequalFlowRankEquiv n) z).2 from by
        ext i; simp only [rankedTerminalPairEquiv_fst_apply,rankedTerminalPairEquiv_snd_apply]; rfl,
    show (rankedTerminalPairEquiv (greaterYFlowRankEquiv n) z).2 =
      (rankedTerminalPairEquiv (unequalFlowRankEquiv n) z).1 from by
        ext i; simp only [rankedTerminalPairEquiv_fst_apply,rankedTerminalPairEquiv_snd_apply]; rfl]
  exact mem_weakChamber_iff_rankedTerminalUnequal z

namespace Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c v : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "kd" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc kd
local notation "mhat" => scalarScaleDensity a b c k

variable {n : ℕ}
local notation "X" => Fin n → ℝ
local notation "Y" => Fin (n+1) → ℝ
local notation "Pair" => X × Y
local notation "relation" => {z : Pair | greaterYInterlaces z.1 z.2}
local notation "ranks" => greaterYFlowRankEquiv n
local notation "rank" => greaterYRankStep n
local notation "q" => diffusionBlockDensity rank
local notation "Q" => actualGreaterYFellerBlockKernel (n := n) F G R hNull hc hk
local notation "Ky" => actualFellerKMKernel (n := n+1) G R.dual hNull hc kd
local notation "Live" => GreaterYInitialLive I n
local notation "Π" => liveYProjectionKernel relation I I

/-- The actual signed determinant is nonnegative for weak interlacing
starts and strictly ranked interior terminals. -/
theorem actualGreaterYBlockDensity_nonneg_of_strict_terminal
    (hv : v ∈ I) (hL : scalarFellerLowerN a b I c k v = ⊤) (hU : scalarFellerUpperN a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (x xp : X) (y yp : Y)
    (hx : ∀ i, x i ∈ I) (hxp : ∀ i, xp i ∈ I) (hy : ∀ i, y i ∈ I) (hyp : ∀ i, yp i ∈ I)
    (hStart : greaterYInterlaces x y) (hEnd : StrictMono (Sum.elim xp yp ∘ ranks)) :
    0 ≤ q (p t) (F.absorbedRealCDF t) (phat t) mhat x xp y yp := by
  have h := actual_absorbedBlockDensity_nonneg_weak_start F G R hNull hc hk hv
    (Or.inr hL) (Or.inr hU) ranks ht x xp y yp hx hxp hy hyp (monotone_greaterYFlowRankEquiv hStart) hEnd
  have hRank : (fun i j => flowRankShift (fun k => ((ranks).symm k).val) (.inl i) (.inr j)) = rank :=
    funext fun i => funext fun j => greaterYFlowRankShift_upperRight i j
  rwa [hRank] at h

/-- The signed determinant is Lebesgue-integrable and nonnegative almost
everywhere on the literal terminal measure. -/
theorem actualGreaterYBlockDensity_nonneg_integrable
    (hv : v ∈ I) (hL : scalarFellerLowerN a b I c k v = ⊤) (hU : scalarFellerUpperN a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (x : X) (y : Y)
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) (hStart : greaterYInterlaces x y) :
    let μ := terminalInterlacingVolume relation I
    let d := fun z : Pair => q (p t) (F.absorbedRealCDF t) (phat t) mhat x z.1 y z.2
    (∀ᵐ z ∂μ, 0 ≤ d z) ∧ Integrable d μ := by
  intro μ d
  refine ⟨?_,(actual_absorbedGreaterYDensity_terminal_marginal_of_nonregular F G R hNull hc hk hv
    (Or.inr hL) (Or.inr hU) ht x y hx hy hStart).2.1⟩
  let W : Set Pair := {z | Sum.elim z.1 z.2 ∘ ranks ∈ interiorStrictChamber I (2*n+1)}
  have hW : MeasurableSet W := by
    apply (isOpen_interiorStrictChamber R.isOpen (2*n+1)).measurableSet.preimage
    apply Measurable.of_eval
    intro i
    cases h : ranks i with
    | inl j => simpa only [Function.comp_apply,Function.comp_def,h,Sum.elim_inl] using (measurable_pi_apply j).comp measurable_fst
    | inr j => simpa only [Function.comp_apply,Function.comp_def,h,Sum.elim_inr] using (measurable_pi_apply j).comp measurable_snd
  have hRef : volume.restrict W = μ :=
    volume_restrict_strictRanked_eq_terminalInterlacing ranks I relation
      mem_weakChamber_iff_rankedTerminalGreaterY (fun _ hz => monotone_greaterYInterlaces_Y hz)
  rw [← hRef]
  filter_upwards [ae_restrict_mem hW] with z hz
  have hm := hz.2
  have hxp (i : Fin n) : z.1 i ∈ I := by
    simpa only [Function.comp_apply,Equiv.apply_symm_apply,Sum.elim_inl] using hm ((ranks).symm (.inl i))
  have hyp (j : Fin (n+1)) : z.2 j ∈ I := by
    simpa only [Function.comp_apply,Equiv.apply_symm_apply,Sum.elim_inr] using hm ((ranks).symm (.inr j))
  exact actualGreaterYBlockDensity_nonneg_of_strict_terminal F G R hNull hc hk hv hL hU ht
    x z.1 y z.2 hx hxp hy hyp hStart hz.1

/-- The literal source block has mass at most one at every time, by its
projection onto the killed lower Karlin–McGregor kernel. -/
theorem actualGreaterYFellerBlockKernel_subprobability
    (hv : v ∈ I) (hL : scalarFellerLowerN a b I c k v = ⊤) (hU : scalarFellerUpperN a b I c k v = ⊤)
    (t : ℝ≥0) (z : Live) : Q t z univ ≤ 1 := by
  have hProj : Π ∘ₖ Q t = Ky t ∘ₖ Π :=
    actualGreaterYFellerBlockKernel_project_y F G R hNull hc hk hv hL hU t
  unfold liveYProjectionKernel at hProj
  rw [Kernel.deterministic_comp_eq_map,Kernel.comp_deterministic_eq_comap] at hProj
  have h := congrArg (fun K : Kernel Live (interiorStrictChamber I (n+1)) => K z univ) hProj
  rw [Kernel.map_apply _ measurable_liveYProjection,Kernel.comap_apply]
    at h
  simp only [Measure.map_apply measurable_liveYProjection MeasurableSet.univ,Set.preimage_univ] at h
  exact h.trans_le (actualFellerKMKernel_subprobability G R.dual hNull hc kd t (liveYProjection z))

/-- The checked lower projection bounds all row masses uniformly. -/
theorem actualGreaterYFellerBlockKernel_isFinite
    (hv : v ∈ I) (hL : scalarFellerLowerN a b I c k v = ⊤) (hU : scalarFellerUpperN a b I c k v = ⊤)
    (t : ℝ≥0) : IsFiniteKernel (Q t) :=
  ⟨⟨1,ENNReal.one_lt_top,actualGreaterYFellerBlockKernel_subprobability F G R hNull hc hk hv hL hU t⟩⟩

end Stochastic.ScalarStartLaw
end InterlacingDiffusions
