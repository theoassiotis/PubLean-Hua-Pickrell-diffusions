module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYWeightedProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYBlockTerminalDensity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerUnequalKernelIntertwining

/-! Positive-measure initial projection for the opposite unequal carrier,
with the literal two exterior intervals in the lower fibre. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions

/-- Strict ordering of surviving Y removes only a null set from the source
initial fibre. Unlike the usual unequal fibre this uses both endpoint tails. -/
theorem restrict_physicalLiveYFibre_greaterY_eq {I : Set ℝ} {n : ℕ}
    (x : interiorStrictChamber I n) :
    (volume : Measure (Fin (n+1) → ℝ)).restrict (physicalLiveYFibre
      (weak := {z | greaterYInterlaces z.1 z.2}) x) = volume.restrict (greaterYInitialFibre I x.val) := by
  apply Measure.restrict_congr_set
  have hInj : ∀ᵐ y ∂(volume : Measure (Fin (n+1) → ℝ)), Injective y := by
    rw [volume_pi]
    exact ae_injective_tuple volume (n+1)
  filter_upwards [hInj] with y hy
  apply propext
  constructor
  · intro h
    exact ⟨h.1,h.2.2.2⟩
  · intro h
    exact ⟨h.1,(monotone_greaterYInterlaces_Y h.1).strictMono_of_injective hy,x.property.2,h.2⟩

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
local notation "kd_pos" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc kd_pos
local notation "mhat" => scalarScaleDensity a b c k

variable {n : ℕ}
local notation "X" => Fin (n+1) → ℝ
local notation "Y" => Fin (n+2) → ℝ
local notation "Pair" => X × Y
local notation "weak" => {z : Pair | greaterYInterlaces z.1 z.2}
local notation "ranks" => greaterYFlowRankEquiv (n+1)
local notation "rank" => greaterYRankStep (n+1)

/-- The initial dual-speed weighted block, integrated over the true lower
fibre, has the upper determinant times the terminal fibre as marginal. -/
theorem map_snd_actual_weightedGreaterYDensity_terminalInterlacing
    (hv : v ∈ I) (hL : scalarFellerLowerN a b I c k v = ⊤) (hU : scalarFellerUpperN a b I c k v = ⊤)
    {t : ℝ≥0} (ht : 0 < t) (x : X) (hx : ∀ i, x i ∈ I) (hOrder : Monotone x) :
    let ν := terminalInterlacingVolume weak I
    let μ : Measure Y := volume.restrict (greaterYInitialFibre I x)
    let q := fun yz => (∏ i, mhat (yz.1 i)) *
      diffusionBlockDensity rank (p t) (F.absorbedRealCDF t) (phat t) mhat x yz.2.1 yz.1 yz.2.2
    Measure.map Prod.snd ((μ.prod ν).withDensity (fun yz => ENNReal.ofReal (q yz))) =
      ν.withDensity (fun z => ENNReal.ofReal ((∏ i, mhat (z.2 i)) * determinantKernel (p t) x z.1)) := by
  intro ν μ q
  let W : Set Pair := {z | Sum.elim z.1 z.2 ∘ ranks ∈ interiorStrictChamber I (2*(n+1)+1)}
  let J := greaterYInitialFibre I x
  let S := J ×ˢ W
  have hY : MeasurableSet J := measurableSet_greaterYInitialFibre R.isOpen.measurableSet x
  have hRank : Continuous (fun z : Pair => Sum.elim z.1 z.2 ∘ ranks) := by
    apply continuous_pi
    intro i
    cases h : ranks i with
    | inl j =>
      simpa only [Function.comp_apply,Function.comp_def,h,Sum.elim_inl] using
        (continuous_apply j).comp (continuous_fst : Continuous (Prod.fst : Pair → X))
    | inr j =>
      simpa only [Function.comp_apply,Function.comp_def,h,Sum.elim_inr] using
        (continuous_apply j).comp (continuous_snd : Continuous (Prod.snd : Pair → Y))
  have hW : MeasurableSet W := (isOpen_interiorStrictChamber R.isOpen (2*(n+1)+1)).measurableSet.preimage hRank.measurable
  have hS : MeasurableSet S := hY.prod hW
  have hTerm (z : Pair) (hz : z ∈ W) :
      (∀ i, z.1 i ∈ I) ∧ ∀ j, z.2 j ∈ I := by
    have h := hz.2
    exact ⟨fun i => by simpa only [Function.comp_apply,Equiv.apply_symm_apply,Sum.elim_inl] using h ((ranks).symm (.inl i)),
      fun i => by simpa only [Function.comp_apply,Equiv.apply_symm_apply,Sum.elim_inr] using h ((ranks).symm (.inr i))⟩
  have hCont : ContinuousOn q S :=
    actual_weightedBlockDensity_continuousOn_initialY_terminal F G R hNull hc hk rank ht x hx S
      (fun yz hyz => ⟨hyz.1.2,hTerm _ hyz.2⟩)
  have hQ : Measurable (S.indicator q) := by
    classical
    convert hCont.measurable_piecewise continuous_zero.continuousOn hS using 1
    funext z
    by_cases hz : z ∈ S <;> simp [hz]
  have hNonneg (z : Pair) (hz : z ∈ W) : ∀ᵐ y ∂μ, 0 ≤ q (y,z) := by
    filter_upwards [ae_restrict_mem hY] with y hy
    have h := actualGreaterYBlockDensity_nonneg_of_strict_terminal F G R hNull hc hk hv hL hU ht
      x z.1 y z.2 hx (hTerm z hz).1 hy.2 (hTerm z hz).2 hy.1 hz.1
    exact mul_nonneg (Finset.prod_nonneg (fun i _ => (scalarScaleDensity_pos a b c hk (y i)).le)) h
  have hRef : volume.restrict W = ν :=
    volume_restrict_strictRanked_eq_terminalInterlacing ranks I weak
      mem_weakChamber_iff_rankedTerminalGreaterY (fun _ hz => monotone_greaterYInterlaces_Y hz)
  rw [← hRef]
  change Measure.map Prod.snd (((volume.restrict J).prod (volume.restrict W)).withDensity _) = _
  rw [Measure.prod_restrict]
  apply map_snd_withDensity_restrict_of_terminal_fibres volume volume S W (fun _ => J)
    hS hW (fun _ _ => hY) (fun _ _ => Iff.rfl) q _ hQ hNonneg
  intro z hz
  exact integral_actual_weighted_greaterYDensity F G R hNull hc hk hv hL hU ht x z.1 z.2 hx
    (hTerm z hz).1 (hTerm z hz).2 hOrder hz.1

end Stochastic.ScalarStartLaw
end InterlacingDiffusions
