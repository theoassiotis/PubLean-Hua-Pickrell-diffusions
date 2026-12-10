module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularRightDoobContinuousCoupling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularRightSuppliedCanonicalComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularRightSuppliedReadout
public import InterlacingDiffusions.Stochastic.FiniteIndependentBrownian

/-! Theorem 2.19 for a supplied already-transformed equal-size system
with a regular reflecting primal right endpoint. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw ContinuousPathHorizon

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ}
  {W : ScalarOneWallExhaustion I false wall} {E₀ : ScalarInteriorExhaustion I c}
  (X₀ : OneWallLifetimeKernelFamily a b W hB₀ ℱ₀ hB₀a hind₀)
  (Y₀ : LifetimeScalarKernelFamily a (fun r => deriv a r-b r) E₀ hB₀ ℱ₀ hB₀a hind₀)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hN : scalarFellerLowerN a b I c k q₀.val = ⊤)
  {n : ℕ}

local notation "Xi" => interiorStrictChamber I (n+1)
local notation "Live" => interlacingLiveSet (equalInitialWeak (n+1)) (insert wall I) I
local notation "Kdual" => actualFellerKMKernel (n := n+1) Y₀ R.dual hNull₀ hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "H" => actualEqualRightRegularNormalizer
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen
local notation "Λ" => actualEqualRightRegularNormalizedLink
  (wall := wall) (a := a) (b := b) (c := c) (k := k) (n := n) R.isOpen
local notation "Qh" => X₀.actualEqualRightRegularYDoobKernel (n := n) Y₀ R D hNull₀ hc hk
  L hb hρ hNoise q₀ u v huv hN
local notation "Ph" => X₀.actualEqualRightRegularUpperDoobKernel (n := n) Y₀ R D hNull₀ hc hk
  L hb hρ hNoise q₀ u v huv hN
local notation "Pd" => actualFellerKMDoobKernel (n := n+1) Y₀ R.dual hNull₀ hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "eff" => fellerDoobEigenvalue
local notation "w" => InterlacingWallIndices.equal (n+1)
local notation "V" => ReflectedPathValues (Fin (n+1)) (Fin (n+1))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}

/-- A supplied upper reflected solution, driven by Brownian coordinates
independent of the prescribed lower Doob process, has the actual joint law,
upper Doob transitions and lower posterior on the original sample space. -/
theorem suppliedEqualRightRegularDoob_markov
    (x : Xi) (rate : ℝ) (h : Xi → ℝ≥0∞)
    (Ly : ℝ≥0) (hyb : LipschitzOnWith Ly (fun r => deriv a r-b r) I)
    (hh : Measurable h) (hPosFin : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Kdual t y = eff rate t * h y)
    (hH : ∀ x' : Xi, 0 < H h x' ∧ H h x' < ∞)
    (S : SuppliedOneWallTransformedSystem P B hB ℱ hBa hind a b I w false wall x.val)
    (M : MarkovTransitionFamily Xi)
    (hLower : HasNaturalMarkovProperty P S.lower (fun t => (S.lower_adapted t).mono (ℱ.le t)) M)
    (hLowerK : ∀ s t, s ≤ t → M.kernel s t = Pd (t-s) (eff rate (t-s)) h)
    (hLowerInit : P.map (S.lower 0) = (Λ h x).map (liveYProjection : Live → Xi)) :
    HasSuppliedEqualRightRegularDoobLaw x (equalRightRegularFibreAnchor (wall := wall) x R hc hk h hh hH)
      (Λ h) (fun t => Ph t rate h) (fun t => Qh t (eff rate t) h) S := by
  let Rank := Fin (n+1)
  let RankPair := Rank ⊕ Rank
  let Pnew := Measure.pi (fun _ : RankPair => P₀)
  let Bnew : RankPair → ℝ≥0 → (RankPair → Ω₀) → ℝ := finiteBrownianCopy B₀
  let _ : IsProbabilityMeasure Pnew := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have hB₀m (t : ℝ≥0) : Measurable (B₀ t) := ((hB₀a t).mono (ℱ₀.le t)).measurable
  have hBnew (i : RankPair) : IsBrownianReal (Bnew i) Pnew :=
    finiteBrownianCopy_isBrownianReal P₀ B₀ hB₀ i
  have hBnewm (i : RankPair) (t : ℝ≥0) : Measurable (Bnew i t) :=
    (hB₀m t).comp (measurable_pi_apply i)
  have hBnewi : iIndepFun (fun i ω t => Bnew i t ω) Pnew :=
    finiteBrownianCopy_iIndepFun_paths P₀ B₀ hB₀m
  obtain ⟨ν,hν,hSDER,_,hDriverν,hIndν,hLiveν,hXiν,hXInit,hYInit,
    ⟨MJ,hMJ,hFDD⟩,⟨MY,hYν,hKY,hYMarkov⟩,hUpper,hPosterior⟩ :=
    actualEqualRightRegularContinuousCoupling X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise q₀ u v huv hN
      Pnew Bnew hBnew hBnewm hBnewi x rate h Ly hyb hh hPosFin hEigen hH
  let _ : IsProbabilityMeasure ν := hν
  let μ := equalRightRegularInitialFibreMeasure (wall := wall) (k := k) (a := a)
    (b := b) (c := c) x R.isOpen h
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_equalRightRegularInitialFibreMeasure (wall := wall) x R hc hk h hh hH
  let fallback : StrictEqualInitialFibre x := Classical.choice (nonempty_of_isProbabilityMeasure μ)
  let z₀ : Live := equalRightRegularFibreAnchor (wall := wall) x R hc hk h hh hH
  let Yν (t : ℝ≥0) (f : C(ℝ≥0,V)) : Xi :=
    liveYProjection (observationIn z₀ (fun z : V => z.1) (f t))
  have hLaw := suppliedEqualRightRegular_pair_identDistrib_of_lowerMarkov
    W R D L hb hρ hNoise x fallback S ν hSDER (hLiveν.mono fun _ hf t => (hf t).1) hXInit
      Yν hYν (fun t => hLiveν.mono fun _ hf => (hf t).2.2) (hLowerInit.trans hYInit.symm)
      M MY (fun s t hst => (hKY s t).trans (hLowerK s t hst).symm) hLower hYMarkov hDriverν hIndν
  let _ : IsMarkovKernel (Λ h) := actualEqualRightRegularNormalizedLink_isMarkov R.isOpen h hh hH
  let _ (t : ℝ≥0) : IsMarkovKernel (Ph t rate h) :=
    (X₀.actualEqualRightRegularWeightedDoob_intertwining Y₀ R D hNull₀ hc hk
      L hb hρ hNoise q₀ u v huv hN rate h hh hPosFin hEigen hH t).2.1
  exact hasSuppliedEqualRightRegularDoobLaw_of_identDistrib R.isOpen x z₀ (Λ h)
    (fun t => Ph t rate h) (fun t => Qh t (eff rate t) h) S ν MJ hMJ hFDD
    (hLiveν.mono fun _ hf t => (hf t).2.1) hXiν hXInit hLaw
    (fun t => (measurable_fst.comp (measurable_fst.comp (ContinuousMap.measurable_eval t))).stronglyMeasurable)
    hUpper hPosterior

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
