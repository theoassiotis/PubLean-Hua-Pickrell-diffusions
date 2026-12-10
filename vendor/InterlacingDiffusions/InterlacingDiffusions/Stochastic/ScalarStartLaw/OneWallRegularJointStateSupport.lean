module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularNormalizedKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularRandomInitialFibre
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularContactNull

/-! Strict joint-state support of positive time regular-wall restart laws. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option quotPrecheck false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw

/-- The strict joint starts with both rows in the interior, within the
half-closed regular-wall live carrier. -/
def oneWallUnequalStrictStates (I : Set ℝ) (wall : ℝ) (n : ℕ) :
    Set (interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I) :=
  {z | z.val.1 ∈ interiorStrictChamber I (n+2) ∧ z.val.2 ∈ strictFibre z.val.1}

theorem measurableSet_oneWallUnequalStrictStates {I : Set ℝ} (hI : IsOpen I) (wall : ℝ) (n : ℕ) :
    MeasurableSet (oneWallUnequalStrictStates I wall n) := by
  let S := interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I
  have hX (i : Fin (n+2)) : Measurable (fun z : S => z.val.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_subtype_coe)
  have hY (i : Fin (n+1)) : Measurable (fun z : S => z.val.2 i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_subtype_coe)
  have hf : MeasurableSet {z : S | z.val.2 ∈ strictFibre z.val.1} := by
    have he : {z : S | z.val.2 ∈ strictFibre z.val.1} =
        ⋂ i : Fin (n+1), {z | z.val.1 i.castSucc < z.val.2 i ∧ z.val.2 i < z.val.1 i.succ} := by
      ext z
      rw [mem_iInter]
      rfl
    rw [he]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_lt (hX i.castSucc) (hY i)).inter (measurableSet_lt (hY i) (hX i.succ))
  exact ((measurable_fst.comp measurable_subtype_coe)
    (isOpen_interiorStrictChamber hI (n+2)).measurableSet).inter hf

/-- Every live strict joint state has the deterministic fibre
representation of the regular-wall restart theorem. -/
theorem exists_regularStrictFibrePair_eq_of_mem {I : Set ℝ} {wall : ℝ} {n : ℕ}
    (hI : OrdConnected I) {z : interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I}
    (hz : z ∈ oneWallUnequalStrictStates I wall n) :
    ∃ (x : interiorStrictChamber I (n+2)) (y : StrictUnequalInitialFibre x),
      regularStrictFibrePair (wall := wall) x hI y = z := by
  let x : interiorStrictChamber I (n+2) := ⟨z.val.1,hz.1⟩
  let y : StrictUnequalInitialFibre x := ⟨z.val.2,hz.2⟩
  exact ⟨x,y,Subtype.ext rfl⟩

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω - B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion I isLower wall} {E₀ : ScalarInteriorExhaustion I c}
  (X₀ : OneWallLifetimeKernelFamily a b W hB₀ ℱ₀ hB₀a hind₀)
  (Y₀ : LifetimeScalarKernelFamily a (fun r => deriv a r-b r) E₀ hB₀ ℱ₀ hB₀a hind₀)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀.val = ⊤
    else scalarFellerLowerSigma a b I c k q₀.val = ⊤)
  {n : ℕ}

variable (rate : ℝ) (h : interiorStrictChamber I (n+1) → ℝ≥0∞) (hh : Measurable h)

local notation "Live" => interlacingLiveSet (unequalInitialWeak (n+1)) (insert wall I) I
local notation "Pair" => (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)
local notation "Qh" => X₀.actualOneWallUnequalYDoobKernel (n := n) Y₀ R D hNull₀ hc hk
  L hb hρ hNoise q₀ u v huv hSigma
local notation "η" => fellerDoobEigenvalue rate

include hh in
set_option maxHeartbeats 1200000 in
/-- The actual regular-wall Doob block rows have no mass on moving-wall
contact hyperplanes at any deterministic positive time. -/
theorem actualOneWallUnequalYDoobKernel_ae_unequalCrossCoordinates
    {t : ℝ≥0} (ht : 0 < t) (z : Live) (i : Fin (n+2)) (j : Fin (n+1)) :
    ∀ᵐ r ∂Qh t (η t) h z, r.val.1 i ≠ r.val.2 j := by
  rw [X₀.actualOneWallUnequalYDoobKernel_apply Y₀ R D hNull₀ hc hk L hb hρ hNoise
    q₀ u v huv hSigma t rate h hh]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  rw [actualOneWallUnequalSemigroupKernel_pos X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise u v t ht]
  let K := X₀.actualOneWallBlockKernel Y₀ R D hNull₀ hc hk L hb hρ hNoise u v
    (unequalInitialWeak (n+1)) (isClosed_unequalInterlacing (n+1))
    (fun i j => if i.val ≤ j.val then (1 : ℝ) else 0) ⟨t,ht⟩
  change ∀ᵐ r ∂K z, r.val.1 i ≠ r.val.2 j
  have he := X₀.map_actualOneWallBlockKernel_apply Y₀ R D hNull₀ hc hk L hb hρ hNoise
    q₀ u v huv (Or.inl hSigma) (unequalInitialWeak (n+1)) (isClosed_unequalInterlacing (n+1))
    (fun i j => if i.val ≤ j.val then (1 : ℝ) else 0) ⟨t,ht⟩ z
  apply ae_of_ae_map (f := (Subtype.val : Live → Pair))
    (p := fun r : Pair => r.1 i ≠ r.2 j) measurable_subtype_coe.aemeasurable
  change ∀ᵐ r ∂(K z).map Subtype.val, r.1 i ≠ r.2 j
  change (K z).map Subtype.val = _ at he
  rw [he]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  apply ae_restrict_of_ae
  simpa only [Measure.volume_eq_prod, volume_pi] using
    ae_volume_unequalCrossCoordinates (n+2) (n+1) i j

include hh in
/-- A positive elapsed time places the full regular-wall joint state in
the strict interior support of the physical restart construction. -/
theorem actualOneWallUnequalYDoobKernel_mixture_ae_strict_jointState
    {t : ℝ≥0} (ht : 0 < t) (ν : Measure Live) :
    ∀ᵐ z ∂Qh t (η t) h ∘ₘ ν, z ∈ oneWallUnequalStrictStates I wall n := by
  apply Measure.ae_comp_of_ae_ae (measurableSet_oneWallUnequalStrictStates R.isOpen wall n)
  apply ae_of_all
  intro z
  have hTop := X₀.actualOneWallUnequalYDoobKernel_ae_upper_strictInterior Y₀ R D hNull₀ hc hk L hb hρ hNoise
    q₀ u v huv hSigma ht rate h hh z
  have hNo : ∀ᵐ r ∂Qh t (η t) h z, ∀ (i : Fin (n+2)) (j : Fin (n+1)), r.val.1 i ≠ r.val.2 j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      actualOneWallUnequalYDoobKernel_ae_unequalCrossCoordinates X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
        q₀ u v huv hSigma rate h hh ht z i j
  filter_upwards [hTop,hNo] with r hr hn
  exact ⟨hr,fun i => ⟨lt_of_le_of_ne (r.property.1 i).1 (hn i.castSucc i),
    lt_of_le_of_ne (r.property.1 i).2 (hn i.succ i).symm⟩⟩

include hh in
/-- Exact full joint Markov laws yield the usable strict carrier at each
positive deterministic restart cut. -/
theorem ae_strict_of_actualOneWallJointMarkovFiniteDimensionalLaws
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (Z : ℝ≥0 → Ω → Live) (hZ : ∀ t, Measurable (Z t)) (μ : Measure Live)
    (M : MarkovTransitionFamily Live) (hM : ∀ s t, M.kernel s t = Qh (t-s) (η (t-s)) h)
    (hLaw : HasMarkovFiniteDimensionalLaws ν Z μ M) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ p ∂ν, Z t p ∈ oneWallUnequalStrictStates I wall n := by
  have htLaw : ν.map (Z t) = M.kernel 0 t ∘ₘ μ := by
    simpa [markovCylinder,markovFiniteObservationKernel,markovTimePairs,markovLastTime,observedChain]
      using hLaw [] (by simp) t (by simp) (fun _ => univ) (fun _ => MeasurableSet.univ)
  have he : ν.map (Z t) = Qh t (η t) h ∘ₘ μ := by
    rw [htLaw,hM,tsub_zero]
  apply ae_of_ae_map (p := fun z : Live => z ∈ oneWallUnequalStrictStates I wall n) (hZ t).aemeasurable
  rw [he]
  exact actualOneWallUnequalYDoobKernel_mixture_ae_strict_jointState X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
    q₀ u v huv hSigma rate h hh ht μ

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
