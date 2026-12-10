module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualRawOwnCurvature
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualTraceChartStop
public import InterlacingDiffusions.Analysis.ConvergenceChangeMeasure
public import MatrixBougerol.CanonicalItoLeftSum

/-! Finite-horizon transport of the actual mixed own-contact curvature
limit to the canonical position-and-push path. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2950000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open MatrixBougerol.CanonicalItoLeftSum (tendstoInMeasure_of_agreement_events)

namespace InterlacingDiffusions.Stochastic

namespace ContinuousPathHorizon

/-- Convergence in measure of measurable real payoffs transfers through
an equal finite-horizon law when each payoff only reads its prefix. -/
theorem tendstoInMeasure_pathPayoff_of_horizonLaw
    {Ω H : Type*} [MeasurableSpace Ω] [MetricSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure C(ℝ≥0,H)) (Q : Measure Ω)
    (M : ℕ) (F : Ω → Segment H M) (hF : Measurable F)
    (hLaw : ν.map (restrict M) = Q.map F)
    (T : ℝ≥0) (hTM : T ≤ M)
    (f : ℕ → C(ℝ≥0,H) → ℝ) (g : C(ℝ≥0,H) → ℝ)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hfPrefix : ∀ n (p q : C(ℝ≥0,H)), EqOn p q (Iic T) → f n p = f n q)
    (hgPrefix : ∀ (p q : C(ℝ≥0,H)), EqOn p q (Iic T) → g p = g q)
    (hLim : TendstoInMeasure Q (fun n ω => f n (extendByConstant (M : ℝ≥0) (F ω))) atTop
      (fun ω => g (extendByConstant (M : ℝ≥0) (F ω)))) :
    TendstoInMeasure ν f atTop g := by
  let extend := extendByConstant (H := H) (M : ℝ≥0)
  have hAgree (p : C(ℝ≥0,H)) : EqOn (extend (restrict M p)) p (Iic T) :=
    fun _ ht => (extendByConstant_apply_of_le _ (ht.trans hTM)).trans rfl
  rw [tendstoInMeasure_iff_dist] at hLim ⊢
  intro ε hε
  convert hLim ε hε using 1
  funext n
  let A := {s : Segment H M | ε ≤ dist (f n (extend s)) (g (extend s))}
  have hAE : MeasurableSet A := measurableSet_le measurable_const
    (((hf n).comp (measurable_extendByConstant _)).dist (hg.comp (measurable_extendByConstant _)))
  have hRead := congrArg (fun V : Measure (Segment H M) => V A) hLaw
  change (ν.map (restrict M)) A = (Q.map F) A at hRead
  rw [Measure.map_apply (measurable_restrict M) hAE,Measure.map_apply hF hAE] at hRead
  convert hRead using 2
  · ext p
    change (ε ≤ dist (f n p) (g p)) ↔ ε ≤ dist (f n (extend (restrict M p))) (g (extend (restrict M p)))
    rw [hfPrefix n _ _ (hAgree p),hgPrefix _ _ (hAgree p)]
  · rfl

end ContinuousPathHorizon

namespace FiniteMixedEqualRawPrefixData

open ContinuousPathHorizon PositiveTimePathLaw

variable {Ω : Type*} {m : MeasurableSpace Ω} {n : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
  {B : (Fin (n+1) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} (E : ScalarTwoRegularExtension a b l u)
  {Z : ℝ≥0 → Ω → (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)}
  {pL pU : ℝ≥0 → Ω → Fin (n+1) → ℝ} {κ : ℕ → Ω → ℝ≥0} {τ : Ω → WithTop ℝ≥0}
  (C : FiniteMixedEqualRawPrefixData P ℱ B hB hBa hind a b E.dualDrift l u Z pL pU κ τ)

local notation "Pair" => (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)
local notation "V" => ReflectedPathValues (Fin (n+1)) (Fin (n+1))
local notation "Path" => C(ℝ≥0,V)
local notation "Read" => canonicalReflectedPositionPushPaths (ι := Fin (n+1)) (κ := Fin (n+1))
local notation "w" => InterlacingWallIndices.equal (n+1)

variable
  (hcross : ∀ i k : Fin (n+1) ⊕ Fin (n+1), i ≠ k → ∀ s t, s ≤ t → IndepFun
    (fun ω => B i t ω-B i s ω) (fun ω => B k t ω-B k s ω) P)
  (hjoint : ∀ i k : Fin (n+1) ⊕ Fin (n+1), i ≠ k → ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B k t ω-B k s ω)) inferInstance) (ℱ s) P)

include E C hcross hjoint in
/-- The actual stopped canonical push is the in-probability limit of its
smooth own-gap occupation payoff under the very same horizon law.
The chart only constrains the selected upper coordinate. -/
theorem canonical_curvature_tendsto_ownPush
    {Q : Measure Ω} [IsFiniteMeasure Q] (hAC : Q ≪ P)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (sensor : C(Pair,ℝ)) (T : ℝ≥0) (lower : Bool) (i j : Fin (n+1))
    (hOwn : if lower then (w).lower i = some j else (w).upper i = some j)
    (hStart : ∀ᵐ ω ∂P, 0 ≤ sensor (Z 0 ω))
    (hChart : ∀ z, 0 ≤ sensor z → z.1 i ∈ Ioo l u)
    (ν : Measure Path) (M : ℕ) (F : Ω → Segment V M) (hF : Measurable F)
    (hTM : T ≤ M)
    (hFPath : ∀ᵐ ω ∂Q, ∀ t : Iic (M : ℝ≥0),
      F ω t = reflectedPathValues Z pL pU (fun i => B (.inl i)) t ω)
    (hLaw : ν.map (restrict M) = Q.map F)
    (hAlive : ∀ᵐ ω ∂Q, ((M : ℝ≥0) : WithTop ℝ≥0) < τ ω) :
    TendstoInMeasure ν (fun k p => (coincidenceStoppedOccupationPayoff sensor T
      (ownCurvatureCost E lower i j k) (Read p)).toReal) atTop
      (fun p => (coincidenceStoppedPushPayoff sensor T lower i (Read p)).toReal) := by
  let p (ω : Ω) := extendByConstant (H := V) (M : ℝ≥0) (F ω)
  let q (ω : Ω) := continuousChartExit sensor T (canonicalReflectedPositions (p ω))
  let f (k : ℕ) (p : Path) := (coincidenceStoppedOccupationPayoff sensor T
    (ownCurvatureCost E lower i j k) (Read p)).toReal
  let g (p : Path) := (coincidenceStoppedPushPayoff sensor T lower i (Read p)).toReal
  have hRead : Measurable (Read : Path → _) := measurable_canonicalReflectedPositionPushPaths
  have hfm (k : ℕ) : Measurable (f k) := ENNReal.measurable_toReal.comp
    ((measurable_coincidenceStoppedOccupationPayoff sensor T _ (measurable_ownCurvatureCost E lower i j k)).comp hRead)
  have hgm : Measurable g := ENNReal.measurable_toReal.comp
    ((measurable_coincidenceStoppedPushPayoff sensor T lower i).comp hRead)
  have hp : Measurable p := (measurable_extendByConstant _).comp hF
  have hqm : Measurable q := (measurable_continuousChartExit sensor T).comp
    (measurable_canonicalReflectedPositions.comp hp)
  have hPref (k) (p p' : Path) (he : EqOn p p' (Iic T)) : f k p = f k p' :=
    congrArg ENNReal.toReal (coincidenceStoppedOccupationPayoff_canonical_eq_of_prefix sensor T _ he)
  have hPref' (p p' : Path) (he : EqOn p p' (Iic T)) : g p = g p' :=
    congrArg ENNReal.toReal (coincidenceStoppedPushPayoff_canonical_eq_of_prefix sensor T lower i he)
  refine tendstoInMeasure_pathPayoff_of_horizonLaw ν Q M F hF hLaw T hTM f g hfm hgm hPref hPref' ?_
  obtain ⟨ρ,hρ,hBound,hTrace,_,hEq,_⟩ :=
    C.exists_traceChartStops_of_horizonLaw hAC hNull sensor T ν M F hF hTM hFPath hLaw hAlive
  have hρm (k : ℕ) : Measurable (ρ k) := by
    simpa only [Function.comp_def,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe] using
      WithTop.measurable_untopA.comp (hρ k).measurable'
  let G (k m : ℕ) (ω : Ω) := ∫ r in Ioc (0 : ℝ) (ρ k ω : ℝ),
    ownCurvatureRealCost E lower i j m (Z r.toNNReal ω)
  let h (k : ℕ) (ω : Ω) := if lower then pL (ρ k ω) ω i else pU (ρ k ω) ω i
  have hLocal (k : ℕ) : TendstoInMeasure Q (G k) atTop (h k) := by
    have hChart' : ∀ᵐ ω ∂P, ∀ t ≤ ρ k ω, (Z t ω).1 i ∈ Ioo l u := by
      filter_upwards [hTrace,hStart] with ω htr hz t ht
      exact hChart _ (htr hz k t ht)
    obtain ⟨hm,hLim⟩ := C.curvature_tendsto_actual_ownPush E hcross hjoint hNull k T (ρ k)
      (hρ k) (hBound k) lower i j hOwn hChart'
    exact tendstoInMeasure_of_absolutelyContinuous hAC hm hLim
  have hPath : ∀ᵐ ω ∂Q, ∀ t ≤ T, p ω t = reflectedPathValues Z pL pU (fun i => B (.inl i)) t ω := by
    filter_upwards [hFPath] with ω hω t ht
    exact (extendByConstant_apply_of_le _ (ht.trans hTM)).trans (hω ⟨t,ht.trans hTM⟩)
  have hL₀ := ae_all_iff.mpr (fun k : ℕ => (C.equation k T (.inl i)).lower_zero)
  have hU₀ := ae_all_iff.mpr (fun k : ℕ => (C.equation k T (.inl i)).upper_zero)
  have hAgree : ∀ᵐ ω ∂Q, ∀ k, ρ k ω = q ω →
      g (p ω) = h k ω ∧ ∀ m, f m (p ω) = G k m ω := by
    filter_upwards [hPath,hAC.ae_le C.upper_push_eq,hAC.ae_le hL₀,hAC.ae_le hU₀]
      with ω hp' hpPush hL hU k hk
    have ht : q ω ≤ T := continuousChartExit_le sensor T _
    have hPush := hpPush k T (ρ k ω) (hBound k ω) i
    refine ⟨?_,?_⟩
    · change (ENNReal.ofReal (physicalPushValue lower i (p ω (q ω)))).toReal = h k ω
      rw [hp' _ ht,← hk]
      cases lower
      · change (ENNReal.ofReal (pU (ρ k ω) ω i)).toReal = pU (ρ k ω) ω i
        apply ENNReal.toReal_ofReal
        rw [← hPush.2,← hU k]
        exact ((C.equation k T (.inl i)).upperPush ω).mono bot_le
      · change (ENNReal.ofReal (pL (ρ k ω) ω i)).toReal = pL (ρ k ω) ω i
        apply ENNReal.toReal_ofReal
        rw [← hPush.1,← hL k]
        exact ((C.equation k T (.inl i)).lowerPush ω).mono bot_le
    · intro m
      rw [show f m (p ω) = _ from coincidenceStoppedOccupationPayoff_toReal_ownCurvatureCost E lower i j m sensor T (p ω)]
      change (∫ r in Ioc (0 : ℝ) (q ω : ℝ), ownCurvatureRealCost E lower i j m
        (canonicalReflectedPositions (p ω) r.toNNReal)) = _
      rw [← hk]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      dsimp only
      rw [show canonicalReflectedPositions (p ω) r.toNNReal = Z r.toNNReal ω from
        congrArg Prod.fst (hp' _ ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ((hBound k ω).trans (min_le_left _ _))))]
  obtain ⟨H,hHm,hHfull,hHagree⟩ := exists_measurable_full_set hAgree
  let A (k : ℕ) := {ω | ρ k ω = q ω} ∩ H
  have hAm (k : ℕ) : MeasurableSet (A k) := (measurableSet_eq_fun (hρm k) hqm).inter hHm
  have hA : ∀ᵐ ω ∂Q, ∀ᶠ k in atTop, ω ∈ A k := by
    filter_upwards [hHfull,hEq] with ω hω he
    exact he.mono fun _ hk => ⟨hk,hω⟩
  exact tendstoInMeasure_of_agreement_events _ _ _ _ A hAm hA
    (fun k ω hω => hHagree ω hω.2 k hω.1) hLocal

end FiniteMixedEqualRawPrefixData
end InterlacingDiffusions.Stochastic
