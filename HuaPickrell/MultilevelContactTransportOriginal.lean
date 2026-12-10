module

public import HuaPickrell.MultilevelContactTransportMixture
public import HuaPickrell.MultilevelExistenceJoint

/-! Read the canonical contact convergence back on the original constructed
adjacent Hua–Pickrell rows and their individual regulators. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ScalarStartLaw
open HuaPickrell.ContactLocalTime

namespace HuaPickrell.Multilevel

local notation "whole" => (univ : Set ℝ)

variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : Time → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration Time m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ r t, r ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω - B₀ r ω) inferInstance) (ℱ₀ r) P₀}
  {E : ScalarInteriorExhaustion whole 0}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {s : ℂ} {n : ℕ}
  {B : Fin (n+2) → Time → Ω → ℝ}
  {X : Time → Ω → GTPhysicalRow (n+1)} {Y : Time → Ω → GTPhysicalRow n}
  {L U : Time → Ω → GTPhysicalRow (n+1)}

/-- The contact observable of the physical gap on the original sample space
converges to twice its original push at every fixed deterministic time. -/
theorem hpAdjacentContactOccupation
    (hNull : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
    (F : LifetimeScalarKernelFamily a (drift s (n+2)) E hB₀ ℱ₀ hBa₀ hind₀)
    (G : LifetimeScalarKernelFamily a (fun x => deriv a x - drift s (n+2) x) E hB₀ ℱ₀ hBa₀ hind₀)
    {μ : Measure (GTInteriorRow whole (n+1))} [IsProbabilityMeasure μ]
    {z₀ : UnequalInitialLive whole (n+1)}
    (A : HPAdjacentCanonicalLaw P s n B X Y L U μ z₀ (hpJointTransitions hNull s n F G))
    (T : Time) (i : Fin (n+2)) (k : Fin (n+1)) (lower : Bool)
    (hw : (if lower then (InterlacingWallIndices.unequal (n+1)).lower i
      else (InterlacingWallIndices.unequal (n+1)).upper i) = some k) :
    TendstoInMeasure P (rawContactOccupation (fun t ω => (X t ω, Y t ω)) (fun _ => T) i k) atTop
      (fun ω => 2 * (if lower then L T ω i else U T ω i)) := by
  let _ : IsProbabilityMeasure (P.map A.bundle) :=
    (Measure.isProbabilityMeasure_map_iff A.measurable_bundle.aemeasurable).2 inferInstance
  have hLim := canonicalContactOccupation_limit_of_hpJointFDD hNull s n F G z₀
    (hpJointFibreLink s n ∘ₘ μ) (hpJointFibreLink_mixture_ae_strict s n μ)
    (P.map A.bundle) A.sder A.physical A.jointFDD T i k lower hw
  let f := canonicalContactOccupation a (fun _ => T) i k
  let g := fun p : GTAdjacentBundle n => 2 * canonicalContactPush lower (fun _ => T) i p
  have hBundle : IdentDistrib id A.bundle (P.map A.bundle) P := by
    refine ⟨measurable_id.aemeasurable, A.measurable_bundle.aemeasurable, ?_⟩
    rw [Measure.map_id]
  have hTransport := tendstoInMeasure_of_identDistrib_bundle hBundle f
    (measurable_canonicalContactOccupation a (by unfold a; fun_prop) (fun _ => T) measurable_const i k)
    g (measurable_const.mul (measurable_canonicalContactPush lower (fun _ => T) measurable_const i))
    (show TendstoInMeasure (P.map A.bundle) (fun j => f j ∘ id) atTop (g ∘ id) from hLim)
  refine hTransport.congr (fun j => ?_) ?_
  · filter_upwards [A.readout] with ω hω
    simp only [Function.comp_apply, f, canonicalContactOccupation, rawContactOccupation,
      LinearTraceOccupation.curvatureIntegral]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r _
    dsimp only
    rw [hω r.toNNReal]
    rfl
  · filter_upwards [A.readout] with ω hω
    simp only [Function.comp_apply, g, canonicalContactPush, hω T, reflectedPathValues]

/-- The ordinary one-sided occupation window on the original sample space
converges to twice the original push at every deterministic horizon. -/
theorem hpAdjacentRightOccupation
    (hNull : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
    (F : LifetimeScalarKernelFamily a (drift s (n+2)) E hB₀ ℱ₀ hBa₀ hind₀)
    (G : LifetimeScalarKernelFamily a (fun x => deriv a x - drift s (n+2) x) E hB₀ ℱ₀ hBa₀ hind₀)
    {μ : Measure (GTInteriorRow whole (n+1))} [IsProbabilityMeasure μ]
    {z₀ : UnequalInitialLive whole (n+1)}
    (A : HPAdjacentCanonicalLaw P s n B X Y L U μ z₀ (hpJointTransitions hNull s n F G))
    (T : Time) (i : Fin (n+2)) (k : Fin (n+1)) (lower : Bool)
    (hw : (if lower then (InterlacingWallIndices.unequal (n+1)).lower i
      else (InterlacingWallIndices.unequal (n+1)).upper i) = some k) :
    TendstoInMeasure P (fun j => rawRightOccupation (fun t ω => (X t ω, Y t ω))
      (fun _ => T) i k lower (width j)) atTop
      (fun ω => 2 * (if lower then L T ω i else U T ω i)) := by
  let _ : IsProbabilityMeasure (P.map A.bundle) :=
    (Measure.isProbabilityMeasure_map_iff A.measurable_bundle.aemeasurable).2 inferInstance
  have hLim := canonicalRightOccupation_limit_of_hpJointFDD hNull s n F G z₀
    (hpJointFibreLink s n ∘ₘ μ) (hpJointFibreLink_mixture_ae_strict s n μ)
    (P.map A.bundle) A.sder A.physical A.jointFDD T i k lower hw
  let f := fun j => canonicalRightOccupation a (fun _ => T) i k lower (width j)
  let g := fun p : GTAdjacentBundle n => 2 * canonicalContactPush lower (fun _ => T) i p
  have hBundle : IdentDistrib id A.bundle (P.map A.bundle) P := by
    refine ⟨measurable_id.aemeasurable, A.measurable_bundle.aemeasurable, ?_⟩
    rw [Measure.map_id]
  have hTransport := tendstoInMeasure_of_identDistrib_bundle hBundle f
    (fun j => measurable_canonicalRightOccupation a (by unfold a; fun_prop)
      (fun _ => T) measurable_const i k lower (width j))
    g (measurable_const.mul (measurable_canonicalContactPush lower (fun _ => T) measurable_const i))
    (show TendstoInMeasure (P.map A.bundle) (fun j => f j ∘ id) atTop (g ∘ id) from hLim)
  refine hTransport.congr (fun j => ?_) ?_
  · filter_upwards [A.readout] with ω hω
    exact canonicalRightOccupation_eq_raw_of_positions (fun t v => (X t v, Y t v))
      (fun _ => T) (A.bundle ω) ω i k lower (width j) (fun t _ => congrArg Prod.fst (hω t))
  · filter_upwards [A.readout] with ω hω
    simp only [Function.comp_apply, g, canonicalContactPush, hω T, reflectedPathValues]

/-- At arbitrary positive closing widths the original incident-wall push
is half of the normalized one-sided occupation limit. -/
theorem hpAdjacentRightOccupation_tendsto
    (hNull : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
    (F : LifetimeScalarKernelFamily a (drift s (n+2)) E hB₀ ℱ₀ hBa₀ hind₀)
    (G : LifetimeScalarKernelFamily a (fun x => deriv a x - drift s (n+2) x) E hB₀ ℱ₀ hBa₀ hind₀)
    {μ : Measure (GTInteriorRow whole (n+1))} [IsProbabilityMeasure μ]
    {z₀ : UnequalInitialLive whole (n+1)}
    (A : HPAdjacentCanonicalLaw P s n B X Y L U μ z₀ (hpJointTransitions hNull s n F G))
    (T : Time) (i : Fin (n+2)) (k : Fin (n+1)) (lower : Bool)
    (hw : (if lower then (InterlacingWallIndices.unequal (n+1)).lower i
      else (InterlacingWallIndices.unequal (n+1)).upper i) = some k) :
    TendstoInMeasure P (rawRightOccupation (fun t ω => (X t ω, Y t ω))
      (fun _ => T) i k lower) (𝓝[>] (0 : ℝ))
      (fun ω => 2 * (if lower then L T ω i else U T ω i)) := by
  let gap (t : Time) (ω : Ω) := if lower then X t ω i - Y t ω k else Y t ω k - X t ω i
  let bracket (t : Time) (ω : Ω) := 2 * a (X t ω i) + 2 * a (Y t ω k)
  have hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω i) := by
    filter_upwards [A.readout] with ω hω
    have he : (fun t => X t ω i) = fun t => (A.bundle ω t).1.1 i :=
      funext fun t => (congrArg (fun p : ReflectedPathValues (Fin (n+2)) (Fin (n+1)) => p.1.1 i) (hω t)).symm
    rw [he]
    fun_prop
  have hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω k) := by
    filter_upwards [A.readout] with ω hω
    have he : (fun t => Y t ω k) = fun t => (A.bundle ω t).1.2 k :=
      funext fun t => (congrArg (fun p : ReflectedPathValues (Fin (n+2)) (Fin (n+1)) => p.1.2 k) (hω t)).symm
    rw [he]
    fun_prop
  have hGap : ∀ᵐ ω ∂P, Continuous (fun t => gap t ω) := by
    filter_upwards [hX, hY] with ω hx hy
    cases lower <;> simp only [gap, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  have ha : Continuous a := by unfold a; fun_prop
  have hBracket : ∀ᵐ ω ∂P, Continuous (fun t => bracket t ω) := by
    filter_upwards [hX, hY] with ω hx hy
    unfold bracket
    fun_prop
  have hPos : ∀ᵐ ω ∂P, ∀ t, 0 ≤ bracket t ω := Eventually.of_forall fun ω t => by
    unfold bracket a
    positivity
  have hMeas (j : ℕ) : AEStronglyMeasurable (rawRightOccupation (fun t ω => (X t ω, Y t ω))
      (fun _ => T) i k lower (width j)) P := by
    have h := (measurable_canonicalRightOccupation a ha (fun _ => T) measurable_const i k lower
      (width j)).comp A.measurable_bundle
    apply h.aestronglyMeasurable.congr
    filter_upwards [A.readout] with ω hω
    exact canonicalRightOccupation_eq_raw_of_positions (fun t v => (X t v, Y t v))
      (fun _ => T) (A.bundle ω) ω i k lower (width j) (fun t _ => congrArg Prod.fst (hω t))
  exact rightOccupation_tendsto_of_width gap bracket (fun _ => T) _ hGap hBracket hPos hMeas
    (hpAdjacentRightOccupation hNull F G A T i k lower hw)

end HuaPickrell.Multilevel
