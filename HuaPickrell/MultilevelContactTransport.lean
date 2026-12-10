module

public import HuaPickrell.MultilevelContactLaw
public import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartClock
import InterlacingDiffusions.Stochastic.FullMeasureTrace
import MatrixBougerol.CanonicalItoLeftSum

/-! Finite-horizon transport of Hua–Pickrell contact occupation from the
original compact pre-killing prefixes. The only measure change is the
actual finite absolutely continuous horizon tilt. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
open InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon
open InterlacingDiffusions.Stochastic.PositiveTimePathLaw
open LaguerreGeneral.Internal

namespace HuaPickrell

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]

local notation "Values" => ReflectedPathValues ι κ
local notation "Bundle" => C(Time, Values)
local notation "Positions" => (ι → ℝ) × (κ → ℝ)

/-- The literal bracket occupation on the original two physical rows. -/
def rawHorizonContactOccupation (a₀ : ℝ → ℝ) (Z : Time → Ω → Positions)
    (q : Ω → Time) (i : ι) (j : κ) (n : ℕ) (ω : Ω) : ℝ :=
  ∫ r in Ioc (0 : ℝ) (q ω : ℝ),
    softAbsoluteCurvature (1 / (n+1 : ℝ))
      ((Z r.toNNReal ω).1 i - (Z r.toNNReal ω).2 j) *
        (2 * a₀ ((Z r.toNNReal ω).1 i) + 2 * a₀ ((Z r.toNNReal ω).2 j))

/-- Convergence on the compact clocks, then the absolutely continuous tilt
and the equal horizon law, identify any measurable prefix payoff. -/
theorem tendstoInMeasure_of_compact_horizon_readouts
    {P Q : Measure Ω} [IsFiniteMeasure Q] (hAC : Q ≪ P)
    (clocks : ℕ → Ω → Time) (hm : ∀ j, Measurable (clocks j))
    (T : Time) (hCov : ∀ᵐ ω ∂Q, ∀ᶠ j in atTop, T ≤ clocks j ω)
    (ν : Measure Bundle) (M : ℕ) (F : Ω → Segment Values M) (hF : Measurable F)
    (hTM : T ≤ M) (hLaw : ν.map (restrict M) = Q.map F)
    (f : ℕ → Bundle → ℝ) (g : Bundle → ℝ) (hf : ∀ j, Measurable (f j)) (hg : Measurable g)
    (hfPrefix : ∀ j (p p' : Bundle), EqOn p p' (Iic T) → f j p = f j p')
    (hgPrefix : ∀ (p p' : Bundle), EqOn p p' (Iic T) → g p = g p')
    (raw : ℕ → ℕ → Ω → ℝ) (rawPush : ℕ → Ω → ℝ)
    (hStage : ∀ k, (∀ j, AEStronglyMeasurable (raw k j) P) ∧
      TendstoInMeasure P (raw k) atTop (rawPush k))
    (hAgree : ∀ᵐ ω ∂Q, ∀ k, T ≤ clocks k ω →
      g (extendByConstant (M : Time) (F ω)) = rawPush k ω ∧
      ∀ j, f j (extendByConstant (M : Time) (F ω)) = raw k j ω) :
    TendstoInMeasure ν f atTop g := by
  let extend := extendByConstant (H := Values) (M : Time)
  let p : Ω → Bundle := extend ∘ F
  have hRaw (k : ℕ) : TendstoInMeasure Q (raw k) atTop (rawPush k) :=
    InterlacingDiffusions.tendstoInMeasure_of_absolutelyContinuous hAC (hStage k).1 (hStage k).2
  obtain ⟨S, hS, hSfull, hSagree⟩ := exists_measurable_full_set hAgree
  let A (k : ℕ) : Set Ω := {ω | T ≤ clocks k ω} ∩ S
  have hAmeas (k : ℕ) : MeasurableSet (A k) :=
    (measurableSet_le measurable_const (hm k)).inter hS
  have hA : ∀ᵐ ω ∂Q, ∀ᶠ k in atTop, ω ∈ A k := by
    filter_upwards [hCov, hSfull] with ω hω hωS
    exact hω.mono (fun _ hk => ⟨hk, hωS⟩)
  have hLim : TendstoInMeasure Q (fun j => f j ∘ p) atTop (g ∘ p) :=
    MatrixBougerol.CanonicalItoLeftSum.tendstoInMeasure_of_agreement_events
      _ _ raw rawPush A hAmeas hA (fun k ω hω => hSagree ω hω.2 k hω.1) hRaw
  let read : Bundle → Bundle := extend ∘ restrict M
  have hext : Measurable extend := measurable_extendByConstant _
  have hp : Measurable p := hext.comp hF
  have hread : Measurable read := hext.comp (measurable_restrict M)
  have hMaps : Q.map p = ν.map read := by
    rw [show p = extend ∘ F from rfl, show read = extend ∘ restrict M from rfl,
      ← Measure.map_map hext hF, ← Measure.map_map hext (measurable_restrict M), hLaw]
  have hBundle : IdentDistrib p read Q ν := ⟨hp.aemeasurable, hread.aemeasurable, hMaps⟩
  have hReadLim := tendstoInMeasure_of_identDistrib_bundle hBundle f hf g hg hLim
  have hEval (x : Bundle) : EqOn (read x) x (Iic T) := fun _ ht =>
    (extendByConstant_apply_of_le _ (ht.trans hTM)).trans rfl
  exact hReadLim.congr (fun n => Eventually.of_forall fun x => hfPrefix n _ _ (hEval x))
    (Eventually.of_forall fun x => hgPrefix _ _ (hEval x))

/-- Transfer the raw compact-clock limits through a finite tilted horizon.
Survival at that horizon and the increasing compact clocks make the raw
stopped quantities eventually equal the canonical readouts. -/
theorem canonicalContactOccupation_limit_of_compact_horizon
    {P Q : Measure Ω} [IsFiniteMeasure Q] (hAC : Q ≪ P)
    (Z : Time → Ω → Positions) (L U : Time → Ω → ι → ℝ) (B : ι → Time → Ω → ℝ)
    (clocks : ℕ → Ω → Time) (hm : ∀ j, Measurable (clocks j))
    (T : Time) (hCov : ∀ᵐ ω ∂Q, ∀ᶠ j in atTop, T ≤ clocks j ω)
    (ν : Measure Bundle) (M : ℕ) (F : Ω → Segment Values M) (hF : Measurable F)
    (hTM : T ≤ M) (hLaw : ν.map (restrict M) = Q.map F)
    (hRead : ∀ᵐ ω ∂Q, ∀ t : Iic (M : Time), F ω t = reflectedPathValues Z L U B t ω)
    (a₀ : ℝ → ℝ) (ha : Continuous a₀) (i : ι) (j : κ) (lower : Bool)
    (hStage : ∀ k, let q := fun ω => min T (clocks k ω);
      (∀ n, AEStronglyMeasurable (rawHorizonContactOccupation a₀ Z q i j n) P) ∧
      TendstoInMeasure P (rawHorizonContactOccupation a₀ Z q i j) atTop
        (fun ω => 2 * (if lower then L (q ω) ω i else U (q ω) ω i))) :
    TendstoInMeasure ν (canonicalContactOccupation a₀ (fun _ => T) i j) atTop
      (fun p => 2 * canonicalContactPush lower (fun _ => T) i p) := by
  let p : Ω → Bundle := extendByConstant (H := Values) (M : Time) ∘ F
  let q (k : ℕ) (ω : Ω) : Time := min T (clocks k ω)
  let raw (k : ℕ) := rawHorizonContactOccupation a₀ Z (q k) i j
  let rawPush (k : ℕ) (ω : Ω) := 2 * (if lower then L (q k ω) ω i else U (q k ω) ω i)
  let f := canonicalContactOccupation a₀ (fun _ => T) i j
  let g : Bundle → ℝ := fun x => 2 * canonicalContactPush lower (fun _ => T) i x
  have hfPrefix (n : ℕ) (x y : Bundle) (he : EqOn x y (Iic T)) : f n x = f n y := by
    simp only [f, canonicalContactOccupation]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    dsimp only
    rw [he (Real.toNNReal_le_iff_le_coe.mpr hr.2)]
  have hgPrefix (x y : Bundle) (he : EqOn x y (Iic T)) : g x = g y := by
    simp only [g, canonicalContactPush, he (mem_Iic.mpr le_rfl)]
  refine tendstoInMeasure_of_compact_horizon_readouts hAC clocks hm T hCov ν M F hF hTM hLaw f g
    (measurable_canonicalContactOccupation a₀ ha _ measurable_const i j)
    (measurable_const.mul (measurable_canonicalContactPush lower _ measurable_const i))
    hfPrefix hgPrefix raw rawPush hStage ?_
  filter_upwards [hRead] with ω hw k hk
  have hq : q k ω = T := min_eq_left hk
  have hr (t : Time) (ht : t ≤ T) : p ω t = reflectedPathValues Z L U B t ω :=
    (extendByConstant_apply_of_le _ (ht.trans hTM)).trans (hw ⟨t, ht.trans hTM⟩)
  change g (p ω) = rawPush k ω ∧ ∀ n, f n (p ω) = raw k n ω
  refine ⟨?_, ?_⟩
  · simp only [g, canonicalContactPush, rawPush, hq, hr T le_rfl, reflectedPathValues]
  · intro n
    unfold f canonicalContactOccupation raw rawHorizonContactOccupation
    rw [hq]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr'
    have ht : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr'.2
    dsimp only
    rw [hr _ ht]
    rfl

end HuaPickrell
