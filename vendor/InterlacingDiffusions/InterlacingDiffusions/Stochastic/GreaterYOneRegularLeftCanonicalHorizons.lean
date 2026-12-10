module

public import InterlacingDiffusions.Stochastic.OneWallRegularCanonicalHorizon
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftDriverReflection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYSourceRanks
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftCoefficients

/-! Reflection of genuine finite horizons of the original reflected
equations, including the individual contact measures. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1400000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : Fin n → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {wall : ℝ} {isLower : Bool}
  {Z : ℝ≥0 → Ω → (Fin n → ℝ) × (Fin (n+1) → ℝ)} {T : ℝ≥0}

local notation "w" => InterlacingWallIndices.greaterY n
local notation "Zr" => (fun t ω =>
  ((fun i => -(Z t ω).1 i.rev), (fun i => -(Z t ω).2 i.rev)))
local notation "Br" => (fun i => -(B i.rev))
local notation "hBr" => (fun i => (hB i.rev).neg)
local notation "hBar" => (fun i t => (hBa i.rev t).neg)
local notation "hindr" => (fun i => indep_brownianIncrement_neg ℱ (hind i.rev))

/-- Reflect an actual horizon at the origin. The new lower contact is
the old upper contact and each original Brownian driver changes sign. -/
def ReflectedContactHorizon.reverseGreaterY
    (H : ReflectedContactHorizon P hB ℱ hBa hind a b
      (oneWallLowerContactGap w isLower wall) (oneWallUpperContactGap w isLower wall) Z T) :
    ReflectedContactHorizon P hBr ℱ hBar hindr
      (fun z => a (-z)) (fun z => -b (-z))
      (oneWallLowerContactGap w (!isLower) (-wall))
      (oneWallUpperContactGap w (!isLower) (-wall)) Zr T where
  lowerPush t ω i := H.upperPush t ω i.rev
  upperPush t ω i := H.lowerPush t ω i.rev
  lowerPush_adapted t := (continuous_pi fun (i : Fin n) => continuous_apply i.rev).comp_stronglyMeasurable
    (H.upperPush_adapted t)
  upperPush_adapted t := (continuous_pi fun (i : Fin n) => continuous_apply i.rev).comp_stronglyMeasurable
    (H.lowerPush_adapted t)
  cutoff := H.cutoff
  lo j i ω := -H.hi j i.rev ω
  hi j i ω := -H.lo j i.rev ω
  equation j i := (H.equation j i.rev).reflectSpace
  covers := by
    filter_upwards [H.covers] with ω h
    obtain ⟨j,hj,hEq⟩ := h
    refine ⟨j,hj,fun t ht i => ?_⟩
    exact ⟨congrArg Neg.neg (hEq t ht i.rev).1,(hEq t ht i.rev).2.2,(hEq t ht i.rev).2.1⟩
  contact := fun i => by
    filter_upwards [H.contact i.rev] with ω h j
    constructor
    · filter_upwards [(h j).2] with t ht
      change -(Z t ω).1 i.rev - -(Z t ω).2 i.castSucc.rev = 0
      change (Z t ω).2 i.rev.succ - (Z t ω).1 i.rev = 0 at ht
      simpa only [Fin.rev_castSucc,sub_neg_eq_add,neg_add_eq_sub] using ht
    · filter_upwards [(h j).1] with t ht
      change -(Z t ω).2 i.succ.rev - -(Z t ω).1 i.rev = 0
      change (Z t ω).1 i.rev - (Z t ω).2 i.rev.castSucc = 0 at ht
      simpa only [Fin.rev_succ,sub_neg_eq_add,neg_add_eq_sub] using ht
  physical_equation := fun i => by
    have hn (j : ℕ) := continuousLocalIto_neg_driver (hB i.rev) ℱ (hBa i.rev)
      (hind i.rev) (H.equation j i.rev).noise
      (H.equation j i.rev).noise_adapted (H.equation j i.rev).noise_continuous
    filter_upwards [H.physical_equation i.rev,ae_all_iff.mpr hn] with ω hEq hNeg j t ht
    obtain ⟨hNoise,hEq⟩ := hEq j t ht
    refine ⟨?_,?_⟩
    · dsimp only [ReflectedPrefixEquation.reflectSpace]
      simpa only [neg_neg] using hNoise
    · change -(Z t ω).1 i.rev - -(Z 0 ω).1 i.rev -
          (∫ r in Ioc (0 : ℝ) (t : ℝ), -b (- -(Z r.toNNReal ω).1 i.rev)) -
          (H.upperPush t ω i.rev - H.lowerPush t ω i.rev) = _
      simp only [neg_neg,integral_neg]
      dsimp only [ReflectedPrefixEquation.reflectSpace]
      rw [hNeg j t]
      linarith only [hEq]

@[simp] theorem ReflectedContactHorizon.reverseGreaterY_lowerPush
    (H : ReflectedContactHorizon P hB ℱ hBa hind a b
      (oneWallLowerContactGap w isLower wall) (oneWallUpperContactGap w isLower wall) Z T)
    (t : ℝ≥0) (ω : Ω) (i : Fin n) :
    H.reverseGreaterY.lowerPush t ω i = H.upperPush t ω i.rev := rfl

@[simp] theorem ReflectedContactHorizon.reverseGreaterY_upperPush
    (H : ReflectedContactHorizon P hB ℱ hBa hind a b
      (oneWallLowerContactGap w isLower wall) (oneWallUpperContactGap w isLower wall) Z T)
    (t : ℝ≥0) (ω : Ω) (i : Fin n) :
    H.reverseGreaterY.upperPush t ω i = H.lowerPush t ω i.rev := rfl

end InterlacingDiffusions.Stochastic
