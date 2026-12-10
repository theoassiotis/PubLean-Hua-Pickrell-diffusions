module

public import HuaPickrell.MultilevelContactTransport
public import HuaPickrell.MultilevelRawContactCanonicalWindow

/-! The compact-horizon transport applied to the original upper and lower
prefix equations kept by the unequal killed-diffusion construction. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory
open InterlacingDiffusions.Stochastic
open InterlacingDiffusions.Stochastic.ContinuousPathHorizon
open InterlacingDiffusions.Stochastic.PositiveTimePathLaw
open HuaPickrell.ContactLocalTime

namespace HuaPickrell.Multilevel

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {ℱ : Filtration Time m} [Fintype ι] [DecidableEq ι]
  {B : (ι ⊕ Fin (n + 1)) → Time → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {Z : Time → Ω → (ι → ℝ) × (Fin (n+1) → ℝ)}
  {pL pU : Time → Ω → ι → ℝ} {τ : Ω → WithTop Time}

local notation "Drivers" => ι ⊕ Fin (n+1)
local notation "Values" => ReflectedPathValues ι (Fin (n+1))

omit [IsProbabilityMeasure P] in
private theorem rawHorizon_clocks
    (clocks : ℕ → Ω → Time)
    (hStop : ∀ j, IsStoppingTime ℱ (fun ω => (clocks j ω : WithTop Time)))
    (hMono : ∀ᵐ ω ∂P, Monotone (fun j => clocks j ω))
    (hCover : ∀ (ω : Ω) (t : Time), (t : WithTop Time) < τ ω → ∃ j, t < clocks j ω)
    {Q : Measure Ω} (hAC : Q ≪ P) (M : ℕ)
    (hAlive : ∀ᵐ ω ∂Q, ((M : Time) : WithTop Time) < τ ω) (T : Time) (hTM : T ≤ M) :
    (∀ j, Measurable (clocks j)) ∧ (∀ᵐ ω ∂Q, ∀ᶠ j in atTop, T ≤ clocks j ω) := by
  constructor
  · intro j
    simpa only [Function.comp_def, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using
      WithTop.measurable_untopA.comp (hStop j).measurable'
  · filter_upwards [hAC.ae_le hMono, hAlive] with ω hM hω
    obtain ⟨j, hj⟩ := hCover ω T ((WithTop.coe_le_coe.mpr hTM).trans_lt hω)
    exact eventually_atTop.mpr ⟨j, fun j' hj' => hj.le.trans (hM hj')⟩

/-- The actual pre-killing prefix equations imply the literal contact
occupation limit on the canonical law assembled from the tilted segments. -/
theorem canonicalContactOccupation_limit_of_twoLevelPrefixes
    (A : TwoLevelInteriorPrefixData P ℱ
      (fun i => B (.inl i)) (fun i => hB (.inl i)) (fun i => hBa (.inl i)) (fun i => hind (.inl i))
      (fun k => B (.inr k)) (fun k => hB (.inr k)) (fun k => hBa (.inr k)) (fun k => hind (.inr k))
      a b I c w Z pL pU τ)
    (hcross : ∀ i j : Drivers, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j : Drivers, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω))
        inferInstance) (ℱ s) P)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hb : Continuous b) {Q : Measure Ω} [IsFiniteMeasure Q] (hAC : Q ≪ P)
    (ν : Measure C(Time, Values)) (M : ℕ) (F : Ω → Segment Values M) (hF : Measurable F)
    (hLaw : ν.map (restrict M) = Q.map F)
    (hRead : ∀ᵐ ω ∂Q, ∀ t : Iic (M : Time),
      F ω t = reflectedPathValues Z pL pU (fun i => B (.inl i)) t ω)
    (hAlive : ∀ᵐ ω ∂Q, ((M : Time) : WithTop Time) < τ ω)
    (T : Time) (hTM : T ≤ M) (i : ι) (k : Fin (n+1)) (lower : Bool)
    (hw : (if lower then w.lower i else w.upper i) = some k) :
    TendstoInMeasure ν (canonicalContactOccupation a (fun _ => T) i k) atTop
      (fun p => 2 * canonicalContactPush lower (fun _ => T) i p) := by
  obtain ⟨hCM, hCov⟩ := rawHorizon_clocks A.clock A.clock_isStoppingTime A.clock_mono
    (fun ω t => (A.clock_covers ω t).mp) hAC M hAlive T hTM
  refine canonicalContactOccupation_limit_of_compact_horizon hAC Z pL pU (fun i => B (.inl i))
    A.clock hCM T hCov ν M F hF hTM hLaw hRead a (by unfold a; fun_prop) i k lower ?_
  intro j q
  have hq : ∀ᵐ ω ∂P, q ω ≤ A.clock j ω := Eventually.of_forall fun _ => min_le_right _ _
  have hStop : IsStoppingTime ℱ (fun ω => (q ω : WithTop Time)) := by
    simpa only [q, WithTop.coe_min] using (isStoppingTime_const ℱ T).min (A.clock_isStoppingTime j)
  have hT (ω : Ω) : q ω ≤ T := min_le_left _ _
  exact ⟨rawContactOccupation_aestronglyMeasurable A hcross hjoint j q hq hStop i k,
    rawContactOccupation_tendsto_twice_push A hcross hjoint j q i k lower hw hq hStop T hT hNull hb⟩

/-- The same finite tilted horizon carries the literal one-sided occupation
window of the two physical coordinates at the closing widths. -/
theorem canonicalRightOccupation_limit_of_twoLevelPrefixes
    (A : TwoLevelInteriorPrefixData P ℱ
      (fun i => B (.inl i)) (fun i => hB (.inl i)) (fun i => hBa (.inl i)) (fun i => hind (.inl i))
      (fun k => B (.inr k)) (fun k => hB (.inr k)) (fun k => hBa (.inr k)) (fun k => hind (.inr k))
      a b I c w Z pL pU τ)
    (hcross : ∀ i j : Drivers, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j : Drivers, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω))
        inferInstance) (ℱ s) P)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hb : Continuous b) {Q : Measure Ω} [IsFiniteMeasure Q] (hAC : Q ≪ P)
    (ν : Measure C(Time, Values)) (M : ℕ) (F : Ω → Segment Values M) (hF : Measurable F)
    (hLaw : ν.map (restrict M) = Q.map F)
    (hRead : ∀ᵐ ω ∂Q, ∀ t : Iic (M : Time),
      F ω t = reflectedPathValues Z pL pU (fun i => B (.inl i)) t ω)
    (hAlive : ∀ᵐ ω ∂Q, ((M : Time) : WithTop Time) < τ ω)
    (T : Time) (hTM : T ≤ M) (i : ι) (k : Fin (n+1)) (lower : Bool)
    (hw : (if lower then w.lower i else w.upper i) = some k) :
    TendstoInMeasure ν (fun j => canonicalRightOccupation a (fun _ => T) i k lower (width j)) atTop
      (fun p => 2 * canonicalContactPush lower (fun _ => T) i p) := by
  obtain ⟨hCM, hCov⟩ := rawHorizon_clocks A.clock A.clock_isStoppingTime A.clock_mono
    (fun ω t => (A.clock_covers ω t).mp) hAC M hAlive T hTM
  let p : Ω → C(Time, Values) := extendByConstant (H := Values) (M : Time) ∘ F
  let q (j : ℕ) (ω : Ω) : Time := min T (A.clock j ω)
  let raw (j m : ℕ) := rawRightOccupation Z (q j) i k lower (width m)
  let rawPush (j : ℕ) (ω : Ω) : ℝ := 2 * (if lower then pL (q j ω) ω i else pU (q j ω) ω i)
  let f := fun j => canonicalRightOccupation a (fun _ => T) i k lower (width j)
  let g : C(Time, Values) → ℝ := fun p => 2 * canonicalContactPush lower (fun _ => T) i p
  have hf (j : ℕ) : Measurable (f j) :=
    measurable_canonicalRightOccupation a (by unfold a; fun_prop) _ measurable_const i k lower _
  have hg : Measurable g :=
    measurable_const.mul (measurable_canonicalContactPush lower _ measurable_const i)
  have hfPrefix (j : ℕ) (x y : C(Time, Values)) (he : EqOn x y (Iic T)) : f j x = f j y :=
    canonicalRightOccupation_congr_through a T x y i k lower (width j)
      (fun _ ht => congrArg Prod.fst (he ht))
  have hgPrefix (x y : C(Time, Values)) (he : EqOn x y (Iic T)) : g x = g y := by
    simp only [g, canonicalContactPush, he (mem_Iic.mpr le_rfl)]
  refine tendstoInMeasure_of_compact_horizon_readouts hAC A.clock hCM T hCov ν M F hF hTM hLaw f g
    hf hg hfPrefix hgPrefix raw rawPush ?_ ?_
  · intro j
    have hq : ∀ᵐ ω ∂P, q j ω ≤ A.clock j ω := Eventually.of_forall fun _ => min_le_right _ _
    have hStop : IsStoppingTime ℱ (fun ω => (q j ω : WithTop Time)) := by
      simpa only [q, WithTop.coe_min] using (isStoppingTime_const ℱ T).min (A.clock_isStoppingTime j)
    have hT (ω : Ω) : q j ω ≤ T := min_le_left _ _
    exact ⟨fun m => rawRightOccupation_aestronglyMeasurable A hcross hjoint j (q j) hq (measurable_const.min (hCM j)) i k lower (width m),
      rawRightOccupation_tendsto_twice_push A hcross hjoint j (q j) i k lower hw hq hStop T hT hNull hb⟩
  · filter_upwards [hRead] with ω hω j hj
    have hq : q j ω = T := min_eq_left hj
    have hr (t : Time) (ht : t ≤ T) : p ω t = reflectedPathValues Z pL pU (fun i => B (.inl i)) t ω :=
      (extendByConstant_apply_of_le _ (ht.trans hTM)).trans (hω ⟨t, ht.trans hTM⟩)
    change g (p ω) = rawPush j ω ∧ ∀ m, f m (p ω) = raw j m ω
    refine ⟨?_, ?_⟩
    · simp only [g, canonicalContactPush, rawPush, hq, hr T le_rfl, reflectedPathValues]
    · intro m
      unfold f
      rw [← hq]
      exact canonicalRightOccupation_eq_raw_of_positions Z (q j) (p ω) ω i k lower (width m)
        (fun t ht => congrArg Prod.fst (hr t (hq ▸ ht)))

end HuaPickrell.Multilevel
