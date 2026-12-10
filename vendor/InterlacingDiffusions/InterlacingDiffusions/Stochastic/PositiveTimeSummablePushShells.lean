module

public import InterlacingDiffusions.Stochastic.PositiveTimeNetPushFinite
public import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartPayoff

/-! Summable expectations on stopped restart shells give finite
near-zero accumulation of an individual increasing regulator. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option quotPrecheck false
set_option Elab.async false

open Set Filter MeasureTheory ContinuousMap
open scoped NNReal ENNReal Topology BigOperators

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

/-- If some chart observes all sufficiently late shell increments, and
each chart has finite total expected payoff, the original monotone
push levels at the restart times have a finite lower bound. -/
theorem ae_bddBelow_of_summable_chart_push_shells
    {Ω 𝒞 : Type*} [MeasurableSpace Ω] [Countable 𝒞]
    (P : Measure Ω) (f : ℕ → Ω → ℝ)
    (hAnti : ∀ᵐ p ∂P, Antitone (fun j => f j p))
    (pay : 𝒞 → ℕ → Ω → ℝ≥0∞) (hPay : ∀ c n, Measurable (pay c n))
    (hSum : ∀ c, (∑' n, ∫⁻ p, pay c n p ∂P) < ∞)
    (hAgree : ∀ᵐ p ∂P, ∃ (c : 𝒞) (j : ℕ), ∀ n ≥ j,
      pay c n p = ENNReal.ofReal (f n p-f (n+1) p)) :
    ∀ᵐ p ∂P, BddBelow (range (fun n => f n p)) := by
  have hFinite (c : 𝒞) : ∀ᵐ p ∂P, (∑' n, pay c n p) < ∞ := by
    apply ae_lt_top (Measurable.tsum (hPay c))
    rw [lintegral_tsum (fun j => (hPay c j).aemeasurable)]
    exact (hSum c).ne
  filter_upwards [ae_all_iff.mpr hFinite,hAnti,hAgree] with p hp hf ha
  obtain ⟨c,j,hc⟩ := ha
  let C := (∑' n, pay c n p).toReal
  have hTail (n : ℕ) : ENNReal.ofReal (f j p-f (j+n) p) =
      ∑ k ∈ Finset.range n, pay c (j+k) p := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, hc (j+n) (Nat.le_add_right _ _),← ih]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hf (Nat.le_add_right _ _)))
          (sub_nonneg.mpr (hf (Nat.le_succ (j+n))))]
      congr 1
      rw [show j+(n+1) = (j+n)+1 by omega]
      ring
  have hBound (n : ℕ) : f j p-f (j+n) p ≤ C := by
    have hShift : (∑' k, pay c (j+k) p) ≤ ∑' k, pay c k p :=
      ENNReal.tsum_comp_le_tsum_of_injective (f := fun k : ℕ => j+k)
        (fun _ _ h => Nat.add_left_cancel h) (fun k => pay c k p)
    have h := ((ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (hp c).ne).mpr
      ((hTail n).trans_le ((ENNReal.sum_le_tsum _).trans hShift)))
    simpa only [C,ENNReal.toReal_ofReal (sub_nonneg.mpr (hf (Nat.le_add_right _ _)))] using h
  refine ⟨f j p-C,?_⟩
  rintro _ ⟨n,rfl⟩
  have h := hBound n
  have he : f (j+n) p ≤ f n p := hf (Nat.le_add_left _ _)
  linarith

/-- If the entire elapsed prefix is in the open chart, the capped clock
reaches the elapsed horizon. -/
theorem continuousChartExit_eq_cap_of_positive_prefix
    {E : Type*} [MetricSpace E] (sensor : C(E,ℝ)) (T : ℝ≥0) (p : C(ℝ≥0,E))
    (hOpen : ∀ t ≤ T, 0 < sensor (p t)) :
    continuousChartExit sensor T p = T := by
  apply le_antisymm (continuousChartExit_le sensor T p)
  by_contra! h
  exact lt_irrefl _ ((continuousChartExit_survives_iff sensor h p).mpr
    (fun t ht => hOpen t (ht.trans h.le)))

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "Pair" => (ι → ℝ) × (κ → ℝ)
local notation "V" => ReflectedPathValues ι κ
local notation "Tail" => C(PositiveTime,V)

/-- A stopped payoff reads the exact original shell increment once its
continuous elapsed positions stay in the open chart for the shell. -/
theorem coincidenceStoppedPushPayoff_restrictCentered_eq_of_chart
    (sensor : C(Pair,ℝ)) {r s : PositiveTime} (hrs : r.val ≤ s.val)
    (lower : Bool) (i : ι) (p : Tail)
    (hOpen : ∀ t : PositiveTime, r.val ≤ t.val → t.val ≤ s.val → 0 < sensor (p t).1) :
    coincidenceStoppedPushPayoff sensor (s.val-r.val) lower i
        (canonicalReflectedPositionPushPaths (restrictCentered r p)) =
      ENNReal.ofReal (physicalPushValue lower i (p s)-physicalPushValue lower i (p r)) := by
  let T := s.val-r.val
  let W := restrictCentered r p
  have hr : (0 : ℝ≥0) < r.val := r.property
  have hOpen' : ∀ t ≤ T, 0 < sensor (canonicalReflectedPositions W t) := by
    intro t ht
    let rt : PositiveTime := ⟨r.val+t,hr.trans_le (show r.val ≤ _ from le_self_add)⟩
    have hrt : rt.val ≤ s.val := (add_le_add le_rfl ht).trans_eq (add_tsub_cancel_of_le hrs)
    exact hOpen rt le_self_add hrt
  have hCap := continuousChartExit_eq_cap_of_positive_prefix sensor T (canonicalReflectedPositions W) hOpen'
  have he : (⟨r.val+T,hr.trans_le (show r.val ≤ _ from le_self_add)⟩ : PositiveTime) = s :=
    Subtype.ext (add_tsub_cancel_of_le hrs)
  rw [coincidenceStoppedPushPayoff_canonicalReflectedPositionPushPaths]
  change ENNReal.ofReal (physicalPushValue lower i (W (continuousChartExit sensor T
      (canonicalReflectedPositions W)))) = _
  rw [hCap]
  cases lower <;> simp [physicalPushValue,physicalPushCoordinate,W,restrictCentered,he]

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
