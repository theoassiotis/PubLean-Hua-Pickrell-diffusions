module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianDysonEntrancePositions
public import InterlacingDiffusions.Analysis.DoobL2Continuous
import Mathlib.Tactic

/-! Compact-time integrable maxima of the actual coincident Brownian physical
array. These estimates concern positions and wall gaps only, and assert no
existence or finiteness of zero-time reflection pushes. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence

lemma lowerRegulator_same_input (z : C(ℝ≥0,ℝ)) (t : ℝ≥0) : lowerRegulator z z t = 0 := by
  apply le_antisymm _ (lowerRegulator_nonneg _ _ _)
  exact lowerRegulator_le z z (fun _ => 0) monotone_const le_rfl (fun _ => by simp) t

lemma upperPath_same_input (z : C(ℝ≥0,ℝ)) (t : ℝ≥0) : upperPath z z t = z t := by
  simp only [upperPath,upperCorrection,upperRegulator,lowerRegulator_same_input,neg_zero,add_zero]

lemma lowerPath_same_input (z : C(ℝ≥0,ℝ)) (t : ℝ≥0) : lowerPath z z t = z t := by
  simp only [lowerPath,lowerRegulator_same_input,add_zero]

def constantGTInputs (c : ℝ) : ClosedGTInputs where
  path _ _ := ContinuousMap.const _ c
  initial _ _ := ⟨le_rfl,le_rfl⟩

lemma closedGTMap_constant (c : ℝ) (n : ℕ) : ∀ i t, closedGTMap (constantGTInputs c) n i t = c := by
  induction n with
  | zero => intro i t; rw [closedGTMap_bottom]; rfl
  | succ n ih =>
    intro i t
    have hw (j : Fin (n+1)) : closedGTMap (constantGTInputs c) n j = ContinuousMap.const _ c :=
      ContinuousMap.ext (fun u => ih j u)
    rw [closedGTMap_succ]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [closedUnequalReflection_zeroIndex]
      change upperPath (ContinuousMap.const _ c) (closedGTMap (constantGTInputs c) n 0) t = c
      rw [hw,upperPath_same_input]
      rfl
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [Fin.succ_last,closedUnequalReflection_last]
        change lowerPath (ContinuousMap.const _ c) (closedGTMap (constantGTInputs c) n (Fin.last n)) t = c
        rw [hw,lowerPath_same_input]
        rfl
      · rw [closedUnequalReflection_interior]
        have hb := closedWallMap_bounds ((closedGTStep (constantGTInputs c) n).interior j) t
        have hl : ((closedGTStep (constantGTInputs c) n).interior j).lower t = c := ih _ t
        have hu : ((closedGTStep (constantGTInputs c) n).interior j).upper t = c := ih _ t
        exact le_antisymm (by simpa only [hu] using hb.2) (by simpa only [hl] using hb.1)

attribute [local instance] constructedBrownianDriverMeasure_probability

/-- A common finite-valued measurable L² position dominator over every row up
to N and the entire compact horizon, derived from actual Brownian Doob bounds. -/
theorem exists_coincidentRows_L2_dominator (N : ℕ) (c : ℝ) (T : ℝ≥0) :
    ∃ W : ConstructedBrownianDriverSpace (BrownianGTDriverIndex N) → ℝ,
      Measurable W ∧ MemLp W 2 (constructedBrownianDriverMeasure (BrownianGTDriverIndex N)) ∧
      (∀ p, 0 ≤ W p) ∧
      ∀ᵐ p ∂constructedBrownianDriverMeasure (BrownianGTDriverIndex N),
        ∀ n ≤ N, ∀ i t, t ≤ T → |coincidentRow N c n t p i| ≤ W p := by
  let I := BrownianGTDriverIndex N
  let P := constructedBrownianDriverMeasure I
  let ℱ := constructedBrownianDriverFiltration I
  let B := constructedBrownianDriver I
  have hc := constructedBrownianDrivers_contract I
  have hmax (i : I) := exists_L2_maximal_dominator ℱ (B i)
    (brownian_martingale_of_filtered_indep (hc.1 i).toIsPreBrownianReal ℱ (hc.2.1 i) (hc.2.2.1 i))
    (fun t => ((hc.1 i).isGaussianProcess.hasGaussianLaw_eval t).memLp_two) (hc.1 i).cont T
  choose V hVm hV2 hV0 hV hVE using hmax
  let D : ConstructedBrownianDriverSpace I → ℝ := fun p => ∑ i, V i p
  have hDm : Measurable D := Finset.measurable_sum _ (fun i _ => hVm i)
  have hD2 : MemLp D 2 P := memLp_finsetSum _ (fun i _ => hV2 i)
  have hD0 (p) : 0 ≤ D p := Finset.sum_nonneg fun i _ => hV0 i p
  let W := fun p => |c|+(2*(N : ℝ)+1)*D p
  refine ⟨W,measurable_const.add (measurable_const.mul hDm),
    (memLp_const |c|).add (hD2.const_mul _),fun p => add_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (hD0 p)),?_⟩
  filter_upwards [coincidentInputs_ae N c,ae_all_iff.mpr hV] with p hp hVp n hn i t ht
  have hd (j : ℕ) (q : Fin (j+1)) (u : ℝ≥0) (hu : u ≤ T) :
      |(coincidentInputs N c p).path j q u - (constantGTInputs c).path j q u| ≤ D p := by
    rw [hp j q u]
    change |c+B (brownianGTDriverIndex N j q) u p-c| ≤ D p
    rw [add_sub_cancel_left,← Real.norm_eq_abs]
    exact (hVp (brownianGTDriverIndex N j q) u hu).trans
      (Finset.single_le_sum (fun a _ => hV0 a p) (Finset.mem_univ _))
  have he := closedGTMap_stability (coincidentInputs N c p) (constantGTInputs c) (hD0 p) T n
    (fun j _ q u hu => hd j q u hu) i t ht
  rw [closedGTMap_constant] at he
  change |coincidentRow N c n t p i| ≤ _
  have hnc : (n : ℝ) ≤ N := by exact_mod_cast hn
  have hsplit : |coincidentRow N c n t p i| ≤ |c|+|coincidentRow N c n t p i-c| := by
    calc
      _ = |(coincidentRow N c n t p i-c)+c| := by rw [sub_add_cancel]
      _ ≤ |coincidentRow N c n t p i-c|+|c| := abs_add_le _ _
      _ = _ := add_comm _ _
  have hcoef : (2*(n : ℝ)+1)*D p ≤ (2*(N : ℝ)+1)*D p :=
    mul_le_mul_of_nonneg_right (by linarith) (hD0 p)
  change |coincidentRow N c n t p i-c| ≤ (2*(n : ℝ)+1)*D p at he
  dsimp [W]
  linarith

def coincidentRowsDominator (N : ℕ) (c : ℝ) (T : ℝ≥0) :
    ConstructedBrownianDriverSpace (BrownianGTDriverIndex N) → ℝ :=
  (exists_coincidentRows_L2_dominator N c T).choose

lemma measurable_coincidentRowsDominator (N : ℕ) (c : ℝ) (T : ℝ≥0) :
    Measurable (coincidentRowsDominator N c T) :=
  (exists_coincidentRows_L2_dominator N c T).choose_spec.1

lemma memLp_coincidentRowsDominator (N : ℕ) (c : ℝ) (T : ℝ≥0) :
    MemLp (coincidentRowsDominator N c T) 2 (constructedBrownianDriverMeasure (BrownianGTDriverIndex N)) :=
  (exists_coincidentRows_L2_dominator N c T).choose_spec.2.1

lemma coincidentRowsDominator_nonneg (N : ℕ) (c : ℝ) (T : ℝ≥0) (p) :
    0 ≤ coincidentRowsDominator N c T p :=
  (exists_coincidentRows_L2_dominator N c T).choose_spec.2.2.1 p

lemma ae_coincidentRows_le_dominator (N : ℕ) (c : ℝ) (T : ℝ≥0) :
    ∀ᵐ p ∂constructedBrownianDriverMeasure (BrownianGTDriverIndex N),
      ∀ n ≤ N, ∀ i t, t ≤ T → |coincidentRow N c n t p i| ≤ coincidentRowsDominator N c T p :=
  (exists_coincidentRows_L2_dominator N c T).choose_spec.2.2.2

lemma integrable_coincidentRowsDominator (N : ℕ) (c : ℝ) (T : ℝ≥0) :
    Integrable (coincidentRowsDominator N c T) (constructedBrownianDriverMeasure (BrownianGTDriverIndex N)) :=
  (memLp_coincidentRowsDominator N c T).integrable (by norm_num)

/-- Countable dense samples of the actual continuous compact-time coordinate
maximum. It equals the full compact supremum, proved below. -/
def coincidentCoordinateMaximum (N : ℕ) (c : ℝ) (n : ℕ) (i : Fin (n+1)) (T : ℝ≥0)
    (p : ConstructedBrownianDriverSpace (BrownianGTDriverIndex N)) : ℝ := by
  let : Nonempty (Iic T) := ⟨⟨T,le_rfl⟩⟩
  exact ⨆ m : ℕ, |coincidentRow N c n (denseSeq (Iic T) m).val p i|

lemma measurable_coincidentCoordinateMaximum (N : ℕ) (c : ℝ) (n : ℕ) (i : Fin (n+1)) (T : ℝ≥0) :
    Measurable (coincidentCoordinateMaximum N c n i T) := by
  let : Nonempty (Iic T) := ⟨⟨T,le_rfl⟩⟩
  apply Measurable.iSup
  intro m
  simpa only [Function.comp_def,Real.norm_eq_abs] using measurable_norm.comp ((measurable_pi_apply i).comp
    (measurable_coincidentRow N c n (denseSeq (Iic T) m).val))

lemma le_coincidentCoordinateMaximum (N : ℕ) (c : ℝ) (n : ℕ) (i : Fin (n+1)) (T : ℝ≥0)
    (p : ConstructedBrownianDriverSpace (BrownianGTDriverIndex N)) (t : ℝ≥0) (ht : t ≤ T) :
    |coincidentRow N c n t p i| ≤ coincidentCoordinateMaximum N c n i T p := by
  let : Nonempty (Iic T) := ⟨⟨T,le_rfl⟩⟩
  have hc : Continuous (fun u => |coincidentRow N c n u p i|) :=
    ((continuous_apply i).comp (continuous_coincidentRow N c n p)).abs
  have hcompact : IsCompact (Iic T : Set ℝ≥0) :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).of_isClosed_subset isClosed_Iic (fun _ hu => ⟨bot_le,hu⟩)
  have hb : BddAbove (range (fun m : ℕ => |coincidentRow N c n (denseSeq (Iic T) m).val p i|)) := by
    apply (hcompact.image hc).bddAbove.mono
    rintro y ⟨m,rfl⟩
    exact ⟨_,(denseSeq (Iic T) m).property,rfl⟩
  have hclosed : IsClosed {u : Iic T | |coincidentRow N c n u.val p i| ≤ coincidentCoordinateMaximum N c n i T p} :=
    isClosed_le (hc.comp continuous_subtype_val) continuous_const
  have hrange : range (denseSeq (Iic T)) ⊆
      {u : Iic T | |coincidentRow N c n u.val p i| ≤ coincidentCoordinateMaximum N c n i T p} := by
    rintro u ⟨m,rfl⟩
    exact le_ciSup hb m
  exact closure_minimal hrange hclosed ((denseRange_denseSeq (Iic T)) ⟨t,ht⟩)

lemma coincidentCoordinateMaximum_nonneg (N : ℕ) (c : ℝ) (n : ℕ) (i : Fin (n+1)) (T : ℝ≥0) (p) :
    0 ≤ coincidentCoordinateMaximum N c n i T p :=
  (abs_nonneg _).trans (le_coincidentCoordinateMaximum N c n i T p 0 bot_le)

lemma coincidentCoordinateMaximum_eq_sSup (N : ℕ) (c : ℝ) (n : ℕ) (i : Fin (n+1)) (T : ℝ≥0) (p) :
    coincidentCoordinateMaximum N c n i T p = sSup ((fun t => |coincidentRow N c n t p i|) '' Iic T) := by
  let : Nonempty (Iic T) := ⟨⟨T,le_rfl⟩⟩
  have hc : Continuous (fun u => |coincidentRow N c n u p i|) :=
    ((continuous_apply i).comp (continuous_coincidentRow N c n p)).abs
  have hcompact : IsCompact (Iic T : Set ℝ≥0) :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).of_isClosed_subset isClosed_Iic (fun _ hu => ⟨bot_le,hu⟩)
  apply le_antisymm
  · apply ciSup_le
    intro m
    exact le_csSup (hcompact.image hc).bddAbove ⟨_,(denseSeq (Iic T) m).property,rfl⟩
  · have hne : ((fun t => |coincidentRow N c n t p i|) '' Iic T).Nonempty := ⟨|coincidentRow N c n 0 p i|,⟨(0 : ℝ≥0),(Set.mem_Iic.mpr (show (0 : ℝ≥0) ≤ T from zero_le)),rfl⟩⟩
    apply csSup_le hne
    rintro y ⟨t,ht,rfl⟩
    exact le_coincidentCoordinateMaximum N c n i T p t ht

lemma memLp_coincidentCoordinateMaximum (N : ℕ) (c : ℝ) {n : ℕ} (hn : n ≤ N)
    (i : Fin (n+1)) (T : ℝ≥0) :
    MemLp (coincidentCoordinateMaximum N c n i T) 2 (constructedBrownianDriverMeasure (BrownianGTDriverIndex N)) := by
  let : Nonempty (Iic T) := ⟨⟨T,le_rfl⟩⟩
  apply (memLp_coincidentRowsDominator N c T).mono
    (measurable_coincidentCoordinateMaximum N c n i T).aestronglyMeasurable
  filter_upwards [ae_coincidentRows_le_dominator N c T] with p hp
  rw [Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (coincidentCoordinateMaximum_nonneg N c n i T p),
    abs_of_nonneg (coincidentRowsDominator_nonneg N c T p)]
  apply ciSup_le
  intro m
  exact hp n hn i _ (denseSeq (Iic T) m).property

/-- Integrability of the actual compact-time supremum absolute coordinate. -/
lemma integrable_coincidentCoordinateMaximum (N : ℕ) (c : ℝ) {n : ℕ} (hn : n ≤ N)
    (i : Fin (n+1)) (T : ℝ≥0) :
    Integrable (coincidentCoordinateMaximum N c n i T)
      (constructedBrownianDriverMeasure (BrownianGTDriverIndex N)) :=
  (memLp_coincidentCoordinateMaximum N c hn i T).integrable (by norm_num)

lemma measurable_coincidentRow_at_random_time (N : ℕ) (c : ℝ) (n : ℕ)
    (τ : ConstructedBrownianDriverSpace (BrownianGTDriverIndex N) → ℝ≥0) (hτ : Measurable τ) :
    Measurable (fun p => coincidentRow N c n (τ p) p) :=
  (measurable_uncurry_of_continuous_of_measurable (continuous_coincidentRow N c n)
    (measurable_coincidentRow N c n)).comp (hτ.prodMk measurable_id)

lemma memLp_coincidentCoordinate_at_bounded_time (N : ℕ) (c : ℝ) {n : ℕ} (hn : n ≤ N)
    (i : Fin (n+1)) (T : ℝ≥0)
    (τ : ConstructedBrownianDriverSpace (BrownianGTDriverIndex N) → ℝ≥0)
    (hτ : Measurable τ) (hτT : ∀ p, τ p ≤ T) :
    MemLp (fun p => coincidentRow N c n (τ p) p i) 2
      (constructedBrownianDriverMeasure (BrownianGTDriverIndex N)) := by
  apply (memLp_coincidentRowsDominator N c T).mono
    ((measurable_pi_apply i).comp (measurable_coincidentRow_at_random_time N c n τ hτ)).aestronglyMeasurable
  filter_upwards [ae_coincidentRows_le_dominator N c T] with p hp
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (coincidentRowsDominator_nonneg N c T p)]
  exact hp n hn i (τ p) (hτT p)

/-- Every bounded random-time wall gap has a finite expectation controlled by
one deterministic compact-time position bound, uniformly in the random time.
Stopping times are covered by the following explicit wrapper. -/
theorem integrable_gap_at_bounded_time (N : ℕ) (c : ℝ) {n m : ℕ} (hn : n ≤ N) (hm : m ≤ N)
    (i : Fin (n+1)) (j : Fin (m+1)) (T : ℝ≥0)
    (τ : ConstructedBrownianDriverSpace (BrownianGTDriverIndex N) → ℝ≥0)
    (hτ : Measurable τ) (hτT : ∀ p, τ p ≤ T) :
    Integrable (fun p => |coincidentRow N c n (τ p) p i-coincidentRow N c m (τ p) p j|)
      (constructedBrownianDriverMeasure (BrownianGTDriverIndex N)) ∧
    (∫ p, |coincidentRow N c n (τ p) p i-coincidentRow N c m (τ p) p j|
      ∂constructedBrownianDriverMeasure (BrownianGTDriverIndex N)) ≤
        2 * ∫ p, coincidentRowsDominator N c T p ∂constructedBrownianDriverMeasure (BrownianGTDriverIndex N) := by
  let P := constructedBrownianDriverMeasure (BrownianGTDriverIndex N)
  let G := fun p => |coincidentRow N c n (τ p) p i-coincidentRow N c m (τ p) p j|
  have hGint : Integrable G P :=
    ((memLp_coincidentCoordinate_at_bounded_time N c hn i T τ hτ hτT).integrable (by norm_num)).sub
      ((memLp_coincidentCoordinate_at_bounded_time N c hm j T τ hτ hτT).integrable (by norm_num)) |>.abs
  have hbound : ∀ᵐ p ∂P, G p ≤ 2*coincidentRowsDominator N c T p := by
    filter_upwards [ae_coincidentRows_le_dominator N c T] with p hp
    have h₁ := hp n hn i (τ p) (hτT p)
    have h₂ := hp m hm j (τ p) (hτT p)
    have h₃ : |coincidentRow N c n (τ p) p i-coincidentRow N c m (τ p) p j| ≤
        |coincidentRow N c n (τ p) p i|+|coincidentRow N c m (τ p) p j| := by
      simpa only [sub_zero,zero_sub,abs_neg] using
        abs_sub_le (coincidentRow N c n (τ p) p i) 0 (coincidentRow N c m (τ p) p j)
    dsimp [G]
    linarith
  refine ⟨hGint,?_⟩
  have hh := integral_mono_ae hGint ((integrable_coincidentRowsDominator N c T).const_mul 2) hbound
  simpa only [integral_const_mul] using hh

/-- The requested wall-gap estimate at an arbitrary actual bounded stopping
time. No optional stopping or reflection-push property is needed. -/
theorem integrable_gap_at_bounded_stopping_time (N : ℕ) (c : ℝ) {n m : ℕ} (hn : n ≤ N) (hm : m ≤ N)
    (i : Fin (n+1)) (j : Fin (m+1)) (T : ℝ≥0)
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ConstructedBrownianDriverSpace (BrownianGTDriverIndex N))))
    (τ : ConstructedBrownianDriverSpace (BrownianGTDriverIndex N) → ℝ≥0)
    (hτ : IsStoppingTime ℱ (fun p => (τ p : WithTop ℝ≥0))) (hτT : ∀ p, τ p ≤ T) :
    Integrable (fun p => |coincidentRow N c n (τ p) p i-coincidentRow N c m (τ p) p j|)
      (constructedBrownianDriverMeasure (BrownianGTDriverIndex N)) ∧
    (∫ p, |coincidentRow N c n (τ p) p i-coincidentRow N c m (τ p) p j|
      ∂constructedBrownianDriverMeasure (BrownianGTDriverIndex N)) ≤
        2 * ∫ p, coincidentRowsDominator N c T p ∂constructedBrownianDriverMeasure (BrownianGTDriverIndex N) := by
  have hmeas := (hτ.measurable_of_le (fun p => WithTop.coe_le_coe.mpr (hτT p))).untopA
  have hτm : Measurable[ℱ T] τ := by
    simpa only [WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe] using hmeas
  exact integrable_gap_at_bounded_time N c hn hm i j T τ (hτm.mono (ℱ.le T) le_rfl) hτT

end InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianGTCoalescence
