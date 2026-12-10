module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualTraceData
public import InterlacingDiffusions.Stochastic.TwoRegularInitialContactReflectedAttachment

/-! The actual finite mixed own moving-contact traces. Other relevant
regulators are supported away from their zero sets on an upper interior chart. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic.FiniteMixedEqualRawPrefixData

open TwoRegularJointRandomStage LinearTraceOccupation PositiveTimePathLaw

variable {Ω : Type*} {m : MeasurableSpace Ω} {n : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
  {B : (Fin (n+1) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {l u : ℝ}
  {Z : ℝ≥0 → Ω → (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)}
  {pL pU : ℝ≥0 → Ω → Fin (n+1) → ℝ} {κ : ℕ → Ω → ℝ≥0} {τ : Ω → WithTop ℝ≥0}
  (C : FiniteMixedEqualRawPrefixData P ℱ B hB hBa hind a b d l u Z pL pU κ τ)

local notation "J" => Fin (n+1) ⊕ Fin (n+1)
local notation "Pair" => (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)
local notation "w" => InterlacingWallIndices.equal (n+1)

/-- The signed gap for the selected actual moving contact. -/
def ownGap (lower : Bool) (i j : Fin (n+1)) (z : Pair) : ℝ :=
  if lower then z.1 i-z.2 j else z.2 j-z.1 i

/-- The corresponding linear trace coefficients in the literal joint array. -/
def ownCoefficients (lower : Bool) (i j : Fin (n+1)) : J → ℝ :=
  if lower then differenceCoefficients (.inl i) (.inr j)
  else differenceCoefficients (.inr j) (.inl i)

private theorem ownGap_nonneg {lower : Bool} {i j : Fin (n+1)} {z : Pair}
    (hOwn : if lower then (w).lower i = some j else (w).upper i = some j)
    (hz : equalInterlaces z.1 z.2) : 0 ≤ ownGap lower i j z := by
  have h := InterlacingWallIndices.equal_weak_incidence hz
  cases lower with
  | false => exact sub_nonneg.mpr (h.2 i j hOwn)
  | true => exact sub_nonneg.mpr (h.1 i j hOwn)

private theorem ownGap_ne_zero_of_lower_left {lower : Bool} {i j : Fin (n+1)} {z : Pair}
    (hx : l < z.1 i) (hy : z.2 j = l) : ownGap lower i j z ≠ 0 := by
  cases lower <;> simp [ownGap,hy,sub_eq_zero,(ne_of_gt hx),(ne_of_gt hx).symm]

include C in
/-- Both signed own gaps are nonnegative on their original moving-wall
prefixes. Their own push stays on the zero set. The opposite upper push
and the lower physical push stay off it while the upper coordinate is
strictly inside the physical endpoints. -/
theorem ownContactGeometry (k : ℕ) (T : ℝ≥0) (q : Ω → ℝ≥0)
    (hq : ∀ᵐ ω ∂P, q ω ≤ min T (κ k ω))
    (lower : Bool) (i j : Fin (n+1))
    (hOwn : if lower then (w).lower i = some j else (w).upper i = some j)
    (hChart : ∀ᵐ ω ∂P, ∀ t ≤ q ω, (Z t ω).1 i ∈ Ioo l u) :
    let S := C.equation k T
    let own := if lower then (S (.inl i)).lowerPush else (S (.inl i)).upperPush
    let other := if lower then (S (.inl i)).upperPush else (S (.inl i)).lowerPush
    ∀ᵐ ω ∂P,
      (∀ t ≤ q ω, 0 ≤ ownGap lower i j (Z t ω)) ∧
      (∀ᵐ t ∂(own ω).measure.restrict (Iic (q ω)), ownGap lower i j (Z t ω) = 0) ∧
      (∀ᵐ t ∂(other ω).measure.restrict (Iic (q ω)), ownGap lower i j (Z t ω) ≠ 0) ∧
      (∀ᵐ t ∂((S (.inr j)).lowerPush ω).measure.restrict (Iic (q ω)),
        ownGap lower i j (Z t ω) ≠ 0) ∧
      (∀ᵐ _ ∂((S (.inr j)).upperPush ω).measure.restrict (Iic (q ω)), False) := by
  intro S own other
  filter_upwards [hq,hChart,C.geometry,C.upper_lower_contact,C.upper_upper_contact,
    C.lower_left_contact,C.lower_inactive,(S (.inr j)).upper_zero]
    with ω hb hX hGeom hLc hUc hYc hInactive hY₀
  have hsub := Iic_subset_Iic.mpr hb
  have hL := ae_restrict_of_ae_restrict_of_subset hsub (hLc k T i)
  have hU := ae_restrict_of_ae_restrict_of_subset hsub (hUc k T i)
  have hY := ae_restrict_of_ae_restrict_of_subset hsub (hYc k T j)
  have hRestr : ((S (.inr j)).upperPush ω).measure.restrict (Iic (q ω)) = 0 := by
    apply Measure.restrict_eq_zero.mpr
    rw [stieltjes_measure_Iic_nnreal,(hInactive k T (q ω) hb j).1,hY₀,sub_self,ENNReal.ofReal_zero]
  refine ⟨fun t ht => ownGap_nonneg hOwn (hGeom k t (ht.trans (hb.trans (min_le_right _ _)))).1,
    ?_,?_,?_,?_⟩
  · cases lower with
    | false =>
      filter_upwards [hU] with t ht
      have hw : (w).upper i = some j := hOwn
      have he : (Z t ω).2 j-(Z t ω).1 i = 0 := by
        simpa [twoRegularUpperContactGap,hw] using ht
      exact he
    | true =>
      filter_upwards [hL] with t ht
      have hi : i = j := Option.some.inj hOwn
      simp [ownGap,← hi,ht]
  · cases lower with
    | false =>
      filter_upwards [hL,ae_restrict_mem measurableSet_Iic] with t ht htq
      have hw : (w).upper i = some j := hOwn
      have hy := (hGeom k t (htq.trans (hb.trans (min_le_right _ _)))).2.2.2
      have hik := (w).ordered i i j (InterlacingWallIndices.equal_lower i) hw
      exact (sub_pos.mpr (ht ▸ hy hik)).ne'
    | true =>
      filter_upwards [hU,ae_restrict_mem measurableSet_Iic] with t ht htq
      have hw : (w).lower i = some j := hOwn
      obtain ⟨k',hk',he⟩ | ⟨_,he⟩ :=
        (twoRegularUpperContactGap_zero_iff w u i (Z t ω)).mp ht
      · have hy := (hGeom k t (htq.trans (hb.trans (min_le_right _ _)))).2.2.2
        exact (sub_pos.mpr (he ▸ hy ((w).ordered i j k' hw hk'))).ne'
      · exact ((hX t htq).2.ne he).elim
  · filter_upwards [hY,ae_restrict_mem measurableSet_Iic] with t ht htq
    exact ownGap_ne_zero_of_lower_left (hX t htq).1 ht
  · simp [hRestr]

variable
  (hcross : ∀ i k : Fin (n+1) ⊕ Fin (n+1), i ≠ k → ∀ s t, s ≤ t → IndepFun
    (fun ω => B i t ω-B i s ω) (fun ω => B k t ω-B k s ω) P)
  (hjoint : ∀ i k : Fin (n+1) ⊕ Fin (n+1), i ≠ k → ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B k t ω-B k s ω)) inferInstance) (ℱ s) P)

include C hcross hjoint in
/-- The actual own gap has the sum of the two physical quadratic
densities, including for the detached first lower coordinate. -/
theorem traceData_ownGap_quadratic (E : ScalarTwoRegularExtension a b l u)
    (k : ℕ) (T : ℝ≥0) (q : Ω → ℝ≥0)
    (hq : ∀ᵐ ω ∂P, q ω ≤ min T (κ k ω))
    (lower : Bool) (i j : Fin (n+1)) :
    let D := C.traceData hcross hjoint k T
    ∀ᵐ ω ∂P, ∀ t ≤ q ω,
      trace (ownCoefficients lower i j) 0 (D.X t ω) = ownGap lower i j (Z t ω) ∧
      quadratic (ownCoefficients lower i j) (D.K t ω) =
        2*a ((Z t ω).1 i)+2*a ((Z t ω).2 j) := by
  intro D
  filter_upwards [hq,C.geometry,C.traceData_eq_through hcross hjoint k T q hq]
    with ω hb hG hE t ht
  have hcoords := hG k t (ht.trans (hb.trans (min_le_right _ _)))
  have ha (z : ℝ) (hz : z ∈ Icc l u) : 0 ≤ a z :=
    (E.diffusion_eq hz ▸ E.regular.positive z (mem_univ z)).le
  have hX : 0 ≤ 2*a ((Z t ω).1 i) := mul_nonneg (by norm_num) (ha _ (hcoords.2.1 i))
  have hY : 0 ≤ 2*a ((Z t ω).2 j) :=
    mul_nonneg (by norm_num) (ha _ ⟨(hcoords.2.2.1 j).1,(hcoords.2.2.1 j).2.le⟩)
  have hXi : D.X t ω (.inl i) = (Z t ω).1 i ∧
      D.K t ω (.inl i) = Real.sqrt (2*a ((Z t ω).1 i)) :=
    ⟨(hE t ht (.inl i)).1,(hE t ht (.inl i)).2.1⟩
  have hYj : D.X t ω (.inr j) = (Z t ω).2 j ∧
      D.K t ω (.inr j) = Real.sqrt (2*a ((Z t ω).2 j)) :=
    ⟨(hE t ht (.inr j)).1,(hE t ht (.inr j)).2.1⟩
  cases lower with
  | false =>
    change trace (differenceCoefficients (.inr j) (.inl i)) 0 (D.X t ω) = (Z t ω).2 j-(Z t ω).1 i ∧ _
    refine ⟨by rw [difference_trace,hXi.1,hYj.1],?_⟩
    change quadratic (differenceCoefficients (.inr j) (.inl i)) (D.K t ω) = _
    rw [difference_quadratic _ _ Sum.inr_ne_inl,hXi.2,hYj.2,Real.sq_sqrt hX,Real.sq_sqrt hY,add_comm]
  | true =>
    change trace (differenceCoefficients (.inl i) (.inr j)) 0 (D.X t ω) = (Z t ω).1 i-(Z t ω).2 j ∧ _
    refine ⟨by rw [difference_trace,hXi.1,hYj.1],?_⟩
    change quadratic (differenceCoefficients (.inl i) (.inr j)) (D.K t ω) = _
    rw [difference_quadratic _ _ Sum.inl_ne_inr,hXi.2,hYj.2,Real.sq_sqrt hX,Real.sq_sqrt hY]

end InterlacingDiffusions.Stochastic.FiniteMixedEqualRawPrefixData
