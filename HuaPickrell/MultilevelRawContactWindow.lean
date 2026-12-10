module

public import HuaPickrell.MultilevelLocalTimeLimit
public import HuaPickrell.MultilevelRawContact

/-! Literal one-sided occupation on the two physical rows through the
actual raw compact stopping prefix. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory
open InterlacingDiffusions.Stochastic InterlacingDiffusions.Stochastic.LinearTraceOccupation
open HuaPickrell.ContactLocalTime

namespace HuaPickrell.Multilevel

variable {Ω ι : Type*} {n : ℕ}

/-- The original lower incident gap is positive to the right. At an
upper incident wall reversing the gap reads the left occupation of the
source's signed gap. -/
def rawRightOccupation (Z : Time → Ω → (ι → ℝ) × (Fin (n+1) → ℝ))
    (q : Ω → Time) (i : ι) (k : Fin (n+1)) (lower : Bool) (ε : ℝ) : Ω → ℝ :=
  rightOccupation
    (fun t ω => if lower then (Z t ω).1 i - (Z t ω).2 k else (Z t ω).2 k - (Z t ω).1 i)
    (fun t ω => 2 * a ((Z t ω).1 i) + 2 * a ((Z t ω).2 k)) q ε

variable {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration Time m}
  {B : (ι ⊕ Fin (n + 1)) → Time → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {Z : Time → Ω → (ι → ℝ) × (Fin (n+1) → ℝ)}
  {pL pU : Time → Ω → ι → ℝ} {τ : Ω → WithTop Time}
  (A : TwoLevelInteriorPrefixData P ℱ
    (fun i => B (.inl i)) (fun i => hB (.inl i)) (fun i => hBa (.inl i)) (fun i => hind (.inl i))
    (fun k => B (.inr k)) (fun k => hB (.inr k)) (fun k => hBa (.inr k)) (fun k => hind (.inr k))
    a b I c w Z pL pU τ)
  [Fintype ι]
  (hcross : ∀ i k : ι ⊕ Fin (n+1), i ≠ k → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B k t ω - B k s ω) P)
  (hjoint : ∀ i k : ι ⊕ Fin (n+1), i ≠ k → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B k t ω - B k s ω))
      inferInstance) (ℱ s) P)
  [DecidableEq ι]

/-- The auxiliary trace and the actual physical pair give the same
one-sided occupation of the same original bracket up to the raw clock. -/
theorem rawRightOccupation_ae_eq_trace (j : ℕ) (q : Ω → Time)
    (hq : ∀ᵐ ω ∂P, q ω ≤ A.clock j ω)
    (i : ι) (k : Fin (n+1)) (lower : Bool) (ε : ℝ) :
    let D : Data (ι := ι ⊕ Fin (n+1)) m P := rawTraceData A hcross hjoint j
    let v : ι ⊕ Fin (n+1) → ℝ := orientedGapCoefficients lower (.inl i) (.inr k)
    rightOccupation (fun t ω => trace v 0 (D.X t ω))
      (fun t ω => quadratic v (D.K t ω)) q ε =ᵐ[P] rawRightOccupation Z q i k lower ε := by
  intro D v
  filter_upwards [rawTraceData_gap_and_bracket A hcross hjoint j q hq i k lower] with ω hx
  unfold rawRightOccupation rightOccupation windowMass
  apply congrArg (fun u : ℝ => u / ε)
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  dsimp only
  have ht : r.toNNReal ≤ q ω := Real.toNNReal_le_iff_le_coe.mpr hr.2
  exact congrArg₂ (fun z k : ℝ => if 0 ≤ z ∧ z < ε then k else 0)
    (hx r.toNNReal ht).1 (hx r.toNNReal ht).2

include hcross hjoint in
/-- The literal raw occupation window is measurable up to null sets on
the original probability space. -/
theorem rawRightOccupation_aestronglyMeasurable (j : ℕ) (q : Ω → Time)
    (hq : ∀ᵐ ω ∂P, q ω ≤ A.clock j ω) (hqm : Measurable q)
    (i : ι) (k : Fin (n+1)) (lower : Bool) (ε : ℝ) :
    AEStronglyMeasurable (rawRightOccupation Z q i k lower ε) P := by
  let D : Data (ι := ι ⊕ Fin (n+1)) m P := rawTraceData A hcross hjoint j
  let v : ι ⊕ Fin (n+1) → ℝ := orientedGapCoefficients lower (.inl i) (.inr k)
  have hZm (t : Time) : StronglyMeasurable (fun ω => trace v 0 (D.X t ω)) :=
    ((traceCLM v).continuous.comp_stronglyMeasurable ((D.hXa t).mono (D.filtration.le t))).sub
      stronglyMeasurable_const
  have hQm (t : Time) : StronglyMeasurable (fun ω => quadratic v (D.K t ω)) :=
    Finset.stronglyMeasurable_fun_sum _ fun l _ => stronglyMeasurable_const.mul
      (((D.hKa l t).mono (D.filtration.le t)).pow 2)
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => trace v 0 (D.X t ω)) :=
    D.hXc.mono fun _ hx => ((traceCLM v).continuous.comp hx).sub continuous_const
  have hQc : ∀ᵐ ω ∂P, Continuous (fun t => quadratic v (D.K t ω)) := by
    filter_upwards [ae_all_iff.mpr D.hKc] with ω hk
    exact continuous_finsetSum _ fun l _ => continuous_const.mul ((hk l).pow 2)
  exact (aestronglyMeasurable_rightOccupation _ _ q ε hZm hQm hZc hQc hqm).congr
    (rawRightOccupation_ae_eq_trace A hcross hjoint j q hq i k lower ε)

include hcross hjoint in
/-- On a bounded raw compact prefix the ordinary normalized one-sided
window has the same limit as the smooth bracket occupation. -/
theorem rawRightOccupation_tendsto_twice_push (j : ℕ) (q : Ω → Time)
    (i : ι) (k : Fin (n+1)) (lower : Bool)
    (hw : (if lower then w.lower i else w.upper i) = some k)
    (hq : ∀ᵐ ω ∂P, q ω ≤ A.clock j ω)
    (hstop : IsStoppingTime ℱ (fun ω => (q ω : WithTop Time)))
    (T : Time) (hT : ∀ ω, q ω ≤ T)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hb : Continuous b) :
    TendstoInMeasure P (fun n => rawRightOccupation Z q i k lower (width n)) atTop
      (fun ω => 2 * (if lower then pL (q ω) ω i else pU (q ω) ω i)) := by
  let D : Data (ι := ι ⊕ Fin (n + 1)) m P := rawTraceData A hcross hjoint j
  let v : ι ⊕ Fin (n + 1) → ℝ := orientedGapCoefficients lower (.inl i) (.inr k)
  have hN := (rawTraceData_contact A hcross hjoint j q i k lower hw hq).1
  have h := rawTraceData_occupation_and_push A hcross hjoint j q i k lower hw hq hstop T hT hNull hb
  have hLim := rightOccupation_tendsto_width D v 0 T q hstop (Eventually.of_forall hT)
    hN h.1 _ h.2
  exact hLim.congr (fun n => rawRightOccupation_ae_eq_trace A hcross hjoint j q hq i k lower (width n))
    ((rawTraceData_ae_selected_push_eq A hcross hjoint j q hq i lower).mono
      (fun _ he => congrArg (2 * ·) he))

end HuaPickrell.Multilevel
