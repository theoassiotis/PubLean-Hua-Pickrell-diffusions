module

public import InterlacingDiffusions.Analysis.ConfluentLogDerivativeBound
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! Local logarithmic drift is integrable on any smaller stopped chart
whose containing chart has integrable reciprocal differences. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

open Set Filter MeasureTheory Function
open scoped Topology

namespace InterlacingDiffusions

/-- The right-hand derivative is the ordinary one-coordinate derivative
of the physical determinant. The cutoff used for measurability agrees
with that determinant on the entire local chart. -/
theorem measurable_indicator_evaluationDeterminant_logDerivative
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (g : Fin n → ℝ → ℝ)
    {l u : ℝ} (hlu : l ≤ u) (hg : ∀ j, ContinuousOn (g j) (Icc l u))
    (Z : Ω → Fin n → ℝ) (hZ : Measurable Z) (A : Set Ω) (hA : MeasurableSet A)
    (hChart : ∀ p ∈ A, ∀ j, Z p j ∈ Ioo l u) (i : Fin n) :
    Measurable (A.indicator (fun p =>
      deriv (fun t => evaluationDeterminant g (update (Z p) i t)) (Z p i) /
        evaluationDeterminant g (Z p))) := by
  let clamp (t : ℝ) := max l (min t u)
  have hClamp : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have hm (t : ℝ) : clamp t ∈ Icc l u :=
    ⟨le_max_left _ _,max_le hlu (min_le_right _ _)⟩
  have he (t : ℝ) (ht : t ∈ Icc l u) : clamp t = t := by
    exact (congrArg (max l) (min_eq_left ht.2)).trans (max_eq_right ht.1)
  let f (j : Fin n) := g j ∘ clamp
  have hf (j : Fin n) : Continuous (f j) := (hg j).comp_continuous hClamp hm
  have hEval : Continuous (evaluationDeterminant f) := by
    unfold evaluationDeterminant
    fun_prop
  let d (p : (Fin n → ℝ)) (t : ℝ) := evaluationDeterminant f (update p i t)
  have hd : Continuous (Function.uncurry d) := by
    apply hEval.comp
    apply continuous_pi
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [update_self] using (continuous_snd : Continuous (fun x : (Fin n → ℝ) × ℝ => x.2))
    · have hc := (continuous_apply j).comp
        (continuous_fst : Continuous (fun x : (Fin n → ℝ) × ℝ => x.1))
      apply hc.congr
      intro x
      exact (update_of_ne hj _ _).symm
  have hDeriv : Measurable (fun p => deriv (d (Z p)) (Z p i)) :=
    (measurable_deriv_with_param hd).comp (hZ.prodMk ((measurable_pi_apply i).comp hZ))
  have heval (p : Fin n → ℝ) (hp : ∀ j, p j ∈ Icc l u) :
      evaluationDeterminant f p = evaluationDeterminant g p := by
    unfold evaluationDeterminant
    congr 1
    ext a b
    change g b (clamp (p a)) = g b (p a)
    rw [he (p a) (hp a)]
  have hs (p : Ω) (hp : p ∈ A) :
      deriv (d (Z p)) (Z p i) = deriv (fun t => evaluationDeterminant g (update (Z p) i t)) (Z p i) := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds (hChart p hp i).1 (hChart p hp i).2] with t ht
    apply heval
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [update_self] using Ioo_subset_Icc_self ht
    · simpa only [update_of_ne hj] using Ioo_subset_Icc_self (hChart p hp j)
  have hEq : A.indicator (fun p => deriv (d (Z p)) (Z p i) / evaluationDeterminant f (Z p)) =
      A.indicator (fun p => deriv (fun t => evaluationDeterminant g (update (Z p) i t)) (Z p i) /
        evaluationDeterminant g (Z p)) := by
    funext p
    by_cases hp : p ∈ A
    · rw [indicator_of_mem hp,indicator_of_mem hp,hs p hp,heval _ (fun j => Ioo_subset_Icc_self (hChart p hp j))]
    · rw [indicator_of_notMem hp,indicator_of_notMem hp]
  rw [← hEq]
  exact (hDeriv.div (hEval.measurable.comp hZ)).indicator hA

/-- The actual logarithmic derivative, multiplied by any chart-bounded
measurable physical coefficient, has an integrable contribution on a
smaller chart. The required reciprocal differences are measured on the
same row and may be available on a larger surviving set. -/
theorem integrable_indicator_evaluationDeterminant_logDerivative
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (g : Fin n → ℝ → ℝ) (hg : ∀ j, ContDiffAt ℝ (n-1 : ℕ) (g j) x)
    (hW : derivativeDeterminant g x ≠ 0) :
    ∃ δ > 0, ∀ (P : Measure Ω) {l u : ℝ}, l ≤ u → Icc l u ⊆ Metric.ball x δ →
      ∀ (Z : Ω → Fin n → ℝ), Measurable Z → ∀ (A A' : Set Ω), MeasurableSet A → A ⊆ A' →
      (∀ p ∈ A, StrictMono (Z p) ∧ ∀ j, Z p j ∈ Ioo l u) →
      (∀ i j : Fin n, i < j → Integrable (A'.indicator (fun p => (Z p j-Z p i)⁻¹)) P) →
      ∀ (i : Fin n) (c : Ω → ℝ), Measurable c → (∃ M ≥ 0, ∀ p ∈ A, |c p| ≤ M) →
        Integrable (A.indicator (fun p => c p *
          (deriv (fun t => evaluationDeterminant g (update (Z p) i t)) (Z p i) /
            evaluationDeterminant g (Z p)))) P := by
  obtain ⟨C,hC,δ,hδ,hBound⟩ := exists_evaluationDeterminant_logDerivative_bound hn hg hW
  have hLocal (j : Fin n) : ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ (n-1 : ℕ) (g j) U := by
    obtain ⟨U,hU,hIn,hCU⟩ := (hg j).contDiffOn' le_rfl (by simp)
    simp only [insert_eq_of_mem (mem_univ x),univ_inter] at hCU
    exact ⟨U,hU,hIn,hCU⟩
  choose U hU hIn hCU using hLocal
  have hNbhd : (⋂ j, U j) ∩ Metric.ball x δ ∈ 𝓝 x :=
    inter_mem ((isOpen_iInter_of_finite hU).mem_nhds (mem_iInter.mpr hIn)) (Metric.ball_mem_nhds x hδ)
  obtain ⟨r,hr,hSmall⟩ := Metric.mem_nhds_iff.mp hNbhd
  refine ⟨r,hr,?_⟩
  intro P l u hlu hSeg Z hZ A A' hA hAA' hChart hGap i c hc hCb
  obtain ⟨M,hM,hMC⟩ := hCb
  have hCont (j : Fin n) : ContinuousOn (g j) (Icc l u) :=
    ((hCU j).continuousOn).mono (fun _ hz => mem_iInter.mp (hSmall (hSeg hz)).1 j)
  have hMeas := measurable_indicator_evaluationDeterminant_logDerivative g hlu hCont Z hZ A hA
    (fun p hp => (hChart p hp).2) i
  let J := Finset.univ.erase i
  let G (j : Fin n) (p : Ω) := (A'.indicator (fun q => (Z q (max i j)-Z q (min i j))⁻¹)) p
  have hG (j : Fin n) (hj : j ∈ J) : Integrable (G j) P := by
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    rcases lt_or_gt_of_ne hne with h | h
    · simpa only [G,min_eq_right h.le,max_eq_left h.le] using hGap j i h
    · simpa only [G,min_eq_left h.le,max_eq_right h.le] using hGap i j h
  have hInt : Integrable (fun p => (M*C) * ∑ j ∈ J, G j p) P :=
    (integrable_finsetSum J hG).const_mul _
  let f (p : Ω) := deriv (fun t => evaluationDeterminant g (update (Z p) i t)) (Z p i) /
    evaluationDeterminant g (Z p)
  have hMeasEq : A.indicator (fun p => c p * f p) = fun p => c p * A.indicator f p := by
    funext p
    by_cases hp : p ∈ A <;> simp [hp]
  apply hInt.mono (hMeasEq.symm ▸ (hc.mul hMeas).aestronglyMeasurable)
  filter_upwards with p
  by_cases hp : p ∈ A
  · have hy := (hChart p hp).1
    have hNear (j : Fin n) : dist (Z p j) x < δ :=
      (hSmall (hSeg (Ioo_subset_Icc_self ((hChart p hp).2 j)))).2
    have hD := (hBound (Z p) hy hNear).2 i
    have hSum : (∑ j ∈ J, |Z p i-Z p j|⁻¹) = ∑ j ∈ J, G j p := by
      apply Finset.sum_congr rfl
      intro j hj
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      dsimp only [G]
      rw [indicator_of_mem (hAA' hp)]
      rcases lt_or_gt_of_ne hne with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr (hy h).le),min_eq_right h.le,max_eq_left h.le]
      · rw [abs_of_nonpos (sub_nonpos.mpr (hy h).le),min_eq_left h.le,max_eq_right h.le]
        ring_nf
    rw [indicator_of_mem hp,Real.norm_eq_abs,abs_mul]
    calc
      |c p| * |f p| ≤ M * (C * ∑ j ∈ J, |Z p i-Z p j|⁻¹) :=
        mul_le_mul (hMC p hp) hD (abs_nonneg _) hM
      _ = (M*C) * ∑ j ∈ J, G j p := by rw [hSum,mul_assoc]
      _ ≤ ‖(M*C) * ∑ j ∈ J, G j p‖ := le_abs_self _
  · rw [indicator_of_notMem hp,norm_zero]
    exact norm_nonneg _

end InterlacingDiffusions
