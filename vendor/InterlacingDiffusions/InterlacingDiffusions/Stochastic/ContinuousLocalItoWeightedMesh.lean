module

public import MatrixBougerol.CanonicalItoLeftSum
public import MatrixBougerol.CanonicalItoTimeShiftBounded
public import LaguerreEvolution.Internal.WeightedItoSumLimit

/-! Localize the checked weighted Itô mesh sums simultaneously in
the weight and the diffusion integrand. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
open MatrixBougerol.InitiallyKnownItoReversal (randomLeftSum)
open MatrixBougerol.CanonicalItoLeftSum
open MatrixBougerol.CanonicalItoTimeShift (continuousLocalIto_eq_bounded_terminal)
open MatrixBougerol.ContinuousLocalItoLocality (continuousLocalIto_prefix_locality)

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}
  (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
  (hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
  (L K : ℝ≥0 → Ω → ℝ)
  (hLa : StronglyAdapted ℱ L) (hKa : StronglyAdapted ℱ K)
  (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω))
  (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))

private theorem continuousLocalIto_weightedLeftSum_bounded
    (C D T : ℝ≥0)
    (hLb : ∀ᵐ ω ∂P, ∀ t, ‖L t ω‖ ≤ (C : ℝ))
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (D : ℝ)) :
    TendstoInMeasure P (randomLeftSum (continuousLocalIto hB ℱ hBa hind K hKa hKc) L T) atTop
      (continuousLocalIto hB ℱ hBa hind (fun t ω => L t ω * K t ω)
        (fun t => (hLa t).mul (hKa t)) (hLc.mp (hKc.mono fun _ hK hL => hL.mul hK)) T) := by
  let M := continuousLocalIto hB ℱ hBa hind K hKa hKc
  have hMI (S : ℝ≥0) : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K S ∧
        M S =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H :=
    ⟨_,continuousAdaptedInput_coeFn ℱ K hKa hKc D S hKb,
      continuousLocalIto_eq_bounded_terminal hB ℱ hBa hind K hKa hKc D hKb S⟩
  obtain ⟨H,hH,hS⟩ := weightedItoSum_tendstoInMeasure hB.toIsPreBrownianReal ℱ hBa hind
    L K hLa hKa hLc hKc C D T hLb hKb M hMI
  let W (t : ℝ≥0) (ω : Ω) := L t ω * K t ω
  have hWa : StronglyAdapted ℱ W := fun t => (hLa t).mul (hKa t)
  have hWc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω) := by
    filter_upwards [hLc,hKc] with ω hl hk
    exact hl.mul hk
  have hWb : ∀ᵐ ω ∂P, ∀ t, ‖W t ω‖ ≤ ((C*D : ℝ≥0) : ℝ) := by
    filter_upwards [hLb,hKb] with ω hl hk t
    rw [show W t ω = L t ω * K t ω from rfl,norm_mul,NNReal.coe_mul]
    exact mul_le_mul (hl t) (hk t) (norm_nonneg _) C.coe_nonneg
  have he : H = continuousAdaptedInput ℱ W hWa hWc (C*D) T hWb := by
    apply Subtype.ext
    apply Lp.ext
    exact hH.trans (continuousAdaptedInput_coeFn ℱ W hWa hWc (C*D) T hWb).symm
  rw [he] at hS
  exact TendstoInMeasure.congr_right
    (continuousLocalIto_eq_bounded_terminal hB ℱ hBa hind W hWa hWc (C*D) hWb T).symm hS

/-- Weighted left sums against an actual continuous local martingale
integral give the canonical continuous local integral of the product.
Both factors may be unbounded. -/
theorem continuousLocalIto_weightedLeftSum_tendstoInMeasure (T : ℝ≥0) :
    TendstoInMeasure P (randomLeftSum (continuousLocalIto hB ℱ hBa hind K hKa hKc) L T) atTop
      (continuousLocalIto hB ℱ hBa hind (fun t ω => L t ω * K t ω)
        (fun t => (hLa t).mul (hKa t)) (hLc.mp (hKc.mono fun _ hK hL => hL.mul hK)) T) := by
  let Kb (r : ℕ) (t : ℝ≥0) (ω : Ω) := realAmplitudeClip r (K t ω)
  let Lb (r : ℕ) (t : ℝ≥0) (ω : Ω) := realAmplitudeClip r (L t ω)
  have hKba (r : ℕ) : StronglyAdapted ℱ (Kb r) := fun t =>
    (realAmplitudeClip_continuous r).comp_stronglyMeasurable (hKa t)
  have hLba (r : ℕ) : StronglyAdapted ℱ (Lb r) := fun t =>
    (realAmplitudeClip_continuous r).comp_stronglyMeasurable (hLa t)
  have hKbc (r : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => Kb r t ω) :=
    hKc.mono fun _ h => (realAmplitudeClip_continuous r).comp h
  have hLbc (r : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => Lb r t ω) :=
    hLc.mono fun _ h => (realAmplitudeClip_continuous r).comp h
  let W (t : ℝ≥0) (ω : Ω) := L t ω * K t ω
  let Wb (r : ℕ) (t : ℝ≥0) (ω : Ω) := Lb r t ω * Kb r t ω
  have hWa : StronglyAdapted ℱ W := fun t => (hLa t).mul (hKa t)
  have hWba (r : ℕ) : StronglyAdapted ℱ (Wb r) := fun t => (hLba r t).mul (hKba r t)
  have hWc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω) :=
    hLc.mp (hKc.mono fun _ hK hL => hL.mul hK)
  have hWbc (r : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => Wb r t ω) :=
    (hLbc r).mp ((hKbc r).mono fun _ hK hL => hL.mul hK)
  let M := continuousLocalIto hB ℱ hBa hind K hKa hKc
  let Mb (r : ℕ) := continuousLocalIto hB ℱ hBa hind (Kb r) (hKba r) (hKbc r)
  let J := continuousLocalIto hB ℱ hBa hind W hWa hWc
  let Jb (r : ℕ) := continuousLocalIto hB ℱ hBa hind (Wb r) (hWba r) (hWbc r)
  have hMa := (continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).1
  have hMba (r : ℕ) := (continuousLocalIto_spec hB ℱ hBa hind (Kb r) (hKba r) (hKbc r)).1
  have hJa := (continuousLocalIto_spec hB ℱ hBa hind W hWa hWc).1
  have hJba (r : ℕ) := (continuousLocalIto_spec hB ℱ hBa hind (Wb r) (hWba r) (hWbc r)).1
  let E (r : ℕ) := {ω | J T ω = Jb r T ω ∧
    ∀ n, randomLeftSum M L T n ω = randomLeftSum (Mb r) (Lb r) T n ω}
  have hEm (r : ℕ) : MeasurableSet (E r) := by
    simpa only [E,ofPred_and,ofPred_forall] using
      (measurableSet_eq_fun ((hJa T).mono (ℱ.le T)).measurable ((hJba r T).mono (ℱ.le T)).measurable).inter
        (MeasurableSet.iInter fun n => measurableSet_eq_fun
          (randomLeftSum_measurable ℱ hMa L hLa T n)
          (randomLeftSum_measurable ℱ (hMba r) (Lb r) (hLba r) T n))
  have hMloc (r : ℕ) := continuousLocalIto_prefix_locality hB ℱ hBa hind K (Kb r) hKa (hKba r) hKc (hKbc r)
  have hJloc (r : ℕ) := continuousLocalIto_prefix_locality hB ℱ hBa hind W (Wb r) hWa (hWba r) hWc (hWbc r)
  have hE : ∀ᵐ ω ∂P, ∀ᶠ r in atTop, ω ∈ E r := by
    filter_upwards [hKc,hLc,ae_all_iff.mpr hMloc,ae_all_iff.mpr hJloc] with ω hk hl hm hj
    obtain ⟨dK,hdK⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hk.continuousOn
    obtain ⟨dL,hdL⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hl.continuousOn
    refine eventually_atTop.2 ⟨max ⌈dK⌉₊ ⌈dL⌉₊,fun r hr => ?_⟩
    have heK (t : ℝ≥0) (ht : t ≤ T) : K t ω = Kb r t ω :=
      (realAmplitudeClip_eq_of_bound r _ ((hdK t ⟨bot_le,ht⟩).trans
        ((Nat.le_ceil dK).trans (by exact_mod_cast (le_max_left _ _).trans hr)))).symm
    have heL (t : ℝ≥0) (ht : t ≤ T) : L t ω = Lb r t ω :=
      (realAmplitudeClip_eq_of_bound r _ ((hdL t ⟨bot_le,ht⟩).trans
        ((Nat.le_ceil dL).trans (by exact_mod_cast (le_max_right _ _).trans hr)))).symm
    have heW (t : ℝ≥0) (ht : t ≤ T) : W t ω = Wb r t ω := by
      simp only [W,Wb,heK t ht,heL t ht]
    refine ⟨hj r T heW T le_rfl,fun n => ?_⟩
    simp only [randomLeftSum,simpleItoSum]
    apply Finset.sum_congr rfl
    intro i hi
    have hti : uniformItoTime T n i ≤ T :=
      uniformItoTime_le T n i (Nat.le_of_lt (Finset.mem_range.mp hi))
    have htj : uniformItoTime T n (i+1) ≤ T :=
      uniformItoTime_le T n (i+1) (Finset.mem_range.mp hi)
    have hMi : M (uniformItoTime T n i) ω = Mb r (uniformItoTime T n i) ω :=
      hm r T heK _ hti
    have hMj : M (uniformItoTime T n (i+1)) ω = Mb r (uniformItoTime T n (i+1)) ω :=
      hm r T heK _ htj
    rw [heL _ hti,hMi,hMj]
  exact tendstoInMeasure_of_agreement_events _ _ _ _ E hEm hE (fun _ _ h => h) fun r =>
    continuousLocalIto_weightedLeftSum_bounded hB ℱ hBa hind (Lb r) (Kb r)
      (hLba r) (hKba r) (hLbc r) (hKbc r) r r T
      (Eventually.of_forall fun ω t => realAmplitudeClip_bound r (L t ω))
      (Eventually.of_forall fun ω t => realAmplitudeClip_bound r (K t ω))

end InterlacingDiffusions.Stochastic
