module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerUnequalKernelIntertwining
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ConfluentDoobActualRows
public import InterlacingDiffusions.Kernel.ConfluentDoobLocalConcentration
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerTypedYProjection
public import Mathlib.Probability.Kernel.Composition.WithDensity

/-! Detailed balance of the actual killed chamber kernels in the
product speed measure of the scalar diffusion. -/

@[expose] public section
noncomputable section

set_option maxHeartbeats 800000

open Set Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem map_swap_withDensity_prod {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [SFinite μ] (d : S × S → ℝ≥0∞) (hd : Measurable d) :
    Measure.map Prod.swap ((μ.prod μ).withDensity d) =
      (μ.prod μ).withDensity (d ∘ Prod.swap) := by
  have hS : MeasurePreserving (Prod.swap : S × S → S × S) (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply measurable_swap hA,withDensity_apply _ (measurable_swap hA),
    withDensity_apply _ hA,← lintegral_indicator (measurable_swap hA),← lintegral_indicator hA]
  calc
    _ = ∫⁻ z, (A.indicator (d ∘ Prod.swap)) (Prod.swap z) ∂(μ.prod μ) := by
      apply lintegral_congr
      intro z
      by_cases hz : Prod.swap z ∈ A
      · have hz' : z ∈ Prod.swap ⁻¹' A := hz
        rw [indicator_of_mem hz',indicator_of_mem hz,comp_apply,Prod.swap_swap]
      · have hz' : z ∉ Prod.swap ⁻¹' A := hz
        rw [indicator_of_notMem hz',indicator_of_notMem hz]
    _ = _ := hS.lintegral_comp ((hd.comp measurable_swap).indicator hA)

private theorem reversibleKernel_of_weighted_symmetric_density {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [SFinite μ] (K : Kernel S S) [IsSFiniteKernel K]
    (w : S → ℝ≥0∞) (hw : Measurable w) (d : S → S → ℝ≥0∞) (hd : Measurable (uncurry d))
    (hK : ∀ x, K x = μ.withDensity (d x))
    (hSym : ∀ x y, w x*d x y = w y*d y x) :
    Measure.map Prod.swap (μ.withDensity w ⊗ₘ K) = μ.withDensity w ⊗ₘ K := by
  have hK' : K = (Kernel.const S μ).withDensity d := by
    ext x A hA
    rw [hK x,Kernel.withDensity_apply' _ hd,Kernel.const_apply,withDensity_apply _ hA]
  have : IsSFiniteKernel ((Kernel.const S μ).withDensity d) := hK' ▸ inferInstance
  rw [hK',Measure.withDensity_compProd_withDensity hw hd,Measure.compProd_const]
  let W (z : S × S) := w z.1*d z.1 z.2
  have hW : Measurable W := (hw.comp measurable_fst).mul hd
  change Measure.map Prod.swap ((μ.prod μ).withDensity W) = (μ.prod μ).withDensity W
  rw [map_swap_withDensity_prod μ W hW]
  apply congrArg (fun q => (μ.prod μ).withDensity q)
  funext z
  exact (hSym z.1 z.2).symm

/-- The product of the scalar speed densities on the live chamber. -/
def chamberSpeedWeight (a b : ℝ → ℝ) (I : Set ℝ) (c k : ℝ) (n : ℕ)
    (x : interiorStrictChamber I n) : ℝ :=
  ∏ i, scalarSpeedDensity a b c k (x.val i)

/-- The literal ordered speed reference measure of the killed chamber. -/
def chamberSpeedMeasure (a b : ℝ → ℝ) (I : Set ℝ) (c k : ℝ) (n : ℕ) :
    Measure (interiorStrictChamber I n) :=
  (interiorChamberReferenceMeasure volume I).withDensity fun x =>
    ENNReal.ofReal (chamberSpeedWeight a b I c k n x)

theorem chamberSpeedMeasure_sigmaFinite {a b : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (c k : ℝ) (n : ℕ) : SigmaFinite (chamberSpeedMeasure a b I c k n) := by
  let := sigmaFinite_interiorChamberReferenceMeasure (n := n) volume hI
  unfold chamberSpeedMeasure
  infer_instance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk

include R hc hk in
theorem chamberSpeedWeight_measurable (n : ℕ) :
    Measurable (chamberSpeedWeight a b I c k n) := by
  have hV : Measurable (fun x : I => scalarSpeedDensity a b c k x.val) :=
    (continuousOn_iff_continuous_domRestrict.mp (R.speedDensity_continuousOn hc hk)).measurable
  unfold chamberSpeedWeight
  apply Finset.measurable_fun_prod
  intro i _
  let f (x : interiorStrictChamber I n) : I := ⟨x.val i,x.property.2 i⟩
  have hf : Measurable f := ((measurable_pi_apply i).comp measurable_subtype_coe).subtype_mk
  exact hV.comp hf

include R hk in
theorem chamberSpeedWeight_pos {n : ℕ} (x : interiorStrictChamber I n) :
    0 < chamberSpeedWeight a b I c k n x :=
  Finset.prod_pos fun i _ => R.speedDensity_pos hk (x.property.2 i)

variable {n : ℕ}

local notation "J" => interiorStrictChamber I n

/-- The actual determinant row against Lebesgue measure on its live subtype. -/
theorem actualFellerKMKernel_apply_chamberDensity {t : ℝ≥0} (ht : 0 < t) (x : J) :
    actualFellerKMKernel (n := n) F R hNull hc hk t x =
      (interiorChamberReferenceMeasure (n := n) (volume : Measure ℝ) I).withDensity (fun (y : J) =>
        ENNReal.ofReal (determinantKernel (p t) x.val y.val)) := by
  let d (y : Fin n → ℝ) := ENNReal.ofReal (determinantKernel (p t) x.val y)
  let Q : Measure J := actualFellerKMKernel (n := n) F R hNull hc hk t x
  have hrow : Q.map Subtype.val = ((volume : Measure (Fin n → ℝ)).restrict J).withDensity d :=
    (actualFellerKMKernel_map_physicalDensity F R hNull hc hk ht x).2
  exact interiorMeasure_eq_withDensity_of_map (n := n) R.isOpen Q d hrow

/-- Detailed balance for each exact physical Karlin--McGregor row. -/
theorem actualFellerKMKernel_detailedBalance (t : ℝ≥0) :
    let K := actualFellerKMKernel (n := n) F R hNull hc hk t
    let m := chamberSpeedMeasure a b I c k n
    Measure.map Prod.swap (m ⊗ₘ K) = m ⊗ₘ K := by
  intro K m
  let : SigmaFinite m := chamberSpeedMeasure_sigmaFinite R.isOpen c k n
  by_cases ht : t = 0
  · change Measure.map Prod.swap (m ⊗ₘ actualFellerKMKernel F R hNull hc hk t) =
      m ⊗ₘ actualFellerKMKernel F R hNull hc hk t
    have hdiag : Measurable (Function.diag : J → J × J) := measurable_id.prodMk measurable_id
    rw [ht,actualFellerKMKernel_zero,Measure.compProd_id,Measure.map_map measurable_swap hdiag]
    rfl
  have ht' : 0 < t := bot_lt_iff_ne_bot.mpr ht
  let m₀ : Measure J := interiorChamberReferenceMeasure volume I
  let : SigmaFinite m₀ := sigmaFinite_interiorChamberReferenceMeasure volume R.isOpen
  let : IsFiniteKernel K := actualFellerKMKernel_isFinite F R hNull hc hk t
  let w (x : J) := chamberSpeedWeight a b I c k n x
  have hw : Measurable w := chamberSpeedWeight_measurable R hc hk n
  let d (x y : J) := ENNReal.ofReal (determinantKernel (p t) x.val y.val)
  have hp (i j : Fin n) : Measurable (fun z : J × J => p t (z.1.val i) (z.2.val j)) := by
    let C (z : J × J) : I := ⟨z.1.val i,z.1.property.2 i⟩
    have hC : Measurable C :=
      ((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_fst)).subtype_mk
    have hY : Measurable (fun z : J × J => z.2.val j) :=
      (measurable_pi_apply j).comp (measurable_subtype_coe.comp measurable_snd)
    exact (actualLifetimeRegularDensity_measurable F R hNull hc hk).comp
      ((hC.prodMk (measurable_const (a := (⟨t,ht'⟩ : ScalarPositiveTime)))).prodMk hY)
  have hd : Measurable (uncurry d) := by
    change Measurable (fun z : J × J => ENNReal.ofReal (determinantKernel (p t) z.1.val z.2.val))
    apply ENNReal.measurable_ofReal.comp
    simp_rw [determinantKernel,Matrix.det_apply',Matrix.of_apply]
    exact Finset.measurable_fun_sum _ (fun σ _ =>
      measurable_const.mul (Finset.measurable_fun_prod _ (fun i _ => hp (σ i) i)))
  apply reversibleKernel_of_weighted_symmetric_density m₀ K
    (fun x => ENNReal.ofReal (w x)) hw.ennreal_ofReal d hd
    (fun x => actualFellerKMKernel_apply_chamberDensity F R hNull hc hk ht' x)
  intro x y
  unfold d
  rw [← ENNReal.ofReal_mul (chamberSpeedWeight_pos R hk x).le,
    ← ENNReal.ofReal_mul (chamberSpeedWeight_pos R hk y).le]
  congr 1
  unfold chamberSpeedWeight determinantKernel
  rw [← Matrix.det_mul_column,← Matrix.det_mul_column]
  simp only [Matrix.of_apply]
  rw [← Matrix.det_transpose (Matrix.of fun i j : Fin n =>
    scalarSpeedDensity a b c k (y.val i) * p t (y.val i) (x.val j))]
  congr 1
  ext i j
  exact (actualLifetimeRegularDensity_properties F R hNull hc hk ht').2.2.2
    ⟨x.val i,x.property.2 i⟩ ⟨y.val j,y.property.2 j⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
