module

public import InterlacingDiffusions.Stochastic.KernelWeightedGeneratorIdentity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualRankTwoKilledProductTests
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RankTwoSpeedTestIntegrals
public import InterlacingDiffusions.Analysis.ScalarWeakEigenRegularity

/-! The exact killed rank-two eigenrelation implies the local tensor
generator identity on separated compactly supported scalar tests. -/

@[expose] public section
noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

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

local notation "J" => interiorStrictChamber I 2
local notation "K" => actualFellerKMKernel (n := 2) F R hNull hc hk
local notation "L" => scalarDiffusionGenerator a b
local notation "m" => chamberSpeedMeasure a b I c k 2

set_option maxHeartbeats 1700000 in
/-- A locally continuous, nonnegative weight for the actual rank-two
killed law satisfies the weak pair eigen-equation on the local chart. -/
theorem hasOrderedPairWeakGeneratorOn_of_actual_rankTwo_killed_eigen
    {O : Set ℝ} (hOI : O ⊆ I) (rate : ℝ) (H : ℝ → ℝ → ℝ)
    (hHm : Measurable (fun z : J => H (z.val 0) (z.val 1)))
    (hHC : ContinuousOn (uncurry H) (O ×ˢ O))
    (hHPos : ∀ z : J, 0 ≤ H (z.val 0) (z.val 1))
    (hEigen : ∀ t : ℝ≥0, ∀ z : J,
      ∫⁻ y, ENNReal.ofReal (H (y.val 0) (y.val 1)) ∂K t z =
        fellerDoobEigenvalue rate t * ENNReal.ofReal (H (z.val 0) (z.val 1))) :
    HasOrderedPairWeakGeneratorOn a b I O c k rate H := by
  intro f g hf hfK hfO hg hgK hgO hSep
  have hfI := hfO.trans hOI
  have hgI := hgO.trans hOI
  obtain ⟨hLf,hLfK,hLfS⟩ := scalarGenerator_continuous_compactSupport R hf hfK hfI
  obtain ⟨hLg,hLgK,hLgS⟩ := scalarGenerator_continuous_compactSupport R hg hgK hgI
  let f₀ (z : J) := f (z.val 0)*g (z.val 1)
  let fL (z : J) := L f (z.val 0)*g (z.val 1)
  let fR (z : J) := f (z.val 0)*L g (z.val 1)
  let LF (z : J) := fL z + fR z
  let h (z : J) := H (z.val 0) (z.val 1)
  have hLfO := hLfS.trans hfO
  have hLgO := hLgS.trans hgO
  have hSepL (x : ℝ) (hx : x ∈ tsupport (L f)) (y : ℝ) (hy : y ∈ tsupport g) : x < y :=
    hSep x (hLfS hx) y hy
  have hSepR (x : ℝ) (hx : x ∈ tsupport f) (y : ℝ) (hy : y ∈ tsupport (L g)) : x < y :=
    hSep x hx y (hLgS hy)
  have hI0 := rankTwoSpeed_integrable_and_integral_ordered_product R hc hk
    hOI H hHC f g hf.continuous hg.continuous hfK hgK hfO hgO hSep
  have hI1 := rankTwoSpeed_integrable_and_integral_ordered_product R hc hk
    hOI H hHC (L f) g hLf hg.continuous hLfK hgK hLfO hgO hSepL
  have hI2 := rankTwoSpeed_integrable_and_integral_ordered_product R hc hk
    hOI H hHC f (L g) hf.continuous hLg hfK hLgK hfO hLgO hSepR
  have hIntLF : Integrable (fun x => h x*LF x) m := by
    simp only [LF,mul_add]
    exact hI1.1.add hI2.1
  let X (z : J) (i : Fin 2) : I := ⟨z.val i,z.property.2 i⟩
  let A := actualScalarTestAction F R
  let Δ (u v : ℝ → ℝ) (t : ℝ) (z : J) :=
    A u t (X z 0)*A v t (X z 1)-A v t (X z 0)*A u t (X z 1)
  have hProd (u v : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v)
      (huK : HasCompactSupport u) (hvK : HasCompactSupport v)
      (huI : tsupport u ⊆ I) (hvI : tsupport v ⊆ I)
      (hSep' : ∀ x ∈ tsupport u, ∀ y ∈ tsupport v, x < y)
      (x : J) (t : ℝ≥0) :
      (∫ y : J, u (y.val 0)*v (y.val 1) ∂K t x) = Δ u v (t:ℝ) x := by
    obtain ⟨Cu,huB⟩ := exists_nnreal_bound_of_compactSupport hu huK
    obtain ⟨Cv,hvB⟩ := exists_nnreal_bound_of_compactSupport hv hvK
    exact actualFellerKMKernel_integral_ordered_product F R hNull hc hk u v hu.measurable hv.measurable
      Cu Cv huB hvB
      (fun x hx => huI (subset_tsupport _ hx)) (fun x hx => hvI (subset_tsupport _ hx))
      (fun x y hx hy => hSep' x (subset_tsupport _ hx) y (subset_tsupport _ hy)) x t
  have hProduct := hProd f g hf.continuous hg.continuous hfK hgK hfI hgI hSep
  have hProductL := hProd (L f) g hLf hg.continuous hLfK hgK (hLfO.trans hOI) hgI hSepL
  have hProductR := hProd f (L g) hf.continuous hLg hfK hLgK hfI (hLgO.trans hOI) hSepR
  let (t : ℝ≥0) : IsFiniteKernel (K t) := actualFellerKMKernel_isFinite F R hNull hc hk t
  let : SigmaFinite m := chamberSpeedMeasure_sigmaFinite R.isOpen c k 2
  have hProj (i : Fin 2) : Measurable (fun z : J => z.val i) :=
    (measurable_pi_apply i).comp measurable_subtype_coe
  have hf₀m : Measurable f₀ := (hf.continuous.measurable.comp (hProj 0)).mul (hg.continuous.measurable.comp (hProj 1))
  have hfLm : Measurable fL := (hLf.measurable.comp (hProj 0)).mul (hg.continuous.measurable.comp (hProj 1))
  have hfRm : Measurable fR := (hf.continuous.measurable.comp (hProj 0)).mul (hLg.measurable.comp (hProj 1))
  have hCardProductInt (u v : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v)
      (huK : HasCompactSupport u) (hvK : HasCompactSupport v) (x : J) (t : ℝ≥0) :
      Integrable (fun y : J => u (y.val 0)*v (y.val 1)) (K t x) := by
    obtain ⟨Cu,huB⟩ := exists_nnreal_bound_of_compactSupport hu huK
    obtain ⟨Cv,hvB⟩ := exists_nnreal_bound_of_compactSupport hv hvK
    have hMeas := (hu.measurable.comp (hProj 0)).mul (hv.measurable.comp (hProj 1))
    apply (integrable_const ((Cu : ℝ)*(Cv : ℝ))).mono' hMeas.aestronglyMeasurable
    exact ae_of_all _ fun y => (norm_mul _ _).le.trans
      (mul_le_mul (huB (y.val 0)) (hvB (y.val 1)) (norm_nonneg _) Cu.2)
  have hGenAction (x : J) (t : ℝ≥0) :
      (∫ y, LF y ∂K t x) = Δ (L f) g (t:ℝ) x + Δ f (L g) (t:ℝ) x := by
    change (∫ y, fL y + fR y ∂K t x) = _
    rw [integral_add
      (hCardProductInt (L f) g hLf hg.continuous hLfK hgK x t)
      (hCardProductInt f (L g) hf.continuous hLg hfK hLgK x t)]
    exact congrArg₂ (·+·) (hProductL x t) (hProductR x t)
  have hXm (i : Fin 2) : Measurable (X · i) := (hProj i).subtype_mk
  have hAm (u : ℝ → ℝ) (hu : Measurable u) (i : Fin 2) :
      Measurable (fun p : ℝ × J => A u (p.1.toNNReal:ℝ) (X p.2 i)) := by
    have hm : Measurable (fun q : I × ℝ≥0 => ∫ y, u y ∂F.kernel R q) :=
      hu.stronglyMeasurable.integral_kernel.measurable
    have hQ : Measurable (fun p : ℝ × J => (X p.2 i,p.1.toNNReal)) :=
      ((hXm i).comp measurable_snd).prodMk (measurable_real_toNNReal.comp measurable_fst)
    have hM : Measurable (fun p : ℝ × J => ∫ y, u y ∂F.kernel R (X p.2 i,p.1.toNNReal)) :=
      hm.comp hQ
    simpa only [A,actualScalarTestAction,Real.toNNReal_coe] using hM
  have hΔm (u v : ℝ → ℝ) (hu : Measurable u) (hv : Measurable v) :
      Measurable (fun p : ℝ × J => Δ u v (p.1.toNNReal:ℝ) p.2) :=
    ((hAm u hu 0).mul (hAm v hv 1)).sub ((hAm v hv 0).mul (hAm u hu 1))
  have hAction : Measurable (fun p : ℝ × J => ∫ y, LF y ∂K p.1.toNNReal p.2) := by
    have he : (fun p : ℝ × J => ∫ y, LF y ∂K p.1.toNNReal p.2) =
        fun p => Δ (L f) g (p.1.toNNReal:ℝ) p.2 + Δ f (L g) (p.1.toNNReal:ℝ) p.2 :=
      funext fun p => hGenAction p.2 p.1.toNNReal
    rw [he]
    exact (hΔm (L f) g hLf.measurable hg.continuous.measurable).add
      (hΔm f (L g) hf.continuous.measurable hLg.measurable)
  have hDynkin (x : J) :
      (∫ y, f₀ y ∂K 1 x)-f₀ x = ∫ t in Ioc (0 : ℝ) 1, ∫ y, LF y ∂K t.toNNReal x := by
    rw [show (∫ y, f₀ y ∂K 1 x) = Δ f g 1 x from by
      simpa only [NNReal.coe_one] using hProduct x 1]
    have hD := actualScalarTestAction_rankTwo_dynkin F R hNull f g hf hg hfK hgK hfI hgI
      (X x 0) (X x 1) 1
    have hCross : g (x.val 0)*f (x.val 1) = 0 := by
      by_contra h
      exact (not_lt_of_gt (x.property.1 (show (0 : Fin 2) < 1 by decide)))
        (hSep _ (subset_tsupport f (right_ne_zero_of_mul h)) _ (subset_tsupport g (left_ne_zero_of_mul h)))
    calc
      _ = ∫ t in Ioc (0 : ℝ) 1, Δ (L f) g t x + Δ f (L g) t x := by
        simpa only [Δ,A,NNReal.coe_one,X,hCross,sub_zero,f₀] using hD
      _ = _ := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        simpa only [Real.coe_toNNReal _ ht.1.le] using (hGenAction x t.toNNReal).symm
  have hEig' (t : ℝ≥0) (x : J) :
      (∫⁻ y, ENNReal.ofReal (h y) ∂K t x) =
        ENNReal.ofReal (Real.exp (rate*(t:ℝ))*h x) := by
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact hEigen t x
  have hw := weak_generator_identity_of_reversible_eigen m K
    (actualFellerKMKernel_detailedBalance (n := 2) F R hNull hc hk) h f₀ LF hHm hHPos
    hf₀m (hfLm.add hfRm) hI0.1 hIntLF rate hEig' hAction hDynkin
  have hLocal :
      (∫ x, h x*LF x ∂m) = (∫ x, h x*fL x ∂m) + (∫ x, h x*fR x ∂m) := by
    simp only [LF,mul_add]
    exact integral_add hI1.1 hI2.1
  rw [hLocal,hI0.2,hI1.2,hI2.2] at hw
  exact hw

set_option maxHeartbeats 1200000 in
/-- The killed eigenrelation of a literal rank-two evaluation determinant
supplies the localized weak equation for its original columns. -/
theorem actualRankTwoEvaluationColumns_weakGenerator
    {O : Set ℝ} (hOI : O ⊆ I) (rate : ℝ) (g : Fin 2 → ℝ → ℝ)
    (hg : ∀ j, ContinuousOn (g j) O) (h : J → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y)
    (hDet : ∀ y, ENNReal.ofReal (evaluationDeterminant g y.val) = h y)
    (hEigen : ∀ t : ℝ≥0, ∀ z : J, ∫⁻ y, h y ∂K t z = fellerDoobEigenvalue rate t*h z) :
    HasOrderedPairWeakGeneratorOn a b I O c k rate (fun x y => evaluationDeterminant g ![x,y]) := by
  let H (x y : ℝ) := evaluationDeterminant g ![x,y]
  have hH (y : J) : H (y.val 0) (y.val 1) = evaluationDeterminant g y.val := by
    congr 1
  have he (y : J) : ENNReal.ofReal (H (y.val 0) (y.val 1)) = h y :=
    (congrArg ENNReal.ofReal (hH y)).trans (hDet y)
  have hHp (y : J) : 0 < H (y.val 0) (y.val 1) :=
    ENNReal.ofReal_pos.mp ((he y).symm ▸ hPos y)
  have hM : Measurable (fun y : J => H (y.val 0) (y.val 1)) := by
    have hReal : (fun y : J => H (y.val 0) (y.val 1)) = fun y => (h y).toReal := by
      funext y
      rw [← he y,ENNReal.toReal_ofReal (hHp y).le]
    exact hReal.symm ▸ hh.ennreal_toReal
  have hC : ContinuousOn (uncurry H) (O ×ˢ O) := by
    have hAlt : uncurry H = fun p : ℝ × ℝ => g 0 p.1*g 1 p.2-g 1 p.1*g 0 p.2 := by
      funext p
      rw [show (uncurry H) p = evaluationDeterminant g ![p.1,p.2] from rfl, evaluationDeterminant_fin_two]
      rfl
    rw [hAlt]
    have hF (j : Fin 2) : ContinuousOn (fun p : ℝ × ℝ => g j p.1) (O ×ˢ O) :=
      (hg j).comp continuous_fst.continuousOn (fun p hp => hp.1)
    have hG (j : Fin 2) : ContinuousOn (fun p : ℝ × ℝ => g j p.2) (O ×ˢ O) :=
      (hg j).comp continuous_snd.continuousOn (fun p hp => hp.2)
    exact ((hF 0).mul (hG 1)).sub ((hF 1).mul (hG 0))
  apply hasOrderedPairWeakGeneratorOn_of_actual_rankTwo_killed_eigen F R hNull hc hk
    hOI rate H hM hC (fun y => (hHp y).le)
  intro t z
  simp only [he]
  exact hEigen t z

/-- For the source rank-two determinant, the literal killed eigenrelation
upgrades locally continuous columns to C² at every interior chart point. -/
theorem actualRankTwoEvaluationColumns_contDiffAt
    {O : Set ℝ} (hO : IsOpen O) (hOI : O ⊆ I) (rate : ℝ) (g : Fin 2 → ℝ → ℝ)
    (hg : ∀ j, ContinuousOn (g j) O) (h : J → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y)
    (hDet : ∀ y, ENNReal.ofReal (evaluationDeterminant g y.val) = h y)
    (hEigen : ∀ t : ℝ≥0, ∀ z : J, ∫⁻ y, h y ∂K t z = fellerDoobEigenvalue rate t*h z)
    {x₀ : ℝ} (hx₀ : x₀ ∈ O) : ∀ j, ContDiffAt ℝ 2 (g j) x₀ := by
  have hp (y : Fin 2 → ℝ) (hy : StrictMono y) (hyO : ∀ i, y i ∈ O) :
      0 < evaluationDeterminant g y := by
    let y' : J := ⟨y,hy,fun i => hOI (hyO i)⟩
    exact ENNReal.ofReal_pos.mp ((hDet y').symm ▸ hPos y')
  exact rankTwo_evaluationColumns_contDiffAt_of_weak R hc hk g hO hOI hg hp
    (actualRankTwoEvaluationColumns_weakGenerator F R hNull hc hk hOI rate g hg h hh hPos hDet hEigen) hx₀

end InterlacingDiffusions.Stochastic.ScalarStartLaw
