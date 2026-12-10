module

public import InterlacingDiffusions.Stochastic.CanonicalReflectedPushReadout
public import InterlacingDiffusions.Stochastic.ContinuousLocalItoInverseMesh
public import InterlacingDiffusions.Stochastic.ContinuousPathHorizonFiniteLaw
public import Mathlib.MeasureTheory.Integral.Prod

/-! Equality of continuous joint position laws determines the entire
canonical reflected law, including both individual pushes and drivers. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 1900000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
open MatrixBougerol.InitiallyKnownItoReversal (randomLeftSum)
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic

open ContinuousPathHorizon

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Preorder κ]
local notation "V" => ReflectedPathValues ι κ
local notation "Pair" => (ι → ℝ) × (κ → ℝ)
local notation "Path" => C(ℝ≥0,V)
local notation "PP" => C(ℝ≥0,Pair)
local notation "Obs" => canonicalReflectedPositions (ι := ι) (κ := κ)
local notation "Mv" => measurable_canonicalReflectedPositions (ι := ι) (κ := κ)

private def CommonPositionReadout (P Q : Measure Path) (f : Path → ℝ) : Prop :=
  ∃ R : PP → ℝ, Measurable R ∧
    (fun (p : Path) => R (Obs p)) =ᵐ[P] f ∧
    (fun (p : Path) => R (Obs p)) =ᵐ[Q] f

private theorem exists_common_canonical_push_readouts
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (w : InterlacingWallIndices ι κ)
    (ν ν' : Measure Path) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (h : HasCanonicalReflectedSDER ν a b I w) (h' : HasCanonicalReflectedSDER ν' a b I w)
    (hStrict : ∀ᵐ (p : Path) ∂ν, ∀ t : ℝ≥0, StrictMono (p t).1.2)
    (hStrict' : ∀ᵐ (p : Path) ∂ν', ∀ t : ℝ≥0, StrictMono (p t).1.2)
    (hNoContact : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ),
      ∀ᵐ (p : Path) ∂ν, (p t).1.1 i ≠ (p t).1.2 j)
    (hNoContact' : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ),
      ∀ᵐ (p : Path) ∂ν', (p t).1.1 i ≠ (p t).1.2 j)
    (hPos : ν.map (fun (p : Path) => canonicalReflectedPositions p) =
      ν'.map (fun (p : Path) => canonicalReflectedPositions p)) (i : ι) (T : ℝ≥0) :
    CommonPositionReadout ν ν' (fun (p : Path) => (p T).2.1 i) ∧
    CommonPositionReadout ν ν' (fun (p : Path) => (p T).2.2.1 i) := by
  obtain ⟨hL,hU,hL₀,hU₀⟩ := canonicalReflectedSDER_contactMesh_limits ν w h R.drift hStrict hNoContact i T
  obtain ⟨hL',hU',hL₀',hU₀'⟩ := canonicalReflectedSDER_contactMesh_limits ν' w h' R.drift hStrict' hNoContact' i T
  constructor
  · cases hWL : w.lower i with
    | none => exact ⟨fun _ => 0,measurable_const,(hL₀ hWL).mono fun _ h => h.symm,
        (hL₀' hWL).mono fun _ h => h.symm⟩
    | some j =>
        obtain ⟨G,hG,hLim⟩ := hL j hWL
        obtain ⟨G',hG',hLim'⟩ := hL' j hWL
        exact exists_common_measurable_readout_of_iterated_inMeasure_limits ν ν' Obs Obs
          (Mv).aemeasurable (Mv).aemeasurable hPos (canonicalContactMesh 1 i j T)
          (measurable_canonicalContactMesh 1 i j T) G G' _ _ hG hG' hLim hLim'
  · cases hWU : w.upper i with
    | none => exact ⟨fun _ => 0,measurable_const,(hU₀ hWU).mono fun _ h => h.symm,
        (hU₀' hWU).mono fun _ h => h.symm⟩
    | some j =>
        obtain ⟨G,hG,hLim⟩ := hU j hWU
        obtain ⟨G',hG',hLim'⟩ := hU' j hWU
        exact exists_common_measurable_readout_of_iterated_inMeasure_limits ν ν' Obs Obs
          (Mv).aemeasurable (Mv).aemeasurable hPos (canonicalContactMesh (-1) i j T)
          (measurable_canonicalContactMesh (-1) i j T) G G' _ _ hG hG' hLim hLim'

/-- The scalar Brownian increment is determined by the same position
observation and by the two recovered push coordinates. -/
private theorem exists_common_canonical_driver_readout
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (w : InterlacingWallIndices ι κ)
    (ν ν' : Measure Path) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (h : HasCanonicalReflectedSDER ν a b I w) (h' : HasCanonicalReflectedSDER ν' a b I w)
    (hPos : ν.map (fun (p : Path) => canonicalReflectedPositions p) =
      ν'.map (fun (p : Path) => canonicalReflectedPositions p)) (i : ι) (T : ℝ≥0)
    (L U : ℝ≥0 → PP → ℝ) (hLm : ∀ t, Measurable (L t)) (hUm : ∀ t, Measurable (U t))
    (hL : ∀ t, (fun (p : Path) => L t (Obs p)) =ᵐ[ν] (fun (p : Path) => (p t).2.1 i))
    (hL' : ∀ t, (fun (p : Path) => L t (Obs p)) =ᵐ[ν'] (fun (p : Path) => (p t).2.1 i))
    (hU : ∀ t, (fun (p : Path) => U t (Obs p)) =ᵐ[ν] (fun (p : Path) => (p t).2.2.1 i))
    (hU' : ∀ t, (fun (p : Path) => U t (Obs p)) =ᵐ[ν'] (fun (p : Path) => (p t).2.2.1 i)) :
    CommonPositionReadout ν ν' (fun (p : Path) => (p T).2.2.2 i) := by
  let X (t : ℝ≥0) (p : PP) := (p t).1 i
  let σ (r : ℝ) := Real.sqrt (2*a r)
  let A (t : ℝ≥0) (p : PP) := ∫ r in Ioc (0 : ℝ) (t : ℝ),
    interiorCoefficient I b (X r.toNNReal p)
  let K (t : ℝ≥0) (p : PP) := interiorCoefficient I σ (X t p)
  let M (t : ℝ≥0) (p : PP) := X t p-X 0 p-A t p-(L t p-U t p)
  have hXm (t : ℝ≥0) : Measurable (X t) :=
    ((measurable_pi_apply i).comp measurable_fst).comp (ContinuousMap.measurable_eval t)
  have hXprod : Continuous (fun q : PP × ℝ => X q.2.toNNReal q.1) :=
    ((continuous_apply i).comp continuous_fst).comp
      (continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
  have hAm (t : ℝ≥0) : Measurable (A t) := by
    have h := (measurable_interiorCoefficient R.isOpen.measurableSet R.drift).comp hXprod.measurable
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hσ : ContinuousOn σ I := Real.continuous_sqrt.comp_continuousOn
    (continuousOn_const.mul R.diffusion.continuousOn)
  have hKm (t : ℝ≥0) : Measurable (K t) :=
    (measurable_interiorCoefficient R.isOpen.measurableSet hσ).comp (hXm t)
  have hMm (t : ℝ≥0) : Measurable (M t) :=
    (((hXm t).sub (hXm 0)).sub (hAm t)).sub ((hLm t).sub (hUm t))
  let F (n : ℕ) (p : PP) :=
    ∑ j ∈ Finset.range (n+1), (K (uniformItoTime T n j) p)⁻¹ *
      (M (uniformItoTime T n (j+1)) p - M (uniformItoTime T n j) p)
  have hFm (n : ℕ) : Measurable (F n) := Finset.measurable_sum _ fun j _ =>
    (hKm _).inv.mul ((hMm _).sub (hMm _))
  have hMesh (Q : Measure Path) [IsProbabilityMeasure Q]
      (hQ : HasCanonicalReflectedSDER Q a b I w)
      (hLQ : ∀ t, (fun (p : Path) => L t (Obs p)) =ᵐ[Q] (fun (p : Path) => (p t).2.1 i))
      (hUQ : ∀ t, (fun (p : Path) => U t (Obs p)) =ᵐ[Q] (fun (p : Path) => (p t).2.2.1 i)) :
      TendstoInMeasure Q (fun n => F n ∘ Obs) atTop (fun (p : Path) => (p T).2.2.2 i) := by
    let B (t : ℝ≥0) (p : Path) := canonicalReflectedDriver i (p t)
    let KQ (t : ℝ≥0) (p : Path) := K t (Obs p)
    let ℱ := canonicalFiltration (E := V)
    obtain ⟨hB,hInd,hKa,hKc,hIn,hEq,_,_⟩ := hQ i
    have hBa : StronglyAdapted ℱ B := canonicalFiltration_adapted (canonicalReflectedDriver (κ := κ) i)
    have hK0 : ∀ᵐ (p : Path) ∂Q, ∀ t, KQ t p ≠ 0 := by
      filter_upwards [hIn] with p hp t
      change interiorCoefficient I σ ((p t).1.1 i) ≠ 0
      rw [interiorCoefficient_eq_of_mem σ (hp t).1]
      exact (Real.sqrt_pos_of_pos (mul_pos (by norm_num) (R.positive _ (hp t).1))).ne'
    let MQ := continuousLocalIto hB ℱ hBa hInd KQ hKa hKc
    have hDrift : ∀ᵐ (p : Path) ∂Q, ∀ t, A t (Obs p) =
        ∫ r in Ioc (0 : ℝ) (t : ℝ), b ((p r.toNNReal).1.1 i) := by
      filter_upwards [hIn] with p hp t
      change (∫ r in Ioc (0 : ℝ) (t : ℝ), interiorCoefficient I b ((p r.toNNReal).1.1 i)) = _
      exact integral_congr_ae (Eventually.of_forall fun r => interiorCoefficient_eq_of_mem b (hp r.toNNReal).1)
    have hSum := continuousLocalIto_inverseLeftSum_tendstoInMeasure hB ℱ hBa hInd KQ hKa hKc hK0 T
    apply TendstoInMeasure.congr _ _ hSum
    · intro n
      let q := uniformItoTime T n
      have hx (j : ℕ) : MQ (q j) =ᵐ[Q] M (q j) ∘ Obs := by
        filter_upwards [hEq,hDrift,hLQ (q j),hUQ (q j)] with p eq hd hLq hUq
        change MQ (q j) p = M (q j) (Obs p)
        dsimp only [M,X]
        rw [hd]
        change L (q j) (Obs p) = (p (q j)).2.1 i at hLq
        change U (q j) (Obs p) = (p (q j)).2.2.1 i at hUq
        rw [hLq,hUq]
        exact (eq (q j)).symm
      filter_upwards [ae_all_iff.mpr hx] with p hp
      simp only [randomLeftSum,simpleItoSum,F,Function.comp_apply]
      apply Finset.sum_congr rfl
      intro j _
      change (KQ (q j) p)⁻¹ * (MQ (q (j+1)) p-MQ (q j) p) = _
      rw [hp (j+1),hp j]
      rfl
    · filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with p hp
      change B T p - B 0 p = B T p
      change B 0 p = 0 at hp
      rw [hp,sub_zero]
  exact exists_common_measurable_readout_of_tendstoInMeasure ν ν' Obs Obs (Mv).aemeasurable
    (Mv).aemeasurable hPos F hFm _ _ (hMesh ν h hL hU) (hMesh ν' h' hL' hU')

/-- On the actual continuous carrier, the full canonical SDER law is
uniquely determined by its continuous joint position law. -/
theorem canonicalReflectedSDER_law_eq_of_position_law
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (w : InterlacingWallIndices ι κ)
    (ν ν' : Measure Path) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (h : HasCanonicalReflectedSDER ν a b I w) (h' : HasCanonicalReflectedSDER ν' a b I w)
    (hStrict : ∀ᵐ (p : Path) ∂ν, ∀ t : ℝ≥0, StrictMono (p t).1.2)
    (hStrict' : ∀ᵐ (p : Path) ∂ν', ∀ t : ℝ≥0, StrictMono (p t).1.2)
    (hNoContact : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ),
      ∀ᵐ (p : Path) ∂ν, (p t).1.1 i ≠ (p t).1.2 j)
    (hNoContact' : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ),
      ∀ᵐ (p : Path) ∂ν', (p t).1.1 i ≠ (p t).1.2 j)
    (hPos : ν.map (fun (p : Path) => canonicalReflectedPositions p) =
      ν'.map (fun (p : Path) => canonicalReflectedPositions p)) : ν = ν' := by
  have hPush (i : ι) (T : ℝ≥0) :=
    exists_common_canonical_push_readouts R w ν ν' h h' hStrict hStrict' hNoContact hNoContact' hPos i T
  simp only [CommonPositionReadout] at hPush
  choose L hLm hL hL' using fun i T => (hPush i T).1
  choose U hUm hU hU' using fun i T => (hPush i T).2
  have hDriver (i : ι) (T : ℝ≥0) := exists_common_canonical_driver_readout R w ν ν' h h'
    hPos i T (L i) (U i) (hLm i) (hUm i) (hL i) (hL' i) (hU i) (hU' i)
  simp only [CommonPositionReadout] at hDriver
  choose B hBm hB hB' using hDriver
  apply measure_eq_of_finite_evaluations_eq
  intro S
  let read (t : ℝ≥0) (p : PP) : V :=
    (p t,fun i => L i t p,fun i => U i t p,fun i => B i t p)
  let readS (p : PP) (j : S) := read j.val p
  have hRm : Measurable readS := Measurable.of_eval fun j =>
    (ContinuousMap.measurable_eval j.val).prodMk
      ((Measurable.of_eval fun i => hLm i j.val).prodMk
        ((Measurable.of_eval fun i => hUm i j.val).prodMk (Measurable.of_eval fun i => hBm i j.val)))
  have hRead (Q : Measure Path)
      (hLQ : ∀ i t, (fun (p : Path) => L i t (Obs p)) =ᵐ[Q] fun (p : Path) => (p t).2.1 i)
      (hUQ : ∀ i t, (fun (p : Path) => U i t (Obs p)) =ᵐ[Q] fun (p : Path) => (p t).2.2.1 i)
      (hBQ : ∀ i t, (fun (p : Path) => B i t (Obs p)) =ᵐ[Q] fun (p : Path) => (p t).2.2.2 i) :
      (readS ∘ Obs) =ᵐ[Q] fun (p : Path) (j : S) => p j.val := by
    have heL := ae_all_iff.mpr fun j : S => ae_all_iff.mpr fun i : ι => hLQ i j.val
    have heU := ae_all_iff.mpr fun j : S => ae_all_iff.mpr fun i : ι => hUQ i j.val
    have heB := ae_all_iff.mpr fun j : S => ae_all_iff.mpr fun i : ι => hBQ i j.val
    filter_upwards [heL,heU,heB] with p hl hu hb
    funext j
    exact Prod.ext rfl (Prod.ext (funext (hl j)) (Prod.ext (funext (hu j)) (funext (hb j))))
  rw [← Measure.map_congr (hRead ν hL hU hB),← Measure.map_congr (hRead ν' hL' hU' hB'),
    ← Measure.map_map hRm Mv,← Measure.map_map hRm Mv,hPos]

end InterlacingDiffusions.Stochastic
