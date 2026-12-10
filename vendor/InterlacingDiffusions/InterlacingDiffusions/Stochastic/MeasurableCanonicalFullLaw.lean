module

public import InterlacingDiffusions.Stochastic.MeasurableCanonicalPushLaw
public import InterlacingDiffusions.Stochastic.ContinuousLocalItoInverseMesh
public import Mathlib.MeasureTheory.Integral.Prod

/-! The full canonical SDER laws are measurable once the actual position
laws are measurable. Inverse-volatility sums use finitely many of the
already measurable individual push evaluations. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000
set_option maxHeartbeats 2300000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
open MatrixBougerol.InitiallyKnownItoReversal (randomLeftSum)
open MatrixBougerol.JointInMeasureConvergence
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic

open ContinuousPathHorizon

variable {A ι κ : Type*} [MeasurableSpace A] [Fintype ι] [Fintype κ] [Preorder κ]

local notation "V" => ReflectedPathValues ι κ
local notation "Path" => C(ℝ≥0,V)
local notation "PP" => C(ℝ≥0,(ι → ℝ) × (κ → ℝ))
local notation "Obs" => canonicalReflectedPositions (ι := ι) (κ := κ)
local notation "hObs" => measurable_canonicalReflectedPositions (ι := ι) (κ := κ)

omit [Preorder κ] in
/-- Recover a Borel full canonical law from the original upper equation
and the Borel joint law of positions and finitely many regulator values. -/
theorem measurable_canonicalReflectedLaw_of_positionAndPushReadout
    {a b : ℝ → ℝ} {I : Set ℝ} (hI : MeasurableSet I)
    (ha : ContinuousOn a I) (hb : ContinuousOn b I)
    (hPositive : ∀ u ∈ I, 0 < a u) (ν : A → Measure Path)
    [∀ x, IsProbabilityMeasure (ν x)]
    (hReadout : ∀ (S : Finset ℝ≥0), Measurable (fun x => (ν x).map (fun p : Path =>
      (Obs p,fun v : Bool × ι × S => canonicalPushAt v.1 v.2.1 v.2.2.val p))))
    (hEquation : ∀ x (i : ι),
      let X (t : ℝ≥0) (p : Path) := (p t).1.1 i
      let K (t : ℝ≥0) (p : Path) :=
        interiorCoefficient I (fun z => Real.sqrt (2*a z)) (X t p)
      let B (t : ℝ≥0) (p : Path) := canonicalReflectedDriver i (p t)
      ∃ (hB : IsBrownianReal B (ν x))
        (hInd : ∀ s t, s ≤ t → Indep
          (MeasurableSpace.comap (fun p => B t p-B s p) inferInstance) (canonicalFiltration s) (ν x))
        (hKa : StronglyAdapted canonicalFiltration K)
        (hKc : ∀ᵐ p ∂ν x, Continuous (fun t => K t p)),
        (∀ᵐ p ∂ν x, ∀ t, X t p ∈ I) ∧
        (∀ᵐ p ∂ν x, ∀ t,
          X t p-X 0 p-(∫ r in Ioc (0 : ℝ) (t : ℝ), b (X r.toNNReal p))-
            ((p t).2.1 i-(p t).2.2.1 i) =
          continuousLocalIto hB canonicalFiltration
            (canonicalFiltration_adapted (canonicalReflectedDriver (κ := κ) i)) hInd K hKa hKc t p)) :
    Measurable ν := by
  classical
  apply measurable_continuousPathLaw_of_finite_evaluations
  intro S
  let tmesh (n : ℕ) : Finset ℝ≥0 :=
    S ∪ S.biUnion fun t => (Finset.range (n+2)).image (uniformItoTime t n)
  have hS (n : ℕ) (t : S) : t.val ∈ tmesh n := Finset.mem_union_left _ t.property
  have hNode (n : ℕ) (t : S) (j : ℕ) (hj : j < n+2) :
      uniformItoTime t.val n j ∈ tmesh n :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨t.val,t.property,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩⟩)
  let drift (i : ι) (t : ℝ≥0) (p : PP) :=
    ∫ r in Ioc (0 : ℝ) (t : ℝ), interiorCoefficient I b ((p r.toNNReal).1 i)
  let σ (r : ℝ) := Real.sqrt (2*a r)
  let coeff (i : ι) (t : ℝ≥0) (p : PP) := interiorCoefficient I σ ((p t).1 i)
  have hDrift (i : ι) (t : ℝ≥0) : Measurable (drift i t) := by
    have hX : Continuous (fun q : PP × ℝ => (q.1 q.2.toNNReal).1 i) :=
      ((continuous_apply i).comp continuous_fst).comp
        (continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
    have h := (measurable_interiorCoefficient hI hb).comp hX.measurable
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hCoeff (i : ι) (t : ℝ≥0) : Measurable (coeff i t) := by
    have hσ : ContinuousOn σ I := Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.mul ha)
    exact (measurable_interiorCoefficient hI hσ).comp
      (((measurable_pi_apply i).comp measurable_fst).comp (ContinuousMap.measurable_eval t))
  let Read (n : ℕ) (p : Path) :=
    (Obs p,fun v : Bool × ι × tmesh n => canonicalPushAt v.1 v.2.1 v.2.2.val p)
  have hRead (n : ℕ) : Measurable (Read n) := (hObs).prodMk (Measurable.of_eval fun v => by
    unfold canonicalPushAt
    by_cases h : v.1
    · simp only [ite_eq_left h]
      exact (measurable_pi_apply _).comp (measurable_fst.comp (measurable_snd.comp
        (measurable_snd.comp (ContinuousMap.measurable_eval _))))
    · simp only [ite_eq_right h]
      exact (measurable_pi_apply _).comp (measurable_fst.comp
        (measurable_snd.comp (ContinuousMap.measurable_eval _))))
  let M (n : ℕ) (i : ι) (u : tmesh n) (p : PP × (Bool × ι × tmesh n → ℝ)) :=
    (p.1 u.val).1 i - (p.1 0).1 i - drift i u.val p.1 - (p.2 (false,i,u) - p.2 (true,i,u))
  have hM (n : ℕ) (i : ι) (u : tmesh n) : Measurable (M n i u) := by
    have hX (t : ℝ≥0) : Measurable (fun p : PP × (Bool × ι × tmesh n → ℝ) => (p.1 t).1 i) :=
      (measurable_pi_apply _).comp (measurable_fst.comp ((ContinuousMap.measurable_eval t).comp measurable_fst))
    exact (((hX _).sub (hX 0)).sub ((hDrift _ _).comp measurable_fst)).sub
      (((measurable_pi_apply _).comp measurable_snd).sub ((measurable_pi_apply _).comp measurable_snd))
  let Driver (n : ℕ) (i : ι) (t : S) (p : PP × (Bool × ι × tmesh n → ℝ)) :=
    ∑ j ∈ (Finset.range (n+1)).attach,
      (coeff i (uniformItoTime t.val n j.val) p.1)⁻¹ *
        (M n i ⟨uniformItoTime t.val n (j.val+1),hNode n t _ (by
          have h := Finset.mem_range.mp j.property
          omega)⟩ p -
         M n i ⟨uniformItoTime t.val n j.val,hNode n t _ (by
          have h := Finset.mem_range.mp j.property
          omega)⟩ p)
  have hDriver (n : ℕ) (i : ι) (t : S) : Measurable (Driver n i t) :=
    Finset.measurable_sum _ fun j _ => ((hCoeff _ _).comp measurable_fst).inv.mul ((hM _ _ _).sub (hM _ _ _))
  let form (n : ℕ) (p : PP × (Bool × ι × tmesh n → ℝ)) (t : S) : V :=
    (p.1 t.val,fun i => p.2 (false,i,⟨t.val,hS n t⟩),
      fun i => p.2 (true,i,⟨t.val,hS n t⟩),fun i => Driver n i t p)
  have hForm (n : ℕ) : Measurable (form n) := Measurable.of_eval fun t =>
    ((ContinuousMap.measurable_eval t.val).comp measurable_fst).prodMk
      ((Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd).prodMk
        ((Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd).prodMk
          (Measurable.of_eval fun i => hDriver n i t)))
  let : BorelSpace (ι → ℝ) := Pi.borelSpace
  let : BorelSpace (κ → ℝ) := Pi.borelSpace
  let : BorelSpace ((ι → ℝ) × (κ → ℝ)) := Prod.borelSpace
  let : BorelSpace ((ι → ℝ) × (ι → ℝ)) := Prod.borelSpace
  let : BorelSpace ((ι → ℝ) × (ι → ℝ) × (ι → ℝ)) := Prod.borelSpace
  let : BorelSpace V := Prod.borelSpace
  let : BorelSpace (S → V) := Pi.borelSpace
  let : BorelSpace (((ι → ℝ) × (κ → ℝ)) × (ι → ℝ) × (ι → ℝ)) := Prod.borelSpace
  let : BorelSpace (S → ((ι → ℝ) × (κ → ℝ)) × (ι → ℝ) × (ι → ℝ)) := Pi.borelSpace
  let : PseudoMetricSpace (S → V) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (S → V)
  apply measurable_readout_law_of_tendstoInMeasure ν (fun n _ => form n ∘ Read n)
    (fun _ p (t : S) => p t.val)
  · exact fun n _ => ((hForm n).comp (hRead n)).aemeasurable
  · intro n
    have h := hReadout (tmesh n)
    have h' := (Measure.measurable_map (form n) (hForm n)).comp h
    convert h' using 1
    funext x
    exact (Measure.map_map (hForm n) (hRead n)).symm
  · intro x
    have hD (i : ι) (t : S) : TendstoInMeasure (ν x)
        (fun n p => Driver n i t (Read n p)) atTop (fun p : Path => (p t.val).2.2.2 i) := by
      obtain ⟨hB,hInd,hKa,hKc,hIn,hEq⟩ := hEquation x i
      let B (s : ℝ≥0) (p : Path) := canonicalReflectedDriver (κ := κ) i (p s)
      let K (s : ℝ≥0) (p : Path) := coeff i s (Obs p)
      let ℱ := canonicalFiltration (E := V)
      have hBa : StronglyAdapted ℱ B := canonicalFiltration_adapted (canonicalReflectedDriver (κ := κ) i)
      have hK0 : ∀ᵐ p ∂ν x, ∀ s : ℝ≥0, K s p ≠ 0 := hIn.mono fun p hp s => by
        change interiorCoefficient I σ ((p s).1.1 i) ≠ 0
        rw [interiorCoefficient_eq_of_mem σ (hp s)]
        exact (Real.sqrt_pos_of_pos (mul_pos (by norm_num) (hPositive _ (hp s)))).ne'
      let Z := continuousLocalIto hB ℱ hBa hInd K hKa hKc
      have hSums := continuousLocalIto_inverseLeftSum_tendstoInMeasure hB ℱ hBa hInd K hKa hKc hK0 t.val
      apply TendstoInMeasure.congr _ _ hSums
      · intro n
        filter_upwards [hEq,hIn] with p hEq hIn
        have he (u : tmesh n) : M n i u (Read n p) = Z u.val p := by
          have hLocal : drift i u.val (Obs p) = ∫ r in Ioc (0 : ℝ) (u.val : ℝ), b ((p r.toNNReal).1.1 i) :=
            integral_congr_ae (Eventually.of_forall fun r => interiorCoefficient_eq_of_mem b (hIn r.toNNReal))
          dsimp only [M,Read]
          rw [hLocal]
          exact hEq u.val
        simp only [Driver,randomLeftSum,simpleItoSum]
        rw [← Finset.sum_attach]
        apply Finset.sum_congr rfl
        intro j _
        rw [he,he]
      · filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with p hp
        change B t.val p-B 0 p = B t.val p
        change B 0 p = 0 at hp
        rw [hp,sub_zero]
    let Fixed (p : Path) (t : S) := ((p t.val).1,(p t.val).2.1,(p t.val).2.2.1)
    let ds (n : ℕ) (p : Path) (v : S × ι) := Driver n v.2 v.1 (Read n p)
    let d (p : Path) (v : S × ι) := (p v.1.val).2.2.2 v.2
    have hmF : Measurable Fixed := Measurable.of_eval fun t =>
      (ContinuousMap.measurable_eval t.val).fst.prodMk
        ((ContinuousMap.measurable_eval t.val).snd.fst.prodMk
          (ContinuousMap.measurable_eval t.val).snd.snd.fst)
    have hFixed : TendstoInMeasure (ν x) (fun _ : ℕ => Fixed) atTop Fixed :=
      tendstoInMeasure_of_tendsto_ae (fun _ => hmF.aestronglyMeasurable) (Eventually.of_forall fun _ => tendsto_const_nhds)
    have hdm (n : ℕ) : Measurable (ds n) := Measurable.of_eval fun v => (hDriver n v.2 v.1).comp (hRead n)
    have hds : TendstoInMeasure (ν x) ds atTop d :=
      finite_pi_tendstoInMeasure (fun v n p => ds n p v) (fun v p => d p v)
        (fun v n => ((measurable_pi_apply v).comp (hdm n)).aestronglyMeasurable) (fun v => hD v.2 v.1)
    let join (q : (S → ((ι → ℝ) × (κ → ℝ)) × (ι → ℝ) × (ι → ℝ)) × (S × ι → ℝ))
        (t : S) : V := ((q.1 t).1,(q.1 t).2.1,(q.1 t).2.2,fun i => q.2 (t,i))
    have hjoin : Continuous join := continuous_pi fun t =>
      (((continuous_apply t).comp continuous_fst).fst).prodMk
        ((((continuous_apply t).comp continuous_fst).snd.fst).prodMk
          ((((continuous_apply t).comp continuous_fst).snd.snd).prodMk
            (continuous_pi fun i => (continuous_apply (t,i)).comp continuous_snd)))
    have hPair := prod_tendstoInMeasure _ _ _ _ (fun _ => hmF.aestronglyMeasurable)
      (fun n => (hdm n).aestronglyMeasurable) hFixed hds
    exact continuous_comp_tendstoInMeasure _ _
      (fun n => (hmF.prodMk (hdm n)).aestronglyMeasurable) hPair join hjoin

/-- A family of actual canonical reflected laws is Borel when its
continuous joint position laws are Borel. -/
theorem measurable_canonicalReflectedLaw_of_position_law
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (w : InterlacingWallIndices ι κ) (ν : A → Measure Path)
    [∀ x, IsProbabilityMeasure (ν x)]
    (hSDER : ∀ x, HasCanonicalReflectedSDER (ν x) a b I w)
    (hStrict : ∀ x, ∀ᵐ (p : Path) ∂ν x, ∀ t : ℝ≥0, StrictMono (p t).1.2)
    (hNoContact : ∀ x (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ),
      ∀ᵐ (p : Path) ∂ν x, (p t).1.1 i ≠ (p t).1.2 j)
    (hPos : Measurable (fun x => (ν x).map (fun (p : Path) => canonicalReflectedPositions p))) :
    Measurable ν := by
  apply measurable_canonicalReflectedLaw_of_positionAndPushReadout R.isOpen.measurableSet
    R.diffusion.continuousOn R.drift R.positive ν
    (measurable_canonicalPositionAndPushReadout R w ν hSDER hStrict hNoContact hPos)
  intro x i
  obtain ⟨hB,hInd,hKa,hKc,hIn,hEq,_,_⟩ := hSDER x i
  exact ⟨hB,hInd,hKa,hKc,hIn.mono (fun _ hp t => (hp t).1),hEq⟩

end InterlacingDiffusions.Stochastic
