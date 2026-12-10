module

public import InterlacingDiffusions.Stochastic.ReflectedContactMesh
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalSDER
public import InterlacingDiffusions.Stochastic.IteratedInMeasureReadout

/-! The individual pushes of the canonical reflected equation are
measurable functions of its joint positions, and agree across candidate
laws whenever those position laws agree. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 2100000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
open MatrixBougerol.InitiallyKnownItoReversal (randomLeftSum)
open InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic

open ContinuousPathHorizon

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Preorder κ]

local notation "V" => ReflectedPathValues ι κ
local notation "Pair" => (ι → ℝ) × (κ → ℝ)
local notation "Path" => C(ℝ≥0,V)
local notation "PP" => C(ℝ≥0,Pair)

/-- Forget only the pushes and drivers of a canonical reflected path. -/
def canonicalReflectedPositions (f : Path) : PP := canonicalReflectedPair.comp f

omit [Fintype ι] [Fintype κ] [Preorder κ] in
@[fun_prop] theorem measurable_canonicalReflectedPositions :
    Measurable (canonicalReflectedPositions (ι := ι) (κ := κ)) :=
  (canonicalReflectedPair.continuous_postcomp (X := ℝ≥0)).measurable

/-- The literal gap between an upper coordinate and one moving wall. -/
def canonicalMovingGap (i : ι) (j : κ) : C(Pair,ℝ) :=
  ⟨fun p => p.1 i-p.2 j,((continuous_apply i).comp continuous_fst).sub
    ((continuous_apply j).comp continuous_snd)⟩

/-- The mesh estimate of one signed contact term, read only from positions. -/
def canonicalContactMesh (s : ℝ) (i : ι) (j : κ) (T : ℝ≥0) (n m : ℕ) (p : PP) : ℝ :=
  ∑ k ∈ Finset.range (m+1), contactWeight n (canonicalMovingGap i j (p (uniformItoTime T m k))) *
    (s * (p (uniformItoTime T m (k+1))).1 i - s * (p (uniformItoTime T m k)).1 i)

omit [Preorder κ] in
@[fun_prop] theorem measurable_canonicalContactMesh (s : ℝ) (i : ι) (j : κ) (T : ℝ≥0) (n m : ℕ) :
    Measurable (canonicalContactMesh s i j T n m) := by
  unfold canonicalContactMesh
  apply Finset.measurable_sum
  intro k _
  have hEv (t : ℝ≥0) : Measurable (fun p : PP => (p t).1 i) :=
    ((measurable_pi_apply i).comp measurable_fst).comp (ContinuousMap.measurable_eval t)
  exact (((continuous_contactWeight n).measurable.comp (canonicalMovingGap i j).continuous.measurable).comp
    (ContinuousMap.measurable_eval _)).mul ((measurable_const.mul (hEv _)).sub (measurable_const.mul (hEv _)))

omit [Preorder κ] in
private theorem canonicalPathRegulator_eq_zero_of_no_contact
    (p : C(V,ℝ)) (f : Path) (hMono : Monotone (fun t => p (f t))) (h₀ : p (f 0) = 0)
    (h : ∀ᵐ _t ∂(canonicalPathRegulator p f).measure, False) (T : ℝ≥0) :
    p (f T) = 0 := by
  let k := canonicalPathRegulator p f
  have he (t : ℝ≥0) : k t = p (f t) := congrFun (canonicalPathRegulator_eq hMono) t
  have hzero : k.measure univ = 0 := by simpa only [not_false_eq_true, Set.ofPred_true] using ae_iff.mp h
  have hs := stieltjes_eq_of_measure_Ioc_zero k (show (0 : ℝ≥0) ≤ T from zero_le)
    (measure_mono_null (subset_univ _) hzero)
  exact (he T).symm.trans (hs.symm.trans ((he 0).trans h₀))

/-- Both successive mesh limits at a given coordinate and time. -/
def CanonicalContactMeshLimit (P : Measure Path)
    (s : ℝ) (i : ι) (j : κ) (T : ℝ≥0) (out : Path → ℝ) : Prop :=
  ∃ G : ℕ → Path → ℝ,
    (∀ n : ℕ, TendstoInMeasure P
      (fun (m : ℕ) (p : Path) => canonicalContactMesh s i j T n m (canonicalReflectedPositions p))
      (atTop : Filter ℕ) (G n)) ∧
    TendstoInMeasure P G (atTop : Filter ℕ) out

/-- Actual canonical scalar laws produce both active contact mesh limits.
Each inactive side, whose support is empty, has identically zero push. -/
theorem canonicalReflectedSDER_contactMesh_limits
    (ν : Measure Path) [IsProbabilityMeasure ν] {a b : ℝ → ℝ} {I : Set ℝ}
    (w : InterlacingWallIndices ι κ)
    (hSDER : InterlacingDiffusions.Stochastic.HasCanonicalReflectedSDER ν a b I w) (hb : ContinuousOn b I)
    (hStrict : ∀ᵐ (p : Path) ∂ν, ∀ t : ℝ≥0, StrictMono (p t).1.2)
    (hNoContact : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ),
      ∀ᵐ (p : Path) ∂ν, (p t).1.1 i ≠ (p t).1.2 j)
    (i : ι) (T : ℝ≥0) :
    (∀ j : κ, w.lower i = some j → CanonicalContactMeshLimit ν 1 i j T (fun (p : Path) => (p T).2.1 i)) ∧
    (∀ j : κ, w.upper i = some j → CanonicalContactMeshLimit ν (-1) i j T (fun (p : Path) => (p T).2.2.1 i)) ∧
    (w.lower i = none → ∀ᵐ (p : Path) ∂ν, (p T).2.1 i = 0) ∧
    (w.upper i = none → ∀ᵐ (p : Path) ∂ν, (p T).2.2.1 i = 0) := by
  let X (t : ℝ≥0) (p : Path) := (p t).1.1 i
  let A (t : ℝ≥0) (p : Path) := b (X t p)
  let K (t : ℝ≥0) (p : Path) := interiorCoefficient I (fun r => Real.sqrt (2*a r)) (X t p)
  let B (t : ℝ≥0) (p : Path) := canonicalReflectedDriver i (p t)
  let ℱ := canonicalFiltration (E := V)
  let L : C(V,ℝ) := ⟨fun e => e.2.1 i, (continuous_apply i).comp canonicalReflectedLowerPush.continuous⟩
  let U : C(V,ℝ) := ⟨fun e => e.2.2.1 i, (continuous_apply i).comp canonicalReflectedUpperPush.continuous⟩
  let kL := canonicalPathRegulator L
  let kU := canonicalPathRegulator U
  obtain ⟨hB,hind,hKa,hKc,hI,hEquation,hLower,hUpper⟩ := hSDER i
  have hBa : StronglyAdapted ℱ B := canonicalFiltration_adapted (canonicalReflectedDriver (κ := κ) i)
  let CX : C(V,ℝ) := ⟨fun e => e.1.1 i, (continuous_apply i).comp
    (continuous_fst.comp continuous_fst)⟩
  have hXa : StronglyAdapted ℱ X := canonicalFiltration_adapted CX
  have hAc : ∀ᵐ (p : Path) ∂ν, Continuous (fun t => A t p) := by
    filter_upwards [hI] with p hp
    exact hb.comp_continuous (CX.continuous.comp p.continuous) (fun t => (hp t).1)
  have hLVal (p : Path) (h : Monotone (fun t => L (p t))) (t : ℝ≥0) : kL p t = L (p t) :=
    congrFun (canonicalPathRegulator_eq h) t
  have hUVal (p : Path) (h : Monotone (fun t => U (p t))) (t : ℝ≥0) : kU p t = U (p t) :=
    congrFun (canonicalPathRegulator_eq h) t
  have hkL : ∀ᵐ (p : Path) ∂ν, Continuous (kL p) ∧ kL p 0 = 0 := hLower.mono fun p hp =>
    ⟨(L.continuous.comp p.continuous).congr (fun t => (hLVal p hp.1 t).symm),
      (hLVal p hp.1 0).trans hp.2.1⟩
  have hkU : ∀ᵐ (p : Path) ∂ν, Continuous (kU p) ∧ kU p 0 = 0 := hUpper.mono fun p hp =>
    ⟨(U.continuous.comp p.continuous).congr (fun t => (hUVal p hp.1 t).symm),
      (hUVal p hp.1 0).trans hp.2.1⟩
  have hEq : ∀ᵐ (p : Path) ∂ν, ∀ t, X t p = X 0 p +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), A r.toNNReal p) + (kL p t-kU p t) +
      continuousLocalIto hB ℱ hBa hind K hKa hKc t p := by
    filter_upwards [hEquation,hLower,hUpper] with p he hl hu t
    rw [hLVal p hl.1,hUVal p hu.1]
    have hp := he t
    change X t p - X 0 p - (∫ r in Ioc (0 : ℝ) (t : ℝ), A r.toNNReal p) -
      (L (p t)-U (p t)) = continuousLocalIto hB ℱ hBa hind K hKa hKc t p at hp
    linarith only [hp]
  let D (j : κ) (t : ℝ≥0) (p : Path) := canonicalMovingGap i j (p t).1
  let gap (j : κ) := (canonicalMovingGap i j).comp canonicalReflectedPair
  have hDa (j : κ) : StronglyAdapted ℱ (D j) := canonicalFiltration_adapted (gap j)
  have hDc (j : κ) : ∀ᵐ (p : Path) ∂ν, Continuous (fun t => D j t p) :=
    Eventually.of_forall fun p => (gap j).continuous.comp p.continuous
  have hDm (j : κ) : Measurable (fun q : ℝ × Path => D j q.1.toNNReal q.2) :=
    ((gap j).continuous.comp (continuous_eval.comp
      (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst)))).measurable
  have hNe (j : κ) (t : ℝ≥0) (ht : 0 < t) : ∀ᵐ (p : Path) ∂ν, D j t p ≠ 0 :=
    (hNoContact t ht i j).mono fun _ h => sub_ne_zero.mpr h
  have hlContact (j : κ) (hj : w.lower i = some j) :
      ∀ᵐ (p : Path) ∂ν, ∀ᵐ t ∂(kL p).measure, D j t p = 0 := hLower.mono fun p hp =>
    hp.2.2.mono fun t ⟨r,hr,hx⟩ => by
      have h : j=r := Option.some.inj (hj.symm.trans hr)
      subst r
      exact sub_eq_zero.mpr hx
  have huContact (j : κ) (hj : w.upper i = some j) :
      ∀ᵐ (p : Path) ∂ν, ∀ᵐ t ∂(kU p).measure, D j t p = 0 := hUpper.mono fun p hp =>
    hp.2.2.mono fun t ⟨r,hr,hx⟩ => by
      have h : j=r := Option.some.inj (hj.symm.trans hr)
      subst r
      exact sub_eq_zero.mpr hx
  have huAway (j : κ) (hj : w.lower i = some j) :
      ∀ᵐ (p : Path) ∂ν, ∀ᵐ t ∂(kU p).measure, D j t p ≠ 0 := by
    filter_upwards [hStrict,hUpper] with p hs hu
    exact hu.2.2.mono fun t ⟨r,hr,hx⟩ => by
      change (p t).1.1 i-(p t).1.2 j ≠ 0
      rw [hx]
      exact sub_ne_zero.mpr ((hs t) (w.ordered i j r hj hr)).ne'
  have hlAway (j : κ) (hj : w.upper i = some j) :
      ∀ᵐ (p : Path) ∂ν, ∀ᵐ t ∂(kL p).measure, D j t p ≠ 0 := by
    filter_upwards [hStrict,hLower] with p hs hl
    exact hl.2.2.mono fun t ⟨r,hr,hx⟩ => by
      change (p t).1.1 i-(p t).1.2 j ≠ 0
      rw [hx]
      exact sub_ne_zero.mpr ((hs t) (w.ordered i r j hr hj)).ne
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    obtain ⟨G,_,hG,hGl⟩ := exists_reflectedLowerPush_contactMesh_limits hB ℱ hBa hind X A (D j) K
      hXa (hDa j) hKa hAc (hDc j) hKc kL kU hkL (hkU.mono fun _ h => h.1) hEq T
      (hDm j) (hNe j) (hlContact j hj) (huAway j hj)
    refine ⟨G,fun n => ?_,TendstoInMeasure.congr_right
      (hLower.mono fun p hp => hLVal p hp.1 T) hGl⟩
    have he : (fun (m : ℕ) (p : Path) => canonicalContactMesh 1 i j T n m (canonicalReflectedPositions p)) =
        randomLeftSum X (fun t ω => contactWeight n (D j t ω)) T := by
      funext m p
      simp only [canonicalContactMesh,canonicalReflectedPositions,X,D,randomLeftSum,simpleItoSum,
        ContinuousMap.comp_apply,canonicalReflectedPair,ContinuousMap.coe_mk,one_mul]
    rw [he]
    exact hG n
  · intro j hj
    obtain ⟨G,_,hG,hGl⟩ := exists_reflectedUpperPush_contactMesh_limits hB ℱ hBa hind X A (D j) K
      hXa (hDa j) hKa hAc (hDc j) hKc kL kU (hkL.mono fun _ h => h.1) hkU hEq T
      (hDm j) (hNe j) (hlAway j hj) (huContact j hj)
    refine ⟨G,fun n => ?_,TendstoInMeasure.congr_right
      (hUpper.mono fun p hp => hUVal p hp.1 T) hGl⟩
    have he : (fun (m : ℕ) (p : Path) => canonicalContactMesh (-1) i j T n m (canonicalReflectedPositions p)) =
        randomLeftSum (fun t ω => -X t ω) (fun t ω => contactWeight n (D j t ω)) T := by
      funext m p
      simp only [canonicalContactMesh,canonicalReflectedPositions,X,D,randomLeftSum,simpleItoSum,
        ContinuousMap.comp_apply,canonicalReflectedPair,ContinuousMap.coe_mk,neg_one_mul]
    rw [he]
    exact hG n
  · intro h
    exact hLower.mono fun p hp => canonicalPathRegulator_eq_zero_of_no_contact L p hp.1 hp.2.1
      (hp.2.2.mono fun _ ⟨j,hj,_⟩ => by rw [h] at hj; cases hj) T
  · intro h
    exact hUpper.mono fun p hp => canonicalPathRegulator_eq_zero_of_no_contact U p hp.1 hp.2.1
      (hp.2.2.mono fun _ ⟨j,hj,_⟩ => by rw [h] at hj; cases hj) T

end InterlacingDiffusions.Stochastic
