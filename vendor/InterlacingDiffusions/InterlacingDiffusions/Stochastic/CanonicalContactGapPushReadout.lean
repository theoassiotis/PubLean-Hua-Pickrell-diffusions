module

public import InterlacingDiffusions.Stochastic.MeasurableCanonicalPushLaw
public import InterlacingDiffusions.Stochastic.CoincidenceStoppedRestartPushReadout
public import InterlacingDiffusions.Stochastic.CanonicalSDERMixture

/-! Recover the two physical regulator paths from position meshes for
canonical reflected equations with continuous contact gaps. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 2100000

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
open MatrixBougerol.InitiallyKnownItoReversal (randomLeftSum)
open MatrixBougerol.JointInMeasureConvergence
open InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic

open ContinuousPathHorizon

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "V" => ReflectedPathValues ι κ
local notation "Pair" => (ι → ℝ) × (κ → ℝ)
local notation "Path" => C(ℝ≥0,V)
local notation "PP" => C(ℝ≥0,Pair)

/-- The signed contact mesh for any of the specified regular-wall gaps. -/
def canonicalPairGapMesh (s : ℝ) (i : ι) (gap : C(Pair,ℝ))
    (T : ℝ≥0) (n m : ℕ) (p : PP) : ℝ :=
  ∑ k ∈ Finset.range (m+1), contactWeight n (gap (p (uniformItoTime T m k))) *
    (s * (p (uniformItoTime T m (k+1))).1 i - s * (p (uniformItoTime T m k)).1 i)

@[fun_prop] theorem measurable_canonicalPairGapMesh (s : ℝ) (i : ι) (gap : C(Pair,ℝ))
    (T : ℝ≥0) (n m : ℕ) :
    Measurable (canonicalPairGapMesh s i gap T n m) := by
  unfold canonicalPairGapMesh
  apply Finset.measurable_sum
  intro k _
  have hEv (t : ℝ≥0) : Measurable (fun p : PP => (p t).1 i) :=
    ((measurable_pi_apply i).comp measurable_fst).comp (ContinuousMap.measurable_eval t)
  exact ((continuous_contactWeight n).measurable.comp gap.continuous.measurable |>.comp
    (ContinuousMap.measurable_eval _)).mul ((measurable_const.mul (hEv _)).sub (measurable_const.mul (hEv _)))

/-- The pair position meshes converge twice in measure to the specified
individual push. -/
def CanonicalPairGapMeshLimit (ν : Measure Path) (s : ℝ) (i : ι) (gap : C(Pair,ℝ))
    (T : ℝ≥0) (out : Path → ℝ) : Prop :=
  ∃ G : ℕ → Path → ℝ,
    (∀ n : ℕ, TendstoInMeasure ν
      (fun m (p : Path) => canonicalPairGapMesh s i gap T n m (canonicalReflectedPositions p))
      (atTop : Filter ℕ) (G n)) ∧
    TendstoInMeasure ν G (atTop : Filter ℕ) out

/-- Noncoincident contact gaps identify both individual push values
by iterated limits of position meshes. -/
theorem canonicalContactSDER_pairGapMesh_limits
    (ν : Measure Path) [IsProbabilityMeasure ν] {a b : ℝ → ℝ} {I : Set ℝ}
    (lower upper : ι → C(Pair,ℝ))
    (hSDER : HasCanonicalContactSDER ν a b I
      (fun i => (lower i).comp canonicalReflectedPair) (fun i => (upper i).comp canonicalReflectedPair))
    (hb : ContinuousOn b I) (i : ι)
    (hSep : ∀ᵐ p ∂ν, ∀ t : ℝ≥0, lower i (p t).1 = 0 → upper i (p t).1 ≠ 0)
    (hNeL : ∀ (t : ℝ≥0), 0 < t → ∀ᵐ p ∂ν, lower i (p t).1 ≠ 0)
    (hNeU : ∀ (t : ℝ≥0), 0 < t → ∀ᵐ p ∂ν, upper i (p t).1 ≠ 0)
    (T : ℝ≥0) :
    CanonicalPairGapMeshLimit ν 1 i (lower i) T (fun p => (p T).2.1 i) ∧
    CanonicalPairGapMeshLimit ν (-1) i (upper i) T (fun p => (p T).2.2.1 i) := by
  let X (t : ℝ≥0) (p : Path) := (p t).1.1 i
  let A (t : ℝ≥0) (p : Path) := b (X t p)
  let K (t : ℝ≥0) (p : Path) := interiorCoefficient I (fun r => Real.sqrt (2*a r)) (X t p)
  let B (t : ℝ≥0) (p : Path) := canonicalReflectedDriver i (p t)
  let ℱ := canonicalFiltration (E := V)
  let L : C(V,ℝ) := ⟨fun e => e.2.1 i, (continuous_apply i).comp canonicalReflectedLowerPush.continuous⟩
  let U : C(V,ℝ) := ⟨fun e => e.2.2.1 i, (continuous_apply i).comp canonicalReflectedUpperPush.continuous⟩
  let kL := canonicalPathRegulator L
  let kU := canonicalPathRegulator U
  obtain ⟨hB,hind,hKa,hKc,hI,hEquation,hPushL,hPushU⟩ := hSDER i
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
  have hkL : ∀ᵐ (p : Path) ∂ν, Continuous (kL p) ∧ kL p 0 = 0 := hPushL.mono fun p hp =>
    ⟨(L.continuous.comp p.continuous).congr (fun t => (hLVal p hp.1 t).symm),
      (hLVal p hp.1 0).trans hp.2.1⟩
  have hkU : ∀ᵐ (p : Path) ∂ν, Continuous (kU p) ∧ kU p 0 = 0 := hPushU.mono fun p hp =>
    ⟨(U.continuous.comp p.continuous).congr (fun t => (hUVal p hp.1 t).symm),
      (hUVal p hp.1 0).trans hp.2.1⟩
  have hEq : ∀ᵐ (p : Path) ∂ν, ∀ t, X t p = X 0 p +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), A r.toNNReal p) + (kL p t-kU p t) +
      continuousLocalIto hB ℱ hBa hind K hKa hKc t p := by
    filter_upwards [hEquation,hPushL,hPushU] with p he hl hu t
    rw [hLVal p hl.1,hUVal p hu.1]
    have hp := he t
    change X t p - X 0 p - (∫ r in Ioc (0 : ℝ) (t : ℝ), A r.toNNReal p) -
      (L (p t)-U (p t)) = continuousLocalIto hB ℱ hBa hind K hKa hKc t p at hp
    linarith only [hp]
  let gL := lower i
  let gU := upper i
  let gap (g : C(Pair,ℝ)) (t : ℝ≥0) (p : Path) := g (p t).1
  have hGa (g : C(Pair,ℝ)) : StronglyAdapted ℱ (gap g) :=
    canonicalFiltration_adapted (g.comp canonicalReflectedPair)
  have hGc (g : C(Pair,ℝ)) : ∀ᵐ (p : Path) ∂ν, Continuous (fun t => gap g t p) :=
    Eventually.of_forall fun p => (g.comp canonicalReflectedPair).continuous.comp p.continuous
  have hGm (g : C(Pair,ℝ)) : Measurable (fun q : ℝ × Path => gap g q.1.toNNReal q.2) :=
    ((g.comp canonicalReflectedPair).continuous.comp
      (continuous_eval.comp (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst)))).measurable
  have hLzero : ∀ᵐ p ∂ν, ∀ᵐ t ∂(kL p).measure, gap gL t p = 0 :=
    hPushL.mono fun _ hp => hp.2.2
  have hUzero : ∀ᵐ p ∂ν, ∀ᵐ t ∂(kU p).measure, gap gU t p = 0 :=
    hPushU.mono fun _ hp => hp.2.2
  have hUAway : ∀ᵐ p ∂ν, ∀ᵐ t ∂(kU p).measure, gap gL t p ≠ 0 := by
    filter_upwards [hSep,hUzero] with p hp hu
    exact hu.mono fun t hz hl => hp t hl hz
  have hLAway : ∀ᵐ p ∂ν, ∀ᵐ t ∂(kL p).measure, gap gU t p ≠ 0 := by
    filter_upwards [hSep,hLzero] with p hp hl
    exact hl.mono fun t hz hu => hp t hz hu
  constructor
  · obtain ⟨G,_,hG,hGl⟩ := exists_reflectedLowerPush_contactMesh_limits hB ℱ hBa hind X A (gap gL) K
      hXa (hGa gL) hKa hAc (hGc gL) hKc kL kU hkL (hkU.mono fun _ h => h.1) hEq T
      (hGm gL) hNeL hLzero hUAway
    refine ⟨G,fun n => ?_,TendstoInMeasure.congr_right
      (hPushL.mono fun p hp => hLVal p hp.1 T) hGl⟩
    have he : (fun (m : ℕ) (p : Path) => canonicalPairGapMesh 1 i gL T n m (canonicalReflectedPositions p)) =
        randomLeftSum X (fun t ω => contactWeight n (gap gL t ω)) T := by
      funext m p
      simp only [canonicalPairGapMesh,canonicalReflectedPositions,X,gap,randomLeftSum,simpleItoSum,
        ContinuousMap.comp_apply,canonicalReflectedPair,ContinuousMap.coe_mk,one_mul]
    rw [he]
    exact hG n
  · obtain ⟨G,_,hG,hGl⟩ := exists_reflectedUpperPush_contactMesh_limits hB ℱ hBa hind X A (gap gU) K
      hXa (hGa gU) hKa hAc (hGc gU) hKc kL kU (hkL.mono fun _ h => h.1) hkU hEq T
      (hGm gU) hNeU hLAway hUzero
    refine ⟨G,fun n => ?_,TendstoInMeasure.congr_right
      (hPushU.mono fun p hp => hUVal p hp.1 T) hGl⟩
    have he : (fun (m : ℕ) (p : Path) => canonicalPairGapMesh (-1) i gU T n m (canonicalReflectedPositions p)) =
        randomLeftSum (fun t ω => -X t ω) (fun t ω => contactWeight n (gap gU t ω)) T := by
      funext m p
      simp only [canonicalPairGapMesh,canonicalReflectedPositions,X,gap,randomLeftSum,simpleItoSum,
        ContinuousMap.comp_apply,canonicalReflectedPair,ContinuousMap.coe_mk,neg_one_mul]
    rw [he]
    exact hG n

local notation "Obs" => canonicalReflectedPositions (ι := ι) (κ := κ)
local notation "hObs" => measurable_canonicalReflectedPositions (ι := ι) (κ := κ)
local notation "PushPair" => (ι → ℝ) × (ι → ℝ)
local notation "PushPath" => C(ℝ≥0,PushPair)

variable {A : Type*} [MeasurableSpace A]

/-- Measurable position laws and contact meshes determine the joint
law of positions and finitely many regulator values. -/
theorem measurable_canonicalPositionAndPushReadout_of_gapMesh
    (lower upper : ι → C(Pair,ℝ)) (ν : A → Measure Path)
    [∀ x, IsProbabilityMeasure (ν x)]
    (hMeshes : ∀ x i T,
      CanonicalPairGapMeshLimit (ν x) 1 i (lower i) T (fun p => (p T).2.1 i) ∧
      CanonicalPairGapMeshLimit (ν x) (-1) i (upper i) T (fun p => (p T).2.2.1 i))
    (hPos : Measurable (fun x => (ν x).map Obs))
    (S : Finset ℝ≥0) :
    Measurable (fun x => (ν x).map (fun p : Path =>
      (canonicalReflectedPositions p,
        fun v : Bool × ι × S => canonicalPushAt v.1 v.2.1 v.2.2.val p))) := by
  let : PseudoMetricSpace PP := TopologicalSpace.pseudoMetrizableSpacePseudoMetric PP
  let J := Bool × ι × S
  let gap (v : J) := if v.1 then upper v.2.1 else lower v.2.1
  let F (n m : ℕ) (v : J) := canonicalPairGapMesh (if v.1 then -1 else 1) v.2.1 (gap v) v.2.2.val n m
  let Aout (v : J) (p : Path) : ℝ := canonicalPushAt v.1 v.2.1 v.2.2.val p
  have hFm (n m : ℕ) (v : J) : Measurable (F n m v) :=
    measurable_canonicalPairGapMesh _ _ _ _ _ _
  have hLim (x : A) (v : J) : ∃ H : ℕ → Path → ℝ,
      (∀ n, TendstoInMeasure (ν x) (fun m => F n m v ∘ Obs) atTop (H n)) ∧
      TendstoInMeasure (ν x) H atTop (Aout v) := by
    obtain ⟨hl,hu⟩ := hMeshes x v.2.1 v.2.2.val
    rcases v with ⟨side,i,t⟩
    cases side
    · exact hl
    · exact hu
  choose H hH hHl using hLim
  have hHm (x : A) (v : J) (n : ℕ) : AEStronglyMeasurable (H x v n) (ν x) :=
    (hH x v n).aestronglyMeasurable fun m => ((hFm n m v).comp hObs).aestronglyMeasurable
  let Ψ (n m : ℕ) (p : PP) := (p,fun v : J => F n m v p)
  let Y (n : ℕ) (x : A) (p : Path) := (Obs p,fun v : J => H x v n p)
  let Z (p : Path) := (Obs p,fun v : J => Aout v p)
  have hΨ (n m : ℕ) : Measurable (Ψ n m) := measurable_id.prodMk (Measurable.of_eval (hFm n m))
  have hConst (x : A) : TendstoInMeasure (ν x) (fun _ : ℕ => Obs) atTop Obs :=
    tendstoInMeasure_of_tendsto_ae (fun _ => (hObs).aestronglyMeasurable)
      (Eventually.of_forall fun _ => tendsto_const_nhds)
  have hMeasY (n : ℕ) : Measurable (fun x => (ν x).map (Y n x)) := by
    apply measurable_readout_law_of_tendstoInMeasure ν (fun m _ => Ψ n m ∘ Obs) (Y n)
    · exact fun m _ => ((hΨ n m).comp hObs).aemeasurable
    · intro m
      have h := (Measure.measurable_map (Ψ n m) (hΨ n m)).comp hPos
      convert h using 1
      funext x
      exact (Measure.map_map (hΨ n m) hObs).symm
    · intro x
      have h := finite_pi_tendstoInMeasure (fun v m => F n m v ∘ Obs) (fun v => H x v n)
        (fun v m => ((hFm n m v).comp hObs).aestronglyMeasurable) (fun v => hH x v n)
      exact prod_tendstoInMeasure _ _ _ _ (fun _ => (hObs).aestronglyMeasurable)
        (fun m => (Measurable.of_eval fun v => (hFm n m v).comp hObs).aestronglyMeasurable) (hConst x) h
  apply measurable_readout_law_of_tendstoInMeasure ν Y (fun _ => Z)
  · exact fun n x => ((hObs).aestronglyMeasurable.prodMk ((AEMeasurable.of_eval fun v => (hHm x v n).aemeasurable).aestronglyMeasurable)).aemeasurable
  · exact hMeasY
  · intro x
    have h := finite_pi_tendstoInMeasure (fun v n => H x v n) Aout (fun v n => hHm x v n) (hHl x)
    exact prod_tendstoInMeasure _ _ _ _ (fun _ => (hObs).aestronglyMeasurable)
      (fun n => (AEMeasurable.of_eval fun v => (hHm x v n).aemeasurable).aestronglyMeasurable) (hConst x) h

/-- From a common position law and the same contact meshes, recover
both original continuous pushes by one Borel map under both laws. -/
theorem exists_common_measurable_canonicalPushPaths_readout_of_gapMesh
    (lower upper : ι → C(Pair,ℝ)) (R S : Measure Path)
    [IsProbabilityMeasure R] [IsProbabilityMeasure S]
    (hMeshesR : ∀ i T,
      CanonicalPairGapMeshLimit R 1 i (lower i) T (fun p => (p T).2.1 i) ∧
      CanonicalPairGapMeshLimit R (-1) i (upper i) T (fun p => (p T).2.2.1 i))
    (hMeshesS : ∀ i T,
      CanonicalPairGapMeshLimit S 1 i (lower i) T (fun p => (p T).2.1 i) ∧
      CanonicalPairGapMeshLimit S (-1) i (upper i) T (fun p => (p T).2.2.1 i))
    (hPos : R.map Obs = S.map Obs) :
    ∃ G : PP → PushPath, Measurable G ∧ G ∘ Obs =ᵐ[R] canonicalReflectedPushPaths ∧
      G ∘ Obs =ᵐ[S] canonicalReflectedPushPaths := by
  let d := denseSeq ℝ≥0
  have hRead (s : ℝ) (i : ι) (g : C((ι → ℝ) × (κ → ℝ),ℝ)) (T : ℝ≥0) (out : Path → ℝ)
      (h : CanonicalPairGapMeshLimit R s i g T out) (hS : CanonicalPairGapMeshLimit S s i g T out) :
      ∃ f : PP → ℝ, Measurable f ∧ f ∘ Obs =ᵐ[R] out ∧ f ∘ Obs =ᵐ[S] out := by
    obtain ⟨G,hG,hLim⟩ := h
    obtain ⟨G',hG',hLim'⟩ := hS
    exact exists_common_measurable_readout_of_iterated_inMeasure_limits R S Obs Obs
      (hObs).aemeasurable (hObs).aemeasurable hPos (canonicalPairGapMesh s i g T)
      (measurable_canonicalPairGapMesh s i g T) G G' out out hG hG' hLim hLim'
  have hAt (i : ι) (j : ℕ) :
      (∃ f : PP → ℝ, Measurable f ∧ (f ∘ Obs =ᵐ[R] fun p => (p (d j)).2.1 i) ∧
        f ∘ Obs =ᵐ[S] fun p => (p (d j)).2.1 i) ∧
      (∃ f : PP → ℝ, Measurable f ∧ (f ∘ Obs =ᵐ[R] fun p => (p (d j)).2.2.1 i) ∧
        f ∘ Obs =ᵐ[S] fun p => (p (d j)).2.2.1 i) := by
    obtain ⟨hL,hU⟩ := hMeshesR i (d j)
    obtain ⟨hLS,hUS⟩ := hMeshesS i (d j)
    exact ⟨hRead _ i _ (d j) _ hL hLS,hRead _ i _ (d j) _ hU hUS⟩
  choose L hLm hL hLS using fun i j => (hAt i j).1
  choose U hUm hU hUS using fun i j => (hAt i j).2
  obtain ⟨decode,hDecode,hInverse⟩ := ScalarStartLaw.exists_measurable_continuousPath_decoder
    (E := PushPair) d (denseRange_denseSeq ℝ≥0)
  let values (p : PP) (j : ℕ) : PushPair := (fun i => L i j p,fun i => U i j p)
  have hValues : Measurable values := Measurable.of_eval fun j =>
    (Measurable.of_eval fun i => hLm i j).prodMk (Measurable.of_eval fun i => hUm i j)
  have hRead (Q : Measure Path)
      (hLQ : ∀ i j, L i j ∘ Obs =ᵐ[Q] fun p => (p (d j)).2.1 i)
      (hUQ : ∀ i j, U i j ∘ Obs =ᵐ[Q] fun p => (p (d j)).2.2.1 i) :
      (decode ∘ values) ∘ Obs =ᵐ[Q] canonicalReflectedPushPaths := by
    have hLa := ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => hLQ i j
    have hUa := ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => hUQ i j
    filter_upwards [hLa,hUa] with p hpL hpU
    change decode (values (Obs p)) = canonicalReflectedPushPaths p
    have hValuesEq : values (Obs p) = fun j => canonicalReflectedPushPaths p (d j) := by
      funext j
      exact Prod.ext (funext (hpL j)) (funext (hpU j))
    rw [hValuesEq,hInverse]
  exact ⟨decode ∘ values,hDecode.comp hValues,hRead R hL hU,hRead S hLS hUS⟩

end InterlacingDiffusions.Stochastic
