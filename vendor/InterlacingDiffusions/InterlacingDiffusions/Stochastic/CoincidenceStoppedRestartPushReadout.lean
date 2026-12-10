module

public import InterlacingDiffusions.Stochastic.CanonicalReflectedPushReadout
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelCausalReflectedRowPath

/-! The entire path of each physical push can be read from positions.
Submeasures restricted by earlier events inherit the same Borel readout. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Preorder κ]

local notation "V" => ReflectedPathValues ι κ
local notation "Pair" => (ι → ℝ) × (κ → ℝ)
local notation "PushPair" => (ι → ℝ) × (ι → ℝ)
local notation "Path" => C(ℝ≥0,V)
local notation "PP" => C(ℝ≥0,Pair)
local notation "PushPath" => C(ℝ≥0,PushPair)
local notation "Obs" => canonicalReflectedPositions (ι := ι) (κ := κ)
local notation "hObs" => measurable_canonicalReflectedPositions (ι := ι) (κ := κ)

omit [Fintype ι] [Fintype κ] [Preorder κ] in
/-- The simultaneous lower and upper pushes of a canonical reflected path. -/
def canonicalReflectedPushPaths (p : Path) : PushPath :=
  (canonicalReflectedLowerPush.prodMk canonicalReflectedUpperPush).comp p

omit [Fintype ι] [Fintype κ] [Preorder κ] in
@[fun_prop] theorem measurable_canonicalReflectedPushPaths :
    Measurable (canonicalReflectedPushPaths (ι := ι) (κ := κ)) :=
  (ContinuousMap.continuous_postcomp (X := ℝ≥0) _).measurable

omit [Fintype ι] [Fintype κ] [Preorder κ] in
/-- The full continuous physical record needed for a stopped push. -/
def canonicalReflectedPositionPushPaths (p : Path) : PP × PushPath :=
  (Obs p,canonicalReflectedPushPaths p)

omit [Fintype ι] [Fintype κ] [Preorder κ] in
@[fun_prop] theorem measurable_canonicalReflectedPositionPushPaths :
    Measurable (canonicalReflectedPositionPushPaths (ι := ι) (κ := κ)) :=
  (hObs).prodMk measurable_canonicalReflectedPushPaths

private theorem exists_canonical_push_readouts_at_time
    {a b : ℝ → ℝ} {I : Set ℝ} (hb : ContinuousOn b I)
    (w : InterlacingWallIndices ι κ) (R S : Measure Path) [IsProbabilityMeasure R] [IsProbabilityMeasure S]
    (hSDER : HasCanonicalReflectedSDER R a b I w)
    (hSDERS : HasCanonicalReflectedSDER S a b I w)
    (hStrict : ∀ᵐ (p : Path) ∂R, ∀ t : ℝ≥0, StrictMono (p t).1.2)
    (hStrictS : ∀ᵐ (p : Path) ∂S, ∀ t : ℝ≥0, StrictMono (p t).1.2)
    (hNoContact : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ),
      ∀ᵐ (p : Path) ∂R, (p t).1.1 i ≠ (p t).1.2 j)
    (hNoContactS : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ),
      ∀ᵐ (p : Path) ∂S, (p t).1.1 i ≠ (p t).1.2 j)
    (hPos : R.map Obs = S.map Obs)
    (i : ι) (T : ℝ≥0) :
    (∃ L : PP → ℝ, Measurable L ∧ (L ∘ Obs =ᵐ[R] fun p => (p T).2.1 i) ∧
      L ∘ Obs =ᵐ[S] fun p => (p T).2.1 i) ∧
    (∃ U : PP → ℝ, Measurable U ∧ (U ∘ Obs =ᵐ[R] fun p => (p T).2.2.1 i) ∧
      U ∘ Obs =ᵐ[S] fun p => (p T).2.2.1 i) := by
  obtain ⟨hL,hU,hL₀,hU₀⟩ := canonicalReflectedSDER_contactMesh_limits R w hSDER hb hStrict hNoContact i T
  obtain ⟨hLS,hUS,hL₀S,hU₀S⟩ := canonicalReflectedSDER_contactMesh_limits S w hSDERS hb hStrictS hNoContactS i T
  have hRead (s : ℝ) (j : κ) (out : Path → ℝ) (h : CanonicalContactMeshLimit R s i j T out)
      (hS : CanonicalContactMeshLimit S s i j T out) :
      ∃ f : PP → ℝ, Measurable f ∧ f ∘ Obs =ᵐ[R] out ∧ f ∘ Obs =ᵐ[S] out := by
    obtain ⟨G,hG,hLim⟩ := h
    obtain ⟨G',hG',hLim'⟩ := hS
    exact exists_common_measurable_readout_of_iterated_inMeasure_limits R S Obs Obs
      (hObs).aemeasurable (hObs).aemeasurable hPos (canonicalContactMesh s i j T)
      (measurable_canonicalContactMesh s i j T) G G' out out hG hG' hLim hLim'
  constructor
  · cases hWall : w.lower i with
    | none => exact ⟨fun _ => 0,measurable_const,(hL₀ hWall).mono fun _ h => h.symm,
        (hL₀S hWall).mono fun _ h => h.symm⟩
    | some j => exact hRead 1 j _ (hL j hWall) (hLS j hWall)
  · cases hWall : w.upper i with
    | none => exact ⟨fun _ => 0,measurable_const,(hU₀ hWall).mono fun _ h => h.symm,
        (hU₀S hWall).mono fun _ h => h.symm⟩
    | some j => exact hRead (-1) j _ (hU j hWall) (hUS j hWall)

/-- Under two genuine reflected laws with the same position law, both
physical push paths are the same Borel function of the continuous
positions. The identity holds for every time on one full-measure event. -/
theorem exists_common_measurable_canonicalReflectedPushPaths_readout
    {a b : ℝ → ℝ} {I : Set ℝ} (hb : ContinuousOn b I)
    (w : InterlacingWallIndices ι κ) (R S : Measure Path) [IsProbabilityMeasure R] [IsProbabilityMeasure S]
    (hSDER : HasCanonicalReflectedSDER R a b I w)
    (hSDERS : HasCanonicalReflectedSDER S a b I w)
    (hStrict : ∀ᵐ (p : Path) ∂R, ∀ t : ℝ≥0, StrictMono (p t).1.2)
    (hStrictS : ∀ᵐ (p : Path) ∂S, ∀ t : ℝ≥0, StrictMono (p t).1.2)
    (hNoContact : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ),
      ∀ᵐ (p : Path) ∂R, (p t).1.1 i ≠ (p t).1.2 j)
    (hNoContactS : ∀ (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ),
      ∀ᵐ (p : Path) ∂S, (p t).1.1 i ≠ (p t).1.2 j)
    (hPos : R.map Obs = S.map Obs) :
    ∃ G : PP → PushPath, Measurable G ∧ G ∘ Obs =ᵐ[R] canonicalReflectedPushPaths ∧
      G ∘ Obs =ᵐ[S] canonicalReflectedPushPaths := by
  let d := denseSeq ℝ≥0
  have hAt (i : ι) (j : ℕ) := exists_canonical_push_readouts_at_time hb w R S hSDER hSDERS
    hStrict hStrictS hNoContact hNoContactS hPos i (d j)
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

omit [Fintype ι] [Fintype κ] [Preorder κ] in
/-- Submeasures sharing a push readout and the same positions have the
same joint position and push law. Restriction need not preserve the
Brownian property of the unrestricted reference laws. -/
theorem map_canonicalReflectedPositionPushPaths_eq_of_position_eq
    (R S P Q : Measure Path) (hP : P ≤ R) (hQ : Q ≤ S)
    (G : PP → PushPath) (hG : Measurable G)
    (hRead : G ∘ Obs =ᵐ[R] canonicalReflectedPushPaths)
    (hReadS : G ∘ Obs =ᵐ[S] canonicalReflectedPushPaths)
    (hPos : P.map Obs = Q.map Obs) :
    P.map canonicalReflectedPositionPushPaths = Q.map canonicalReflectedPositionPushPaths := by
  let read (p : PP) : PP × PushPath := (p,G p)
  have hMeas : Measurable read := measurable_id.prodMk hG
  have hAE (μ : Measure Path) (hμ : G ∘ Obs =ᵐ[μ] canonicalReflectedPushPaths) :
      canonicalReflectedPositionPushPaths =ᵐ[μ] read ∘ Obs := by
    filter_upwards [hμ] with p hp
    exact Prod.ext rfl hp.symm
  rw [Measure.map_congr ((hAE R hRead).filter_mono (ae_mono hP)),
    Measure.map_congr ((hAE S hReadS).filter_mono (ae_mono hQ)),← Measure.map_map hMeas hObs,
    ← Measure.map_map hMeas hObs,hPos]

omit [Fintype ι] [Fintype κ] [Preorder κ] in
/-- Apply exact conditional path transport to any nonnegative measurable
physical payoff, including a regulator evaluated at a chart exit. -/
theorem lintegral_canonicalReflectedPositionPushPaths_of_map_eq
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) (F : Ω → Path) (hF : Measurable F) (ν : Measure A) (J : Kernel A Path)
    (hLaw : (P.map F).map canonicalReflectedPositionPushPaths = (J ∘ₘ ν).map canonicalReflectedPositionPushPaths)
    (payoff : PP × PushPath → ℝ≥0∞) (hPayoff : Measurable payoff) :
    (∫⁻ ω, payoff (canonicalReflectedPositionPushPaths (F ω)) ∂P) =
      ∫⁻ z, (∫⁻ p, payoff (canonicalReflectedPositionPushPaths p) ∂J z) ∂ν := by
  let Read := canonicalReflectedPositionPushPaths (ι := ι) (κ := κ)
  have hPairPush : Measurable Read := measurable_canonicalReflectedPositionPushPaths
  let G : Path → ℝ≥0∞ := payoff ∘ Read
  have hG : Measurable G := hPayoff.comp (hPairPush)
  calc
    _ = ∫⁻ p, G p ∂P.map F := (lintegral_map hG hF).symm
    _ = ∫⁻ q, payoff q ∂(P.map F).map Read := (lintegral_map hPayoff (hPairPush)).symm
    _ = ∫⁻ q, payoff q ∂(J ∘ₘ ν).map Read := by rw [hLaw]
    _ = ∫⁻ p, G p ∂(J ∘ₘ ν) := lintegral_map hPayoff (hPairPush)
    _ = _ := Measure.lintegral_bind J.aemeasurable hG.aemeasurable

end InterlacingDiffusions.Stochastic
