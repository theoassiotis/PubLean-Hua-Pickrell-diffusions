module

public import InterlacingDiffusions.Stochastic.CanonicalReflectedPushReadout
public import InterlacingDiffusions.Stochastic.MeasurableWeakLawLimit
public import MatrixBougerol.JointInMeasureConvergence
public import Mathlib.Topology.Metrizable.ContinuousMap

/-! The laws of continuous positions together with finitely many
individual regulator observations are measurable in the row parameter. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1800
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology
open MatrixBougerol.JointInMeasureConvergence
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic

variable {A ι κ : Type*} [MeasurableSpace A] [Fintype ι] [Fintype κ] [Preorder κ]

local notation "V" => ReflectedPathValues ι κ
local notation "Path" => C(ℝ≥0,V)
local notation "PP" => C(ℝ≥0,(ι → ℝ) × (κ → ℝ))
local notation "Obs" => canonicalReflectedPositions (ι := ι) (κ := κ)
local notation "hObs" => measurable_canonicalReflectedPositions (ι := ι) (κ := κ)

omit [Fintype ι] [Fintype κ] [Preorder κ] in
/-- Read one of the two regulator coordinates at a prescribed time. -/
def canonicalPushAt (side : Bool) (i : ι) (t : ℝ≥0) (p : Path) : ℝ :=
  if side then (p t).2.2.1 i else (p t).2.1 i

/-- A finite vector of regulator values can be adjoined to the continuous
position law measurably, using only the Borel law of those positions. -/
theorem measurable_canonicalPositionAndPushReadout
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (w : InterlacingWallIndices ι κ) (ν : A → Measure Path)
    [∀ x, IsProbabilityMeasure (ν x)]
    (hSDER : ∀ x, HasCanonicalReflectedSDER (ν x) a b I w)
    (hStrict : ∀ x, ∀ᵐ (p : Path) ∂ν x, ∀ t : ℝ≥0, StrictMono (p t).1.2)
    (hNoContact : ∀ x (t : ℝ≥0), 0 < t → ∀ (i : ι) (j : κ),
      ∀ᵐ (p : Path) ∂ν x, (p t).1.1 i ≠ (p t).1.2 j)
    (hPos : Measurable (fun x => (ν x).map (fun (p : Path) => canonicalReflectedPositions p)))
    (S : Finset ℝ≥0) :
    Measurable (fun x => (ν x).map (fun p : Path =>
      (canonicalReflectedPositions p,
        fun v : Bool × ι × S => canonicalPushAt v.1 v.2.1 v.2.2.val p))) := by
  let : PseudoMetricSpace PP := TopologicalSpace.pseudoMetrizableSpacePseudoMetric PP
  let J := Bool × ι × S
  let wall (v : J) := if v.1 then w.upper v.2.1 else w.lower v.2.1
  let F (n m : ℕ) (v : J) (p : PP) : ℝ :=
    match wall v with
    | none => 0
    | some j => canonicalContactMesh (if v.1 then -1 else 1) v.2.1 j v.2.2.val n m p
  let Aout (v : J) (p : Path) : ℝ := canonicalPushAt v.1 v.2.1 v.2.2.val p
  have hFm (n m : ℕ) (v : J) : Measurable (F n m v) := by
    cases he : wall v with
    | none => simpa only [F,he] using (measurable_const : Measurable (fun _ : PP => (0 : ℝ)))
    | some j => simpa only [F,he] using
        measurable_canonicalContactMesh (if v.1 then -1 else 1) v.2.1 j v.2.2.val n m
  have hLim (x : A) (v : J) : ∃ H : ℕ → Path → ℝ,
      (∀ n, TendstoInMeasure (ν x) (fun m => F n m v ∘ Obs) atTop (H n)) ∧
      TendstoInMeasure (ν x) H atTop (Aout v) := by
    obtain ⟨hl,hu,hl₀,hu₀⟩ := canonicalReflectedSDER_contactMesh_limits
      (ν x) w (hSDER x) R.drift (hStrict x) (hNoContact x) v.2.1 v.2.2.val
    have hZ : TendstoInMeasure (ν x) (fun (_ : ℕ) (_ : Path) => (0 : ℝ)) atTop (fun _ : Path => 0) :=
      tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
        (Eventually.of_forall fun _ => tendsto_const_nhds)
    rcases v with ⟨side,i,t⟩
    cases side
    · cases he : w.lower i with
      | none =>
          refine ⟨fun _ _ => 0,fun n => ?_,?_⟩
          · simpa [F,wall,he,Function.comp_def] using hZ
          · exact TendstoInMeasure.congr_right ((hl₀ he).mono fun _ hp => hp.symm) hZ
      | some j =>
          obtain ⟨G,hG,hGl⟩ := hl j he
          exact ⟨G,fun n => by
            simpa [F,wall,he,Function.comp_def] using hG n,hGl⟩
    · cases he : w.upper i with
      | none =>
          refine ⟨fun _ _ => 0,fun n => ?_,?_⟩
          · simpa [F,wall,he,Function.comp_def] using hZ
          · exact TendstoInMeasure.congr_right ((hu₀ he).mono fun _ hp => hp.symm) hZ
      | some j =>
          obtain ⟨G,hG,hGl⟩ := hu j he
          exact ⟨G,fun n => by
            simpa [F,wall,he,Function.comp_def] using hG n,hGl⟩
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

end InterlacingDiffusions.Stochastic
