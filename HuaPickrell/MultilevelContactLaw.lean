module

public import HuaPickrell.MultilevelContactOccupation
public import InterlacingDiffusions.Stochastic.ReflectedCouplingPathLaw
public import InterlacingDiffusions.Analysis.ConvergenceChangeMeasure
public import Mathlib.MeasureTheory.Integral.Prod

/-! Literal occupation-limit transport through the whole reflected bundle.

The bundle retains joint positions, both original regulators, and drivers.
Equal laws of this bundle transfer the actual curvature-in-probability
identity. Equality of separate one-time position laws is not an input here.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory
open InterlacingDiffusions.Stochastic
open LaguerreGeneral.Internal

namespace HuaPickrell

/-- Every error event in convergence in probability is a measurable readout
of the common bundle law. Both the approximants and their target transfer. -/
theorem tendstoInMeasure_of_identDistrib_bundle
    {Ω Ξ A : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace A]
    {μ : Measure Ω} {ν : Measure Ξ} {F : Ω → A} {G : Ξ → A}
    (hLaw : IdentDistrib F G μ ν) (f : ℕ → A → ℝ) (hf : ∀ n, Measurable (f n))
    (g : A → ℝ) (hg : Measurable g)
    (h : TendstoInMeasure μ (fun n => f n ∘ F) atTop (g ∘ F)) :
    TendstoInMeasure ν (fun n => f n ∘ G) atTop (g ∘ G) := by
  rw [tendstoInMeasure_iff_dist] at h ⊢
  intro ε hε
  have he (n : ℕ) :
      ν {ω | ε ≤ dist (f n (G ω)) (g (G ω))} =
        μ {ω | ε ≤ dist (f n (F ω)) (g (F ω))} :=
    (hLaw.measure_mem_eq (measurableSet_le measurable_const ((hf n).dist hg))).symm
  simpa only [Function.comp_apply, he] using h ε hε

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "Bundle" => C(Time, ReflectedPathValues ι κ)

/-- The literal source gap X−Y is used for both faces. Its curvature
weight contains the original noises of both moving coordinates. -/
def canonicalContactOccupation (a₀ : ℝ → ℝ) (q : Bundle → Time)
    (i : ι) (j : κ) (n : ℕ) (p : Bundle) : ℝ :=
  ∫ r in Ioc (0 : ℝ) (q p : ℝ),
    softAbsoluteCurvature (1 / (n+1 : ℝ))
      ((p r.toNNReal).1.1 i - (p r.toNNReal).1.2 j) *
        (2 * a₀ ((p r.toNNReal).1.1 i) + 2 * a₀ ((p r.toNNReal).1.2 j))

/-- The chosen original regulator, evaluated at the same observed clock. -/
def canonicalContactPush (lower : Bool) (q : Bundle → Time) (i : ι) (p : Bundle) : ℝ :=
  if lower then (p (q p)).2.1 i else (p (q p)).2.2.1 i

omit [Fintype ι] [Fintype κ] in
theorem measurable_canonicalContactOccupation (a₀ : ℝ → ℝ) (ha : Continuous a₀)
    (q : Bundle → Time) (hq : Measurable q) (i : ι) (j : κ) (n : ℕ) :
    Measurable (canonicalContactOccupation a₀ q i j n) := by
  let H (z : Bundle × ℝ) : ℝ :=
    softAbsoluteCurvature (1 / (n+1 : ℝ))
      ((z.1 z.2.toNNReal).1.1 i - (z.1 z.2.toNNReal).1.2 j) *
        (2 * a₀ ((z.1 z.2.toNNReal).1.1 i) + 2 * a₀ ((z.1 z.2.toNNReal).1.2 j))
  have hX : Continuous (fun z : Bundle × ℝ => (z.1 z.2.toNNReal).1.1 i) := by fun_prop
  have hY : Continuous (fun z : Bundle × ℝ => (z.1 z.2.toNNReal).1.2 j) := by fun_prop
  have hH : Continuous H :=
    ((InterlacingDiffusions.Stochastic.LinearTraceOccupation.continuous_curvature _
      (by positivity)).comp (hX.sub hY)).mul
      ((continuous_const.mul (ha.comp hX)).add (continuous_const.mul (ha.comp hY)))
  let U : Set (Bundle × ℝ) := {z | 0 < z.2 ∧ z.2 ≤ (q z.1 : ℝ)}
  have hU : MeasurableSet U :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_coe_nnreal_real.comp (hq.comp measurable_fst)))
  have hm := (hH.stronglyMeasurable.indicator hU).integral_prod_right' (ν := volume)
  have he : (fun p : Bundle => ∫ r : ℝ, U.indicator H (p,r)) =
      canonicalContactOccupation a₀ q i j n := by
    funext p
    change (∫ r : ℝ, (Ioc (0 : ℝ) (q p : ℝ)).indicator (fun r => H (p,r)) r) = _
    rw [integral_indicator measurableSet_Ioc]
    rfl
  rw [he] at hm
  exact hm.measurable

theorem measurable_canonicalContactPush (lower : Bool) (q : Bundle → Time)
    (hq : Measurable q) (i : ι) : Measurable (canonicalContactPush lower q i) := by
  have he : Measurable (fun p : Bundle => p (q p)) :=
    continuous_eval.measurable.comp (measurable_id.prodMk hq)
  cases lower
  · exact ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp
      (measurable_snd.comp he))))
  · exact (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp he))

/-- Equality of the entire position/regulator bundle laws transports the
literal bracket occupation limit to twice the chosen original push, at
the same measurable path clock. No local time is introduced by definition. -/
theorem canonicalContactOccupation_limit_of_equal_bundle_laws
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ)
    (F : Ω → Bundle) (G : Ξ → Bundle) (hF : Measurable F) (hG : Measurable G)
    (hLaw : μ.map F = ν.map G)
    (a₀ : ℝ → ℝ) (ha : Continuous a₀) (q : Bundle → Time) (hq : Measurable q)
    (i : ι) (j : κ) (lower : Bool)
    (h : TendstoInMeasure μ
      (fun n => canonicalContactOccupation a₀ q i j n ∘ F) atTop
      ((fun p => 2 * canonicalContactPush lower q i p) ∘ F)) :
    TendstoInMeasure ν (fun n => canonicalContactOccupation a₀ q i j n ∘ G) atTop
      ((fun p => 2 * canonicalContactPush lower q i p) ∘ G) :=
  tendstoInMeasure_of_identDistrib_bundle ⟨hF.aemeasurable, hG.aemeasurable, hLaw⟩
    (canonicalContactOccupation a₀ q i j)
    (measurable_canonicalContactOccupation a₀ ha q hq i j)
    (fun p => 2 * canonicalContactPush lower q i p)
    (measurable_const.mul (measurable_canonicalContactPush lower q hq i)) h

/-- First transport the raw prefix limit through a finite absolutely
continuous Doob change of law, then through equality of the full canonical
bundle law. This retains the literal approximation and original push. -/
theorem canonicalContactOccupation_limit_of_ac_and_equal_bundle_laws
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μraw μtilt : Measure Ω) [IsFiniteMeasure μtilt] (ν : Measure Ξ)
    (hAC : μtilt ≪ μraw)
    (F : Ω → Bundle) (G : Ξ → Bundle) (hF : Measurable F) (hG : Measurable G)
    (hLaw : μtilt.map F = ν.map G)
    (a₀ : ℝ → ℝ) (ha : Continuous a₀) (q : Bundle → Time) (hq : Measurable q)
    (i : ι) (j : κ) (lower : Bool)
    (h : TendstoInMeasure μraw
      (fun n => canonicalContactOccupation a₀ q i j n ∘ F) atTop
      ((fun p => 2 * canonicalContactPush lower q i p) ∘ F)) :
    TendstoInMeasure ν (fun n => canonicalContactOccupation a₀ q i j n ∘ G) atTop
      ((fun p => 2 * canonicalContactPush lower q i p) ∘ G) := by
  apply canonicalContactOccupation_limit_of_equal_bundle_laws μtilt ν F G hF hG hLaw
    a₀ ha q hq i j lower
  exact InterlacingDiffusions.tendstoInMeasure_of_absolutelyContinuous hAC
    (fun n => ((measurable_canonicalContactOccupation a₀ ha q hq i j n).comp hF).aestronglyMeasurable) h

/-- Specialization to the literal Hua–Pickrell coefficient a(x)=1+x². -/
theorem hpContactOccupation_limit_of_ac_and_equal_bundle_laws
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μraw μtilt : Measure Ω) [IsFiniteMeasure μtilt] (ν : Measure Ξ)
    (hAC : μtilt ≪ μraw)
    (F : Ω → Bundle) (G : Ξ → Bundle) (hF : Measurable F) (hG : Measurable G)
    (hLaw : μtilt.map F = ν.map G)
    (q : Bundle → Time) (hq : Measurable q) (i : ι) (j : κ) (lower : Bool)
    (h : TendstoInMeasure μraw
      (fun n => canonicalContactOccupation a q i j n ∘ F) atTop
      ((fun p => 2 * canonicalContactPush lower q i p) ∘ F)) :
    TendstoInMeasure ν (fun n => canonicalContactOccupation a q i j n ∘ G) atTop
      ((fun p => 2 * canonicalContactPush lower q i p) ∘ G) :=
  canonicalContactOccupation_limit_of_ac_and_equal_bundle_laws μraw μtilt ν hAC F G hF hG
    hLaw a (by unfold a; fun_prop) q hq i j lower h

end HuaPickrell
