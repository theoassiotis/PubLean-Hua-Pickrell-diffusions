module

public import HuaPickrell.MultilevelScalarEndpoints
public import HuaPickrell.ScalarGaugeLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.MultilevelBottomPhysicalNonregular
import Mathlib.Tactic

/-! The full-line lifetime scalar kernel agrees with the actual affine diffusion. -/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions InterlacingDiffusions.Stochastic
  InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace HuaPickrell.Multilevel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Time → Ω → ℝ} {hB : IsBrownianReal B μ} {ℱ : Filtration Time mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ r t, r ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B r ω) inferInstance) (ℱ r) μ}

private def scalarBasis (hB : IsBrownianReal B μ) (ℱ : Filtration Time mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ r t, r ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B r ω) inferInstance) (ℱ r) μ) :
    BrownianBasis 1 Ω μ where
  filtration := ℱ
  B := fun _ => B
  brownian := fun _ => hB
  adapted := fun _ => hBa
  independentPaths := iIndepFun.of_subsingleton
  incrementIndependent := by
    intro r t hrt
    apply indep_of_indep_of_le_left (hind r t hrt)
    exact MeasurableSpace.comap_le_comap_of_eq_comp
      (fun x : ℝ => fun _ : Fin 1 => x) (by fun_prop) rfl
  coordinateIncrementIndependent := fun _ => hind

local notation "whole" => (univ : Set ℝ)

variable {c d : ℝ} {E : ScalarInteriorExhaustion whole 0}
  (F : LifetimeScalarKernelFamily a (fun x => c * x + d) E hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, μ N = 0 → MeasurableSet[ℱ 0] N)

local notation "R" => affine_regular c d

private theorem bottom_mass_one : ∀ t x, F.interiorTransition R t x univ = 1 :=
  bottomInteriorTransition_mass_one_of_both_inaccessible F R (mem_univ 0) one_pos (mem_univ 0)
    (affine_feller_endpoints c d).1 (affine_feller_endpoints c d).2

set_option backward.isDefEq.respectTransparency false in
private theorem scalarSolution_of_bottom
    (x : whole) (Z : RandomInitialBottomLifetime F R (fun _ => x)) :
    IsScalarSolution (fun z => c * z + d) (scalarBasis hB ℱ hBa hind) x.val Z.path := by
  let D := scalarBasis hB ℱ hBa hind
  let K : Time → Ω → ℝ := fun t ω => sigma (Z.path t ω)
  let b (x : ℝ) := c * x + d
  have hCont := (Z.ae_live_geometry (bottom_mass_one F)).mono fun _ h => h.1
  have hσ : Continuous sigma := by unfold sigma a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  have hKa : StronglyAdapted ℱ K := fun t => hσ.comp_stronglyMeasurable (Z.adapted t)
  have hKc : ∀ᵐ ω ∂μ, Continuous (fun t => K t ω) := hCont.mono fun _ h => hσ.comp h
  have hDb : ∀ᵐ ω ∂μ, Continuous (fun t => b (Z.path t ω)) := hCont.mono fun _ h => hb.comp h
  refine ⟨Eventually.of_forall Z.initial, Z.adapted, hCont, fun _ => hKa, fun _ => hKc, ?_, ?_⟩
  · filter_upwards [hDb] with ω hω
    intro t i
    exact (hω.comp continuous_real_toNNReal).intervalIntegrable 0 (t : ℝ)
  · choose U hU using fun j : ℕ => Z.exists_livePrefix (bottom_mass_one F) x (j : ℝ≥0)
    have hLoc (j : ℕ) :=
      MatrixBougerol.ContinuousLocalItoLocality.continuousLocalIto_prefix_locality
        hB ℱ hBa hind (U j).noise K (U j).noise_adapted hKa
        (U j).noise_continuous hKc
    filter_upwards [ae_all_iff.mpr hLoc, ae_all_iff.mpr fun j => (U j).integral_equation,
      ae_all_iff.mpr fun j => (U j).noise_prefix, ae_all_iff.mpr fun j => (U j).drift_prefix]
      with ω hL hEq hN hDrift
    intro t i
    obtain ⟨j, hj⟩ := exists_nat_ge t
    have hI := hL j t (fun r hr => by
      change (U j).noise r ω = sigma (Z.path r ω)
      rw [hN j r (hr.trans hj), hU j, sigma]) t le_rfl
    have hInt : (∫ r in Ioc (0 : ℝ) (t : ℝ), (U j).drift r.toNNReal ω) =
        ∫ r in Ioc (0 : ℝ) (t : ℝ), b (Z.path r.toNNReal ω) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hrt : r.toNNReal ≤ t := by simpa using Real.toNNReal_mono hr.2
      change (U j).drift r.toNNReal ω = b (Z.path r.toNNReal ω)
      rw [hDrift j r.toNNReal (hrt.trans hj), hU j]
    have heq := hEq j t hj
    rw [hI, hU j, Z.initial, hInt] at heq
    change Z.path t ω = x.val + continuousLocalIto hB ℱ hBa hind K hKa hKc t ω + _
    linarith only [heq]

include hNull in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The native lifetime kernel has the actual affine Hua–Pickrell law. -/
theorem affine_lifetime_kernel (x : whole) (t : Time) :
    F.kernel R (x,t) = (ScalarEndpoint.semigroup c d).kernel t x.val := by
  let hMass := bottom_mass_one F
  let Z := (exists_randomInitialBottomLifetime F R (fun N _ => hNull N)
    (fun _ => x) measurable_const).some
  let D := scalarBasis hB ℱ hBa hind
  have hZ : IsScalarSolution (fun z => c * z + d) D x.val Z.path :=
    scalarSolution_of_bottom F x Z
  obtain ⟨Y, hY, hU, hLaw⟩ := ScalarEndpoint.exists_unique_scalarSolution_with_transition D c d x.val
  have hYZ := (hU _ hZ).mono fun _ h => h t
  have ht := hLaw 0 t univ MeasurableSet.univ
  have hYmap : μ.map (Y t) = (ScalarEndpoint.semigroup c d).kernel t x.val := by
    ext A hA
    have he := ht A hA
    rw [zero_add, Measure.restrict_univ] at he
    rw [he]
    rw [lintegral_congr_ae (hY.initial.mono fun _ h => congrArg
      (fun z => (ScalarEndpoint.semigroup c d).kernel t z A) h)]
    simp
  have hL := Z.observation_restart x hMass 0 t (A := univ) MeasurableSet.univ
  simp only [zero_add, Measure.restrict_univ] at hL
  have hInitial : Z.observation x 0 = fun _ => x := funext (Z.observation_zero x)
  rw [hInitial] at hL
  have he : μ.map (Z.observation x t) = F.interiorTransition R t x := by
    simpa [Measure.map_const, Measure.dirac_bind (F.interiorTransition R t).measurable] using hL
  have hObs : Subtype.val ∘ Z.observation x t =ᵐ[μ] Z.path t :=
    (Z.ae_observation_coe x hMass).mono fun _ h => h t
  rw [← F.interiorTransition_map R x t, ← he, Measure.map_map measurable_subtype_coe
    (((Z.observation_adapted x t).mono (ℱ.le t)).measurable),
    Measure.map_congr hObs, ← Measure.map_congr hYZ, hYmap]

end HuaPickrell.Multilevel
