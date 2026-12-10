module

public import HuaPickrell.CayleyPaths
public import HuaPickrell.CheckpointTheorems
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Cayley transport of the actual Hua–Pickrell semigroup and invariant
law to the ordered eigenangle cut of the circle. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace HuaPickrell.Cayley

/-- Ordered angles on the open cut `(-π,π)` used in §6.3. -/
abbrev AngleChamber (n : ℕ) :=
  {θ : Fin n → ℝ // Monotone θ ∧ ∀ i, θ i ∈ Ioo (-Real.pi) Real.pi}

theorem half_mem_cut {r : ℝ} (hr : r ∈ Ioo (-Real.pi) Real.pi) :
    r / 2 ∈ Ioo (-(Real.pi/2)) (Real.pi/2) :=
  ⟨by linarith only [hr.1], by linarith only [hr.2]⟩

theorem angle_tan_half {r : ℝ} (hr : r ∈ Ioo (-Real.pi) Real.pi) :
    angle (Real.tan (r / 2)) = r := by
  unfold angle
  rw [Real.arctan_tan (half_mem_cut hr).1 (half_mem_cut hr).2]
  ring

/-- The simultaneous coordinate transform and inverse tangent on this cut. -/
def angleEquiv (n : ℕ) : Chamber n ≃ₜ AngleChamber n where
  toFun x := ⟨angles x, angle_strictMono.monotone.comp x.property, fun _ => angle_mem_openCut _⟩
  invFun θ := ⟨fun i => Real.tan (θ.val i / 2), by
    intro i j hij
    apply angle_strictMono.le_iff_le.mp
    rw [angle_tan_half (θ.property.2 i), angle_tan_half (θ.property.2 j)]
    exact θ.property.1 hij⟩
  left_inv x := Subtype.ext (funext fun i => tan_half_angle (x.val i))
  right_inv θ := Subtype.ext (funext fun i => angle_tan_half (θ.property.2 i))
  continuous_toFun := (continuous_angles n).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have hEval : Continuous (fun θ : AngleChamber n => θ.val i) := by
      have hc : Continuous (fun θ : Fin n → ℝ => θ i) := continuous_apply i
      have hv : Continuous (Subtype.val : AngleChamber n → (Fin n → ℝ)) := continuous_subtype_val
      simpa only [Function.comp_def] using hc.comp hv
    have hcoord : Continuous (fun θ : AngleChamber n => θ.val i / (2 : ℝ)) :=
      hEval.div_const 2
    exact Real.continuousOn_tan_Ioo.comp_continuous hcoord (fun θ => half_mem_cut (θ.property.2 i))

theorem angleBackward_comp_forward (n : ℕ) :
    (Kernel.deterministic ((angleEquiv n).symm : AngleChamber n → Chamber n)
      (angleEquiv n).symm.continuous.measurable).comp
      (Kernel.deterministic (angleEquiv n) (angleEquiv n).continuous.measurable) = Kernel.id := by
  rw [Kernel.deterministic_comp_deterministic, Kernel.id]
  congr 1
  exact funext (angleEquiv n).symm_apply_apply

theorem angleForward_comp_backward (n : ℕ) :
    (Kernel.deterministic (angleEquiv n) (angleEquiv n).continuous.measurable).comp
      (Kernel.deterministic ((angleEquiv n).symm : AngleChamber n → Chamber n)
        (angleEquiv n).symm.continuous.measurable) = Kernel.id := by
  rw [Kernel.deterministic_comp_deterministic, Kernel.id]
  congr 1
  exact funext (angleEquiv n).apply_symm_apply

/-- Conjugating a finite-level semigroup by the actual Cayley map. -/
def angleSemigroup {n : ℕ} (P : MarkovSemigroup (Chamber n)) : MarkovSemigroup (AngleChamber n) := by
  let F := Kernel.deterministic (angleEquiv n) (angleEquiv n).continuous.measurable
  let G := Kernel.deterministic ((angleEquiv n).symm : AngleChamber n → Chamber n)
    (angleEquiv n).symm.continuous.measurable
  refine ⟨fun t => F.comp ((P.kernel t).comp G), fun t => ?_, ?_, ?_⟩
  · let _ := P.isMarkov t
    infer_instance
  · rw [P.zero, Kernel.id_comp]
    exact angleForward_comp_backward n
  · intro t u
    have h : G.comp F = Kernel.id := angleBackward_comp_forward n
    rw [P.add]
    symm
    calc
      _ = F.comp ((P.kernel u).comp (G.comp (F.comp ((P.kernel t).comp G)))) := by
        simp only [Kernel.comp_assoc]
      _ = F.comp ((P.kernel u).comp ((G.comp F).comp ((P.kernel t).comp G))) := by
        rw [Kernel.comp_assoc G F]
      _ = _ := by rw [h, Kernel.id_comp, Kernel.comp_assoc]

/-- The transition measure is exactly the pushforward of the original
finite Hua–Pickrell transition at the inverse Cayley coordinate. -/
theorem angleSemigroup_kernel {n : ℕ} (P : MarkovSemigroup (Chamber n)) (t : Time)
    (θ : AngleChamber n) : (angleSemigroup P).kernel t θ =
      ((P.kernel t) ((angleEquiv n).symm θ)).map (angleEquiv n) := by
  change (Kernel.deterministic (angleEquiv n) (angleEquiv n).continuous.measurable).comp
    ((P.kernel t).comp (Kernel.deterministic (angleEquiv n).symm (angleEquiv n).symm.continuous.measurable)) θ = _
  rw [Kernel.deterministic_comp_eq_map (angleEquiv n).continuous.measurable,
    Kernel.comp_deterministic_eq_comap, Kernel.map_apply _ (angleEquiv n).continuous.measurable,
    Kernel.comap_apply]

/-- The Cayley pushforward retains the actual invariant probability. -/
theorem angleSemigroup_invariant {n : ℕ} (P : MarkovSemigroup (Chamber n))
    (ν : ProbabilityMeasure (Chamber n)) (hν : IsInvariant P ν) :
    IsInvariant (angleSemigroup P) (ν.map (angleEquiv n)) := by
  intro t
  let F := Kernel.deterministic (angleEquiv n) (angleEquiv n).continuous.measurable
  let G := Kernel.deterministic ((angleEquiv n).symm : AngleChamber n → Chamber n)
    (angleEquiv n).symm.continuous.measurable
  have hv : ((ν.map (angleEquiv n) :
      ProbabilityMeasure (AngleChamber n)) : Measure (AngleChamber n)) = F ∘ₘ (ν : Measure (Chamber n)) := by
    rw [Measure.deterministic_comp_eq_map (angleEquiv n).continuous.measurable]
    rfl
  rw [hv]
  change (F.comp ((P.kernel t).comp G)) ∘ₘ (F ∘ₘ (ν : Measure (Chamber n))) = _
  have h : G.comp F = Kernel.id := angleBackward_comp_forward n
  rw [← Measure.comp_assoc, ← Measure.comp_assoc, Measure.comp_assoc (η := G) (κ := F),
    h, Measure.id_comp, hν t]

end HuaPickrell.Cayley
