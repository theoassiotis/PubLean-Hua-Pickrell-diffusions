module

public import HuaPickrell.MatrixSpectralFeller
public import HuaPickrell.MatrixProcessInvariant

/-! The native matrix kernels and the spectral theorem use the same Hermitian
matrices with two presentations of the Borel structure. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ZeroAtInfty

namespace HuaPickrell.MatrixProcess

def nativeHermitianHomeomorph (n : ℕ) : CauchyMoments.HermitianMatrix n ≃ₜ Hermitian n :=
  Homeomorph.refl _

def nativeHermitianEquiv (n : ℕ) : CauchyMoments.HermitianMatrix n ≃ᵐ Hermitian n :=
  (nativeHermitianHomeomorph n).toMeasurableEquiv

theorem deterministic_comp_symm {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (e : E ≃ᵐ F) :
    (Kernel.deterministic e e.measurable).comp (Kernel.deterministic e.symm e.symm.measurable) =
      Kernel.id := by
  rw [Kernel.deterministic_comp_deterministic, Kernel.id]
  congr 1
  exact funext e.apply_symm_apply

/-- Express the actual native matrix semigroup on the Borel presentation
used by the paper's spectral map. -/
def transportMatrixSemigroup {n : ℕ} (M : MarkovSemigroup (CauchyMoments.HermitianMatrix n)) :
    MarkovSemigroup (Hermitian n) := by
  let e := nativeHermitianEquiv n
  let F := Kernel.deterministic e e.measurable
  let G := Kernel.deterministic e.symm e.symm.measurable
  refine ⟨fun t => F.comp ((M.kernel t).comp G), fun t => ?_, ?_, ?_⟩
  · let _ := M.isMarkov t
    infer_instance
  · rw [M.zero, Kernel.id_comp]
    exact deterministic_comp_symm e
  · intro t u
    have h : G.comp F = Kernel.id := deterministic_comp_symm e.symm
    rw [M.add]
    symm
    calc
      _ = F.comp ((M.kernel u).comp (G.comp (F.comp ((M.kernel t).comp G)))) := by
        simp only [Kernel.comp_assoc]
      _ = F.comp ((M.kernel u).comp ((G.comp F).comp ((M.kernel t).comp G))) := by
        rw [Kernel.comp_assoc G F]
      _ = _ := by rw [h, Kernel.id_comp, Kernel.comp_assoc]

theorem transportMatrixSemigroup_kernel {n : ℕ} (M : MarkovSemigroup (CauchyMoments.HermitianMatrix n))
    (t : Time) (H : Hermitian n) :
    (transportMatrixSemigroup M).kernel t H =
      (M.kernel t ((nativeHermitianEquiv n).symm H)).map (nativeHermitianEquiv n) := by
  let e := nativeHermitianEquiv n
  change (Kernel.deterministic e e.measurable).comp
    ((M.kernel t).comp (Kernel.deterministic e.symm e.symm.measurable)) H = _
  rw [Kernel.deterministic_comp_eq_map e.measurable, Kernel.comp_deterministic_eq_comap,
    Kernel.map_apply _ e.measurable, Kernel.comap_apply]

theorem transportMatrixSemigroup_isFeller {n : ℕ}
    (M : MarkovSemigroup (CauchyMoments.HermitianMatrix n)) (hM : IsFeller M) :
    IsFeller (transportMatrixSemigroup M) := by
  intro f
  let e := nativeHermitianHomeomorph n
  obtain ⟨v, hv, hLim⟩ := hM (f.comp e.toCocompactMap)
  let R : C₀(CauchyMoments.HermitianMatrix n, ℝ) →L[ℝ] C₀(Hermitian n, ℝ) :=
    (ZeroAtInftyContinuousMap.compLinearMap e.symm.toCocompactMap).mkContinuous 1 (fun g => by
      rw [one_mul]
      change ‖(g.comp e.symm.toCocompactMap).toBCF‖ ≤ ‖g.toBCF‖
      exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun H =>
        g.toBCF.norm_coe_le_norm (e.symm H))
  have hR : R (f.comp e.toCocompactMap) = f := by
    ext H
    change f (e (e.symm H)) = f H
    rw [e.apply_symm_apply]
  refine ⟨fun t => R (v t), ?_, hR ▸ (R.continuous.tendsto _).comp hLim⟩
  intro t H
  change v t (e.symm H) = kernelAction ((transportMatrixSemigroup M).kernel t) f H
  rw [hv t (e.symm H)]
  simp only [kernelAction, transportMatrixSemigroup_kernel]
  exact (integral_map_of_stronglyMeasurable (nativeHermitianEquiv n).measurable
    (f := fun A : Hermitian n => f A) f.continuous.stronglyMeasurable).symm

end HuaPickrell.MatrixProcess
