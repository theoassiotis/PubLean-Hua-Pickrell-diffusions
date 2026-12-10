module

public import HuaPickrell.MultilevelGibbsLaw
public import InterlacingDiffusions.Kernel.MultilevelPhysicalProduct
import Mathlib.Tactic

/-! Measurable rowwise transport of the ordered Gibbs link product. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Multilevel

namespace HuaPickrell.Multilevel

theorem map_kernel_comp_readout {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (κ : Kernel A A) (η : Kernel B B)
    (f : A → B) (hf : Measurable f)
    (hκ : ∀ x, Measure.map f (κ x) = η (f x)) :
    Measure.map f (κ ∘ₘ μ) = η ∘ₘ (μ.map f) := by
  have hker : (Kernel.deterministic f hf) ∘ₖ κ = η ∘ₖ (Kernel.deterministic f hf) := by
    rw [Kernel.deterministic_comp_eq_map, Kernel.comp_deterministic_eq_comap]
    ext x S hS
    rw [Kernel.map_apply _ hf, Kernel.comap_apply]
    exact congrArg (fun m : Measure B => m S) (hκ x)
  rw [← Measure.deterministic_comp_eq_map, Measure.comp_assoc, hker,
    ← Measure.comp_assoc, Measure.deterministic_comp_eq_map]
  exact hf

theorem map_compProd_readouts {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) [SFinite μ] (κ : Kernel A B) [IsSFiniteKernel κ]
    (η : Kernel C D) [IsSFiniteKernel η]
    (f : A → C) (g : B → D) (hf : Measurable f) (hg : Measurable g)
    (hκ : ∀ x, Measure.map g (κ x) = η (f x)) :
    Measure.map (Prod.map f g) (μ ⊗ₘ κ) = (μ.map f) ⊗ₘ η := by
  ext S hS
  rw [Measure.map_apply (hf.prodMap hg) hS,
    Measure.compProd_apply ((hf.prodMap hg) hS), Measure.compProd_apply hS,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hf]
  apply lintegral_congr
  intro x
  rw [← hκ x]
  have hmS : MeasurableSet (Prod.mk (f x) ⁻¹' S) :=
    hS.preimage (measurable_const.prodMk measurable_id)
  exact (Measure.map_apply hg hmS).symm

theorem map_lowerRowsLink_readouts
    {A B : ℕ → Type*} [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableSpace (B n)]
    (κ : ∀ n, Kernel (A (n + 1)) (A n)) [∀ n, IsMarkovKernel (κ n)]
    (η : ∀ n, Kernel (B (n + 1)) (B n)) [∀ n, IsMarkovKernel (η n)]
    (read : ∀ n, A n → B n) (hm : ∀ n, Measurable (read n))
    (hlink : ∀ n x, Measure.map (read n) (κ n x) = η n (read (n + 1) x)) :
    ∀ n x, Measure.map (mapLowerRows read n) (lowerRowsLink κ n x) =
      lowerRowsLink η n (read n x) := by
  intro n
  induction n with
  | zero =>
    intro x
    simp only [lowerRowsLink, Kernel.const_apply]
    rw [Measure.map_dirac' (measurable_mapLowerRows read hm 0)]
    rfl
  | succ n ih =>
    intro x
    ext S hS
    rw [Measure.map_apply (measurable_mapLowerRows read hm (n + 1)) hS]
    change (κ n ⊗ₖ (lowerRowsLink κ n).comap Prod.snd measurable_snd) x
        (mapLowerRows read (n + 1) ⁻¹' S) =
      (η n ⊗ₖ (lowerRowsLink η n).comap Prod.snd measurable_snd) (read (n + 1) x) S
    rw [Kernel.compProd_apply ((measurable_mapLowerRows read hm (n + 1)) hS),
      Kernel.compProd_apply hS]
    simp only [Kernel.comap_apply]
    rw [← hlink n x,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hS) (hm n)]
    apply lintegral_congr
    intro y
    rw [← ih y]
    have hmS : MeasurableSet (Prod.mk (read n y) ⁻¹' S) :=
      hS.preimage (measurable_const.prodMk measurable_id)
    exact (Measure.map_apply (measurable_mapLowerRows read hm n) hmS).symm

/-- The full ordered product of adjacent normalized links commutes with
rowwise readout, once each adjacent link does. -/
theorem map_gibbs_readouts
    {A B : ℕ → Type*} [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableSpace (B n)]
    (κ : ∀ n, Kernel (A (n + 1)) (A n)) [∀ n, IsMarkovKernel (κ n)]
    (η : ∀ n, Kernel (B (n + 1)) (B n)) [∀ n, IsMarkovKernel (η n)]
    (read : ∀ n, A n → B n) (hm : ∀ n, Measurable (read n))
    (hlink : ∀ n x, Measure.map (read n) (κ n x) = η n (read (n + 1) x))
    (N : ℕ) (ν : Measure (A N)) [SFinite ν] :
    Measure.map (mapRowArray read N) (ν ⊗ₘ lowerRowsLink κ N) =
      (ν.map (read N)) ⊗ₘ lowerRowsLink η N :=
  map_compProd_readouts ν (lowerRowsLink κ N) (lowerRowsLink η N)
    (read N) (mapLowerRows read N) (hm N) (measurable_mapLowerRows read hm N)
    (map_lowerRowsLink_readouts κ η read hm hlink N)

end HuaPickrell.Multilevel
