module

public import InterlacingDiffusions.Stochastic.InitialContactCanonicalDrivers

/-! Joint Brownian increments across the anchored initial time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

open ContinuousPathHorizon

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "V" => ReflectedPathValues ι κ
local notation "Path" => C(ℝ≥0,V)

/-- The original Brownian vector is independent of the full canonical past
when the exact centered restart laws have that independence. -/
theorem canonicalReflectedDriverVector_indep_of_centered_restarts
    (ν : Measure Path) [IsProbabilityMeasure ν] (x₀ : (ι → ℝ) × (κ → ℝ))
    (hInit : ∀ᵐ p ∂ν, p 0 = (x₀,0))
    (a : ℕ → ℝ≥0) (hAnti : Antitone a) (hLim : Tendsto a atTop (𝓝 0))
    (hInd : ∀ (n : ℕ) (s t : ℝ≥0), s ≤ t → Indep
      (MeasurableSpace.comap (fun p : Path => (p t).2.2.2-(p s).2.2.2) inferInstance)
      (canonicalFiltration (E := V) s) (ν.map (shiftCentered (a n)))) :
    ∀ s t : ℝ≥0, s ≤ t → Indep
      (MeasurableSpace.comap (fun p : Path => (p t).2.2.2-(p s).2.2.2) inferInstance)
      (canonicalFiltration (E := V) s) ν := by
  intro s t hst
  let D (u : ℝ≥0) (p : Path) := (p u).2.2.2
  have hD (u : ℝ≥0) : Measurable (D u) := (ContinuousMap.measurable_eval u).snd.snd.snd
  apply indep_canonicalFiltration_of_centered_restarts ν x₀ hInit a hAnti hLim s (fun p => D t p-D s p)
    ((hD t).sub (hD s))
  intro n hn
  let T : Path → Path := shiftCentered (a n)
  let L (p : Path) := D (t-a n) p-D (s-a n) p
  let H (p : Path) (r : Iic (s-a n)) := p r.val
  have hT : Measurable T := measurable_shiftCentered _
  have hL : Measurable L := (hD _).sub (hD _)
  have hH : Measurable H := Measurable.of_eval fun r => ContinuousMap.measurable_eval _
  have he (p : Path) : L (T p) = D t p-D s p := by
    funext i
    change canonicalReflectedDriver i (shiftCentered (a n) p (t-a n)) -
      canonicalReflectedDriver i (shiftCentered (a n) p (s-a n)) =
      canonicalReflectedDriver i (p t) - canonicalReflectedDriver i (p s)
    rw [canonicalReflectedDriver_shiftCentered_apply,canonicalReflectedDriver_shiftCentered_apply,
      add_tsub_cancel_of_le (hn.trans hst),add_tsub_cancel_of_le hn]
    abel
  have h := hInd n (s-a n) (t-a n) (tsub_le_tsub_right hst _)
  rw [canonicalFiltration_eq_comap] at h
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hL.aemeasurable hH.aemeasurable).1 h
  rw [Measure.map_map (hL.prodMk hH) hT,Measure.map_map hL hT,Measure.map_map hH hT] at hmap
  have hPull := (indepFun_iff_map_prod_eq_prod_map_map (hL.comp hT).aemeasurable (hH.comp hT).aemeasurable).2 hmap
  rw [centeredHistory_eq_comap_restart _ _ hn,canonicalFiltration_eq_comap,MeasurableSpace.comap_comp]
  change IndepFun (fun p => D t p-D s p) (H ∘ T) ν
  exact (funext he : L ∘ T = _).symm ▸ hPull

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
