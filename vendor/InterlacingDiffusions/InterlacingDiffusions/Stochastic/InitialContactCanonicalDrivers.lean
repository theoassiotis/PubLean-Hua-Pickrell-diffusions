module

public import InterlacingDiffusions.Stochastic.CenteredHistoryIndependence
public import InterlacingDiffusions.Stochastic.CenteredCanonicalDrivers
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftPrefix

/-! Brownian past independence through the common start, from literal
canonical positive-time restarts. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw
open ContinuousPathHorizon

section History

variable {E G : Type*} [MetricSpace E] [MetricSpace G]
  [MeasurableSpace E] [MeasurableSpace G] [BorelSpace E] [BorelSpace G]
  [SecondCountableTopology E] [SecondCountableTopology G] [AddCommGroup G] [ContinuousSub G]

omit [MetricSpace E] [MetricSpace G] [BorelSpace E] [BorelSpace G]
  [SecondCountableTopology E] [SecondCountableTopology G] in
private theorem centeredHistory_eq_comap {Ω : Type*} (R : ℝ≥0 → Ω → E × G) (a s : ℝ≥0) :
    centeredHistory R a s = MeasurableSpace.comap
      (fun p (t : Icc a s) => ((R t.val p).1,(R t.val p).2-(R a p).2)) inferInstance := by
  exact (MeasurableSpace.comap_process_pi _).symm

/-- Independence from every sufficiently early restarted canonical past
implies independence from the canonical past through the common start. -/
theorem indep_canonicalFiltration_of_centered_restarts
    (ν : Measure C(ℝ≥0,E × G)) [IsProbabilityMeasure ν] (x₀ : E)
    (hInit : ∀ᵐ p ∂ν, p 0 = (x₀,0))
    (a : ℕ → ℝ≥0) (hAnti : Antitone a) (hLim : Tendsto a atTop (𝓝 0))
    (s : ℝ≥0) {A : Type*} [MeasurableSpace A] (F : C(ℝ≥0,E × G) → A) (hF : Measurable F)
    (hRest : ∀ n, a n ≤ s → Indep (MeasurableSpace.comap F inferInstance)
      (centeredHistory (fun t (p : C(ℝ≥0,E × G)) => p t) (a n) s) ν) :
    Indep (MeasurableSpace.comap F inferInstance) (canonicalFiltration (E := E × G) s) ν := by
  classical
  let Path := C(ℝ≥0,E × G)
  let R (t : ℝ≥0) (p : Path) := if p 0 = (x₀,0) then p t else (x₀,0)
  have hGood : MeasurableSet {p : Path | p 0 = (x₀,0)} :=
    measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const
  have hRm (t : ℝ≥0) : StronglyMeasurable (R t) :=
    (Measurable.ite hGood (ContinuousMap.measurable_eval t) measurable_const).stronglyMeasurable
  have hRa : ∀ᵐ p ∂ν, ∀ t, R t p = p t := hInit.mono fun p hp t => ite_eq_left hp
  have hRc (p : Path) : Continuous (fun t => R t p) := by
    by_cases he : p 0 = (x₀,0)
    · simpa only [R,ite_eq_left he] using p.continuous
    · simp only [R,ite_eq_right he,continuous_const]
  have hR₀ : ∀ p, R 0 p = (x₀,0) := fun p => by by_cases he : p 0 = (x₀,0) <;> simp [R,he]
  have hPast (n : ℕ) (hn : a n ≤ s) : Indep (MeasurableSpace.comap F inferInstance)
      (centeredHistory R (a n) s) ν := by
    rw [centeredHistory_eq_comap]
    have h := hRest n hn
    rw [centeredHistory_eq_comap] at h
    exact IndepFun.congr h (EventuallyEq.rfl) (hRa.mono fun p hp => funext fun t => by simp only [hp])
  have hAll := indep_natural_of_indep_centered_restarts ν R hRm hRc x₀ hR₀ a hAnti hLim s F hF hPast
  have hComap : Filtration.natural R hRm s = MeasurableSpace.comap
      (fun p (t : Iic s) => R t.val p) inferInstance := by
    exact Filtration.natural_eq_comap R hRm s
  rw [canonicalFiltration_eq_comap]
  rw [hComap] at hAll
  exact IndepFun.congr hAll (EventuallyEq.rfl) (hRa.mono fun p hp => funext fun t => hp t.val)

/-- Restricting a restarted path to a prefix gives exactly the centered
history of the original path on the corresponding positive interval. -/
theorem centeredHistory_eq_comap_restart
    (a s : ℝ≥0) (has : a ≤ s) :
    centeredHistory (fun t (p : C(ℝ≥0,E × G)) => p t) a s =
      MeasurableSpace.comap (shiftCentered (E := E) (G := G) a)
        (canonicalFiltration (E := E × G) (s-a)) := by
  rw [canonicalFiltration_eq_comap,MeasurableSpace.comap_comp,MeasurableSpace.comap_process_pi]
  apply le_antisymm
  · apply iSup_le
    intro t
    let r : Iic (s-a) := ⟨t.val-a,tsub_le_tsub_right t.property.2 a⟩
    refine (le_iSup _ r).trans' (le_of_eq ?_)
    congr 1
    funext p
    change ((p t.val).1,(p t.val).2-(p a).2) = shiftCentered a p (t.val-a)
    simp only [shiftCentered,recenter_apply,shift_apply,add_zero,add_tsub_cancel_of_le t.property.1]
  · apply iSup_le
    intro r
    let t : Icc a s := ⟨a+r.val,le_self_add,by
      calc
        a+r.val ≤ a+(s-a) := add_le_add le_rfl (show r.val ≤ s-a from r.property)
        _ = s := add_tsub_cancel_of_le has⟩
    refine (le_iSup _ t).trans' (le_of_eq ?_)
    congr 1
    funext p
    change shiftCentered a p r.val = ((p (a+r.val)).1,(p (a+r.val)).2-(p a).2)
    simp only [shiftCentered,recenter_apply,shift_apply,add_zero]

end History

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "V" => ReflectedPathValues ι κ
local notation "Path" => C(ℝ≥0,V)

/-- The actual driver increments recover their independence from the
full natural past once the restarted laws have that independence. -/
theorem canonicalReflectedDriver_indep_of_centered_restarts
    (ν : Measure Path) [IsProbabilityMeasure ν] (x₀ : (ι → ℝ) × (κ → ℝ))
    (hInit : ∀ᵐ p ∂ν, p 0 = (x₀,0))
    (a : ℕ → ℝ≥0) (hAnti : Antitone a) (hLim : Tendsto a atTop (𝓝 0)) (i : ι)
    (hInd : ∀ (n : ℕ) (s t : ℝ≥0), s ≤ t → Indep
      (MeasurableSpace.comap (fun p : Path => canonicalReflectedDriver i (p t) -
        canonicalReflectedDriver i (p s)) inferInstance)
      (canonicalFiltration (E := V) s) (ν.map (shiftCentered (a n)))) :
    ∀ s t : ℝ≥0, s ≤ t → Indep
      (MeasurableSpace.comap (fun p : Path => canonicalReflectedDriver i (p t) -
        canonicalReflectedDriver i (p s)) inferInstance) (canonicalFiltration (E := V) s) ν := by
  intro s t hst
  let D (u : ℝ≥0) (p : Path) := canonicalReflectedDriver i (p u)
  have hD (u : ℝ≥0) : Measurable (D u) :=
    (canonicalReflectedDriver i).continuous.measurable.comp (ContinuousMap.measurable_eval u)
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
    dsimp only [L,T,D]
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
