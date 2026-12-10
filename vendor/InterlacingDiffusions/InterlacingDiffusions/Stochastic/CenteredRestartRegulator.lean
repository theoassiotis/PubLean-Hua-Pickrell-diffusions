module

public import InterlacingDiffusions.Stochastic.PositiveTimeCenteredPathLaw
public import InterlacingDiffusions.Stochastic.RandomInitialReflectedCanonicalGeometry
public import InterlacingDiffusions.Reflection.Restart

/-! The canonical regulator of a centered restart is the literal
translated Stieltjes measure of its original regulator. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory
open scoped NNReal ProbabilityTheory
open ProbabilityTheory
open InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

/-- Translate measurable support under the Stieltjes restart. -/
theorem restartStieltjes_ae_of_ae
    (k : StieltjesFunction ℝ≥0) (hk : Continuous k) (s : ℝ≥0)
    (A : Set ℝ≥0) (hA : MeasurableSet A) (h : ∀ᵐ t ∂k.measure, t ∈ A) :
    ∀ᵐ t ∂(restartStieltjes k hk s).measure, s+t ∈ A := by
  have hAct : k.measure Aᶜ = 0 := ae_iff.mp h
  rw [ae_iff,restartStieltjes_measure]
  let B := (fun t : ℝ≥0 => s+t) ⁻¹' Aᶜ
  have hB : MeasurableSet B := hA.compl.preimage (continuous_const.add continuous_id).measurable
  change k.measure.comap (fun t : ℝ≥0 => s+t) B = 0
  rw [Measure.comap_apply _ (fun _ _ h => add_left_cancel h)
    (fun _ hm => measurableSet_add_nnreal_image s hm) _ hB]
  exact measure_mono_null (image_preimage_subset _ _) hAct

open ContinuousPathHorizon

variable {E G : Type*} [MetricSpace E] [MetricSpace G]
  [SecondCountableTopology E] [SecondCountableTopology G]
  [MeasurableSpace E] [MeasurableSpace G] [BorelSpace E] [BorelSpace G]
  [AddCommGroup G] [ContinuousSub G]

/-- Centering an additive regulator on a continuous tail gives the
same canonical Stieltjes function as translated increments. -/
theorem canonicalPathRegulator_shiftCentered
    (read : C(G,ℝ)) (hSub : ∀ x y : G, read (x-y) = read x-read y)
    (p : C(ℝ≥0,E × G)) (s : ℝ≥0)
    (hm : Monotone (fun t => read (p t).2)) :
    let read' := read.comp (⟨Prod.snd,continuous_snd⟩ : C(E × G,G))
    let k := canonicalPathRegulator read' p
    ∃ hk : Continuous k,
      canonicalPathRegulator read' (shiftCentered s p) = restartStieltjes k hk s := by
  intro read' k
  have he (t : ℝ≥0) : k t = read (p t).2 :=
    congrFun (canonicalPathRegulator_eq (p := read') (f := p) hm) t
  have hk : Continuous k := (read.continuous.comp p.continuous.snd).congr fun t => (he t).symm
  have hRead (t : ℝ≥0) : read' (shiftCentered s p t) = read (p (s+t)).2-read (p s).2 := by
    simp only [shiftCentered,recenter_apply,shift_apply,add_zero,read',ContinuousMap.comp_apply,
      ContinuousMap.coe_mk,hSub]
  have hh : Monotone (fun t => read' (shiftCentered s p t)) := by
    intro x y hxy
    change read' (shiftCentered s p x) ≤ read' (shiftCentered s p y)
    rw [hRead,hRead]
    have hxy' : s+x ≤ s+y := add_le_add le_rfl hxy
    exact sub_le_sub_right (hm hxy') _
  refine ⟨hk,?_⟩
  ext t
  rw [congrFun (canonicalPathRegulator_eq hh), hRead, restartStieltjes_apply, he, he]

/-- Monotonicity, zero initialization, and the literal wall support all
persist on the canonical measure of the centered restart. -/
theorem ae_canonicalContact_of_shiftCentered
    (ν : Measure C(ℝ≥0,E × G)) (s : ℝ≥0)
    (read : C(G,ℝ)) (hSub : ∀ x y : G, read (x-y) = read x-read y)
    (gap : C(E,ℝ))
    (h : ∀ᵐ (p : C(ℝ≥0,E × G)) ∂ν,
      Monotone (fun t => read (p t).2) ∧
        ∀ᵐ t ∂(canonicalPathRegulator
          (read.comp (⟨Prod.snd,continuous_snd⟩ : C(E × G,G))) p).measure, gap (p t).1 = 0) :
    ∀ᵐ (p : C(ℝ≥0,E × G)) ∂ν.map (shiftCentered s),
      Monotone (fun t => read (p t).2) ∧ read (p 0).2 = 0 ∧
        ∀ᵐ t ∂(canonicalPathRegulator
          (read.comp (⟨Prod.snd,continuous_snd⟩ : C(E × G,G))) p).measure, gap (p t).1 = 0 := by
  let read' := read.comp (⟨Prod.snd,continuous_snd⟩ : C(E × G,G))
  let gap' := gap.comp (⟨Prod.fst,continuous_fst⟩ : C(E × G,E))
  let W (n : ℕ) (p : C(ℝ≥0,E × G)) := ContinuousPathHorizon.restrict n (shiftCentered s p)
  let Z (t : ℝ≥0) (p : C(ℝ≥0,E × G)) := shiftCentered s p t
  have hT : Measurable (shiftCentered (E := E) (G := G) s) := measurable_shiftCentered s
  have hLaw (n : ℕ) : IdentDistrib (W n) (ContinuousPathHorizon.restrict n) ν (ν.map (shiftCentered s)) := by
    have hR := ContinuousPathHorizon.measurable_restrict (E := E × G) n
    exact ⟨(hR.comp hT).aemeasurable,hR.aemeasurable,(Measure.map_map hR hT).symm⟩
  apply ae_regulator_support_of_windows (fun _ => ν) Z W (fun n => Eventually.of_forall fun _ _ => rfl)
    hLaw read' gap'
  intro n
  filter_upwards [h] with p hp
  let k := canonicalPathRegulator read' p
  have hc (t : ℝ≥0) : k t = read (p t).2 := congrFun (canonicalPathRegulator_eq (p := read') hp.1) t
  obtain ⟨hk,hShift⟩ := canonicalPathRegulator_shiftCentered read hSub p s hp.1
  change canonicalPathRegulator read' (shiftCentered s p) = restartStieltjes k hk s at hShift
  have hRead (t : ℝ≥0) : read' (Z t p) = (restartStieltjes k hk s) t := by
    simp only [Z,shiftCentered,recenter_apply,shift_apply,add_zero,read',ContinuousMap.comp_apply,
      ContinuousMap.coe_mk,hSub,restartStieltjes_apply,hc]
  have hGap (t : ℝ≥0) : gap' (Z t p) = gap (p (s+t)).1 := rfl
  have hsupp : ∀ᵐ t ∂(restartStieltjes k hk s).measure, gap' (Z t p) = 0 := by
    let A : Set ℝ≥0 := {t | gap (p t).1 = 0}
    have hA : MeasurableSet A := measurableSet_eq_fun
      (gap.continuous.comp p.continuous.fst).measurable measurable_const
    exact (restartStieltjes_ae_of_ae k hk s A hA hp.2).mono fun t ht => (hGap t).trans ht
  refine ⟨?_,?_,?_⟩
  · rw [hRead,restartStieltjes_apply,add_zero,sub_self]
  · intro u _ v _ huv
    change read' (Z u p) ≤ read' (Z v p)
    rw [hRead,hRead]
    exact (restartStieltjes k hk s).mono huv
  · intro u v huv _ hnot
    have hNull : (restartStieltjes k hk s).measure (Ioc u v) = 0 :=
      measure_mono_null (fun t ht => hnot t ⟨ht.1.le,ht.2⟩) (ae_iff.mp hsupp)
    rw [hRead,hRead]
    exact stieltjes_eq_of_measure_Ioc_zero _ huv hNull

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
