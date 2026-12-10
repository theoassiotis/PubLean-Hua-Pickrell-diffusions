module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualKMSpeedDetailedBalance
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedReferenceApproximation
public import Mathlib.MeasureTheory.Integral.Prod

/-! The ordered chamber speed integrals of locally supported two-coordinate
tests, as literal iterated scalar speed integrals. -/

@[expose] public section
noncomputable section

open Set Function Filter MeasureTheory
open scoped ENNReal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)

local notation "J" => interiorStrictChamber I 2
local notation "μ" => scalarSpeedMeasure a b I c k
local notation "m" => chamberSpeedMeasure a b I c k 2

private def orderedPairInterior (I : Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 < p.2 ∧ p.1 ∈ I ∧ p.2 ∈ I}

private theorem measurableSet_orderedPairInterior (hI : IsOpen I) :
    MeasurableSet (orderedPairInterior I) :=
  (measurableSet_lt measurable_fst measurable_snd).inter
    ((measurable_fst hI.measurableSet).inter (measurable_snd hI.measurableSet))

private theorem map_withDensity_comp {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (ν : Measure S) (F : S → T) (hF : Measurable F) (w : T → ℝ≥0∞) (hw : Measurable w) :
    (ν.withDensity (w ∘ F)).map F = (ν.map F).withDensity w := by
  ext A hA
  rw [Measure.map_apply hF hA,withDensity_apply _ (hF hA),withDensity_apply _ hA,
    setLIntegral_map hA hw hF]
  rfl

include R hc hk in
set_option maxHeartbeats 900000 in
private theorem map_chamberSpeedMeasure_rankTwo :
    (m).map (fun z : J => (z.val 0,z.val 1)) = ((μ).prod μ).restrict (orderedPairInterior I) := by
  let e := MeasurableEquiv.piFinTwo (fun _ => ℝ)
  let read : J → ℝ × ℝ := e ∘ Subtype.val
  have hRead : Measurable read := e.measurable.comp measurable_subtype_coe
  let D := orderedPairInterior I
  have hD : MeasurableSet D := measurableSet_orderedPairInterior R.isOpen
  have hd : e ⁻¹' D = J := by
    ext z
    change (z 0 < z 1 ∧ z 0 ∈ I ∧ z 1 ∈ I) ↔ StrictMono z ∧ ∀ i, z i ∈ I
    constructor
    · intro h
      refine ⟨Fin.strictMono_iff_lt_succ.mpr ?_,?_⟩
      · intro i
        fin_cases i
        exact h.1
      · intro i
        fin_cases i
        · exact h.2.1
        · exact h.2.2
    · rintro ⟨h,hI⟩
      exact ⟨h (show (0 : Fin 2) < 1 by decide),hI 0,hI 1⟩
  let ν : Measure J := interiorChamberReferenceMeasure volume I
  have hν : ν.map Subtype.val = (volume : Measure (Fin 2 → ℝ)).restrict J := by
    rw [show ν = (volume : Measure (Fin 2 → ℝ)).comap Subtype.val from
      interiorChamberReferenceMeasure_volume R.isOpen,
      map_comap_subtype_coe (isOpen_interiorStrictChamber R.isOpen 2).measurableSet]
  have hLeb : (volume : Measure (Fin 2 → ℝ)).map e = (volume : Measure ℝ).prod volume := by
    rw [volume_pi]
    exact (measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure ℝ))).map_eq
  have hRev : ν.map read = ((volume : Measure ℝ).prod volume).restrict D := by
    rw [show read = e ∘ Subtype.val from rfl,← Measure.map_map e.measurable measurable_subtype_coe,hν,← hd,← hLeb]
    ext A hA
    rw [Measure.map_apply e.measurable hA,Measure.restrict_apply (e.measurable hA),
      Measure.restrict_apply hA,Measure.map_apply e.measurable (hA.inter hD),preimage_inter]
  let d (x : ℝ) := ENNReal.ofReal (scalarSpeedWeight a b I c k x)
  let w (p : ℝ × ℝ) := d p.1*d p.2
  have hdM : Measurable d := (scalarSpeedWeight_measurable R hc hk).ennreal_ofReal
  have hw : Measurable w := (hdM.comp measurable_fst).mul (hdM.comp measurable_snd)
  have hDensity : (fun z => ENNReal.ofReal (chamberSpeedWeight a b I c k 2 z)) = w ∘ read := by
    funext z
    have h0 := z.property.2 0
    have h1 := z.property.2 1
    change ENNReal.ofReal (∏ i : Fin 2, scalarSpeedDensity a b c k (z.val i)) = d (z.val 0)*d (z.val 1)
    rw [Fin.prod_univ_two,ENNReal.ofReal_mul (R.speedDensity_pos hk h0).le]
    simp only [d,scalarSpeedWeight,indicator_of_mem h0,indicator_of_mem h1]
  change (ν.withDensity _).map read = _
  rw [hDensity,map_withDensity_comp ν read hRead w hw,hRev,← restrict_withDensity hD]
  change _ = ((volume.withDensity d).prod (volume.withDensity d)).restrict D
  rw [prod_withDensity hdM hdM]

include R hc hk in
set_option maxHeartbeats 900000 in
/-- Ordered compact tests are integrable against a locally continuous pair
weight, and the chamber pairing is the literal iterated scalar pairing. -/
theorem rankTwoSpeed_integrable_and_integral_ordered_product
    {O : Set ℝ} (hOI : O ⊆ I) (H : ℝ → ℝ → ℝ)
    (hH : ContinuousOn (uncurry H) (O ×ˢ O))
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfK : HasCompactSupport f) (hgK : HasCompactSupport g)
    (hfO : tsupport f ⊆ O) (hgO : tsupport g ⊆ O)
    (hSep : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, x < y) :
    Integrable (fun z : J => H (z.val 0) (z.val 1)*(f (z.val 0)*g (z.val 1))) m ∧
    (∫ z : J, H (z.val 0) (z.val 1)*(f (z.val 0)*g (z.val 1)) ∂m) =
      ∫ x, (∫ y, H x y*g y ∂μ)*f x ∂μ := by
  let D := orderedPairInterior I
  let S := tsupport f ×ˢ tsupport g
  let T (p : ℝ × ℝ) := (H p.1 p.2*g p.2)*f p.1
  have hS : MeasurableSet S := (isClosed_tsupport f).measurableSet.prod (isClosed_tsupport g).measurableSet
  have hSD : S ⊆ D := fun p hp => ⟨hSep _ hp.1 _ hp.2,hOI (hfO hp.1),hOI (hgO hp.2)⟩
  have hT0 (p : ℝ × ℝ) (hp : p ∉ S) : T p = 0 := by
    by_cases hpf : p.1 ∈ tsupport f
    · have hpg : p.2 ∉ tsupport g := fun hpg => hp ⟨hpf,hpg⟩
      simp [T,image_eq_zero_of_notMem_tsupport hpg]
    · simp [T,image_eq_zero_of_notMem_tsupport hpf]
  have hTC : ContinuousOn T S :=
    ((hH.mono (Set.prod_mono hfO hgO)).mul (hg.comp continuous_snd).continuousOn).mul
      (hf.comp continuous_fst).continuousOn
  obtain ⟨C,hC⟩ := (hfK.prod hgK).exists_bound_of_continuousOn hTC
  have hFinite : ((μ).prod μ) S < ∞ := by
    rw [show S = _ from rfl,Measure.prod_prod]
    exact ENNReal.mul_lt_top
      (scalarSpeedMeasure_lt_top_of_compact R hc hk hfK (hfO.trans hOI))
      (scalarSpeedMeasure_lt_top_of_compact R hc hk hgK (hgO.trans hOI))
  have hTI : Integrable T ((μ).prod μ) := by
    have hi : IntegrableOn T S ((μ).prod μ) :=
      (integrableOn_const (C := C) hFinite.ne).mono' (hTC.aestronglyMeasurable hS)
        ((ae_restrict_mem hS).mono hC)
    apply (hi.integrable_indicator hS).congr
    exact ae_of_all _ (fun p => by by_cases hp : p ∈ S <;> simp [hp,hT0])
  let read (z : J) := (z.val 0,z.val 1)
  have hm : Measurable read :=
    ((measurable_pi_apply 0).comp measurable_subtype_coe).prodMk
      ((measurable_pi_apply 1).comp measurable_subtype_coe)
  have hMap : (m).map read = ((μ).prod μ).restrict D := map_chamberSpeedMeasure_rankTwo R hc hk
  have hIntMapped : Integrable T ((m).map read) := hMap.symm ▸ hTI.mono_measure Measure.restrict_le_self
  have hR (z : J) : (T ∘ read) z = H (z.val 0) (z.val 1)*(f (z.val 0)*g (z.val 1)) := by
    dsimp only [T,read,Function.comp_apply]
    ring
  refine ⟨((integrable_map_measure hIntMapped.aestronglyMeasurable hm.aemeasurable).mp hIntMapped).congr
    (ae_of_all _ hR),?_⟩
  calc
    _ = ∫ z, (T ∘ read) z ∂m := integral_congr_ae (ae_of_all _ fun z => (hR z).symm)
    _ = ∫ p, T p ∂(m).map read := (integral_map hm.aemeasurable hIntMapped.aestronglyMeasurable).symm
    _ = ∫ p, T p ∂((μ).prod μ) := by
      rw [hMap]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => hT0 p (fun h => hp (hSD h))
    _ = _ := by
      rw [integral_prod T hTI]
      simp only [T,integral_mul_const]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
