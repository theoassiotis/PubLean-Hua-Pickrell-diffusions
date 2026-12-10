module

public import InterlacingDiffusions.Stochastic.PositiveTimeCenteredPathLaw
public import InterlacingDiffusions.Stochastic.ReflectedCouplingCanonicalSDER
public import MatrixBougerol.CanonicalItoTimeShift

/-! The recentered tail uses the literal restarted Brownian drivers and
their independence from the new canonical past. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open MatrixBougerol.CanonicalItoTimeShift

namespace InterlacingDiffusions.Stochastic.PositiveTimePathLaw

open ContinuousPathHorizon

section MeasurablePrefix

variable {E G : Type*} [MetricSpace E] [MetricSpace G]
  [SecondCountableTopology E] [SecondCountableTopology G]
  [MeasurableSpace E] [MeasurableSpace G] [BorelSpace E] [BorelSpace G]
  [AddCommGroup G] [ContinuousSub G]

/-- The entire restarted coordinate history through time t only uses
the original canonical prefix through time s+t. -/
theorem measurable_shiftCentered_prefix (s t : ℝ≥0) :
    Measurable[canonicalFiltration (E := E × G) (s+t)]
      (fun p : C(ℝ≥0,E × G) => fun r : Iic t => shiftCentered s p r.val) := by
  let : MeasurableSpace C(ℝ≥0,E × G) := canonicalFiltration (E := E × G) (s+t)
  apply Measurable.of_eval
  intro r
  have hAdapt := Filtration.stronglyAdapted_natural
    (fun t : ℝ≥0 => (ContinuousMap.measurable_eval (X := ℝ≥0) (Y := E × G) t).stronglyMeasurable)
  have ht : s+r.val ≤ s+t := by gcongr; exact r.property
  have hs : s ≤ s+t := le_add_of_nonneg_right t.coe_nonneg
  have hm : Measurable (fun p : C(ℝ≥0,E × G) => p (s + r.val)) :=
    ((hAdapt _).mono (canonicalFiltration.mono ht)).measurable
  have hn : Measurable (fun p : C(ℝ≥0,E × G) => p s) :=
    ((hAdapt _).mono (canonicalFiltration.mono hs)).measurable
  simpa only [shiftCentered,recenter_apply,shift_apply,add_zero,Pi.sub_apply] using hm.fst.prodMk (hm.snd.sub hn.snd)

end MeasurablePrefix

section Drivers

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "V" => ReflectedPathValues ι κ
local notation "Path" => C(ℝ≥0,V)

omit [Fintype ι] [Fintype κ] in
@[simp] theorem canonicalReflectedDriver_shiftCentered_apply
    (i : ι) (s t : ℝ≥0) (p : Path) :
    canonicalReflectedDriver i (shiftCentered s p t) =
      canonicalReflectedDriver i (p (s+t))-canonicalReflectedDriver i (p s) := by
  simp only [shiftCentered,recenter_apply,shift_apply,add_zero,canonicalReflectedDriver,
    ContinuousMap.coe_mk,Prod.snd_sub,Pi.sub_apply]

/-- The scalar Brownian contracts persist on the canonical law of the
literal centered restart. -/
theorem centeredRestart_driver_contract (ν : Measure Path) [IsProbabilityMeasure ν]
    (s : ℝ≥0) (i : ι)
    (hB : IsBrownianReal (fun (t : ℝ≥0) (p : Path) => canonicalReflectedDriver i (p t)) ν)
    (hInd : ∀ u v : ℝ≥0, u ≤ v → Indep
      (MeasurableSpace.comap (fun p : Path => canonicalReflectedDriver i (p v) -
        canonicalReflectedDriver i (p u)) inferInstance) (canonicalFiltration (E := V) u) ν) :
    let Q := ν.map (shiftCentered s)
    let B (t : ℝ≥0) (p : Path) := canonicalReflectedDriver i (p t)
    IsBrownianReal B Q ∧
      ∀ u v : ℝ≥0, u ≤ v → Indep
        (MeasurableSpace.comap (fun p => B v p-B u p) inferInstance)
        (canonicalFiltration (E := V) u) Q := by
  intro Q B
  let T : Path → Path := shiftCentered s
  have hT : Measurable T := measurable_shiftCentered s
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hBs := shiftedBrownian_isBrownian hB s
  have he (t : ℝ≥0) (p : Path) : B t (T p) = shiftedBrownian B s t p :=
    canonicalReflectedDriver_shiftCentered_apply i s t p
  have hID : IdentDistrib T (id : Path → Path) ν Q := ⟨hT.aemeasurable,measurable_id.aemeasurable,
    (Measure.map_id (μ := Q)).symm⟩
  refine ⟨⟨⟨fun D => ?_⟩,Eventually.of_forall fun p => (canonicalReflectedDriver i).continuous.comp p.continuous⟩,?_⟩
  · let F (p : Path) (t : D) := B t.val p
    have hF : Measurable F := Measurable.of_eval fun t =>
      (canonicalReflectedDriver i).continuous.measurable.comp (ContinuousMap.measurable_eval t.val)
    have hLaw : HasLaw (F ∘ T) (BrownianReal.projectiveFamily D) ν := by
      apply (hBs.hasLaw D).congr
      exact Eventually.of_forall fun p => funext fun t => he t.val p
    exact (hID.comp hF).hasLaw hLaw
  · intro u v huv
    let l (p : Path) := B v p-B u p
    let r (p : Path) (t : Iic u) := p t.val
    have hl : Measurable l :=
      ((canonicalReflectedDriver i).continuous.measurable.comp (ContinuousMap.measurable_eval v)).sub
        ((canonicalReflectedDriver i).continuous.measurable.comp (ContinuousMap.measurable_eval u))
    have hr : Measurable r := Measurable.of_eval fun t => ContinuousMap.measurable_eval t.val
    have ha : Measurable[shiftedFiltration (canonicalFiltration (E := V)) s u] (r ∘ T) :=
      measurable_shiftCentered_prefix s u
    have hInd' := indep_of_indep_of_le_right
      (shiftedBrownian_increment_indep (canonicalFiltration (E := V)) B hInd s u v huv)
      (measurable_iff_comap_le.mp ha)
    have heL : (fun p => shiftedBrownian B s v p-shiftedBrownian B s u p) = l ∘ T :=
      funext fun p => by simp only [Function.comp_apply,l,he]
    rw [heL] at hInd'
    have h := (indepFun_iff_map_prod_eq_prod_map_map
      (hl.comp hT).aemeasurable (hr.comp hT).aemeasurable).1 hInd'
    rw [canonicalFiltration_eq_comap]
    apply (indepFun_iff_map_prod_eq_prod_map_map hl.aemeasurable hr.aemeasurable).2
    calc
      _ = ν.map ((fun p => (l p,r p)) ∘ T) := (hID.comp (hl.prodMk hr)).map_eq.symm
      _ = (ν.map (l ∘ T)).prod (ν.map (r ∘ T)) := h
      _ = _ := by simp only [(hID.comp hl).map_eq,(hID.comp hr).map_eq,Function.comp_id]

end Drivers

end InterlacingDiffusions.Stochastic.PositiveTimePathLaw
