module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularTerminalPrimitive
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryCompactAbsorbedCDF

/-! The full cumulative row for two absorbing primal endpoints is read
from the actual reflected Siegmund partner in exchanged roles. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)

/-- The actual absorbed CDF when the absorbed member of the scalar pair
is the primal law. An initial endpoint stays at the endpoint. -/
def reverseAbsorbedRealCDF (t : ℝ≥0) (x : Icc l u) (y : Ioo l u) : ℝ :=
  if h : x.val ∈ Ioo l u then (F.absorbedPhysicalLaw t ⟨x.val,h⟩).real (Iic y.val)
  else if x.val = l then 1 else 0

@[simp] theorem reverseAbsorbedRealCDF_lower (hlu : l < u) (t : ℝ≥0) (y : Ioo l u) :
    F.reverseAbsorbedRealCDF t ⟨l,le_rfl,hlu.le⟩ y = 1 := by
  simp [reverseAbsorbedRealCDF]

@[simp] theorem reverseAbsorbedRealCDF_upper (hlu : l < u) (t : ℝ≥0) (y : Ioo l u) :
    F.reverseAbsorbedRealCDF t ⟨u,hlu.le,le_rfl⟩ y = 0 := by
  simp [reverseAbsorbedRealCDF,hlu.ne']

private theorem real_Iic_eq_one_sub_Ici (μ : Measure ℝ) [IsProbabilityMeasure μ] {z : ℝ}
    (hAtom : μ {z} = 0) : μ.real (Iic z) = 1-μ.real (Ici z) := by
  have he : μ.real (Ici z) = μ.real (Ioi z) :=
    congrArg ENNReal.toReal (measure_congr (Ioi_ae_eq_Ici' hAtom).symm)
  rw [he,← compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ]
  ring

/-- The actual full absorbed CDF, including both atoms, is the
complement of the reflected CDF with the arguments interchanged. -/
theorem reverseAbsorbedRealCDF_eq_one_sub_reflectedRealCDF
    (hlu : l < u) {t : ℝ≥0} (ht : 0 < t) (x : Icc l u) (y : Ioo l u) :
    F.reverseAbsorbedRealCDF t x y =
      1-F.reflectedRealCDF t ⟨y.val,Ioo_subset_Icc_self y.property⟩ x.val := by
  have hAl : l-1 < l := by linarith
  have huC : u < u+1 := by linarith
  let y' : Icc l u := ⟨y.val,Ioo_subset_Icc_self y.property⟩
  let Y := F.reflected y'
  let μ := P.map (Y.path t)
  have hY : Measurable (Y.path t) := ((Y.path_adapted t).mono (ℱ.le t)).measurable
  have hSupport : ∀ᵐ ω ∂P, Y.path t ω ∈ Icc l u :=
    (Y.path_regular E.regular (mem_univ _) hAl hlu huC (subset_univ _)).mono fun _ h => h.2 t
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  change F.reverseAbsorbedRealCDF t x y = 1-μ.real (Iic x.val)
  by_cases hx : x.val ∈ Ioo l u
  · let x' : Ioo l u := ⟨x.val,hx⟩
    let ν := F.absorbedPhysicalLaw t x'
    have hX : Measurable ((F.absorbed x').path t) :=
      (((F.absorbed x').path_adapted t).mono (ℱ.le t)).measurable
    let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
    have hAtom : ν {y.val} = 0 := (F.absorbed x').absorbedLaw_singleton_interior
      E.regular.dual hx.1 hx.2 (subset_univ _) ht y.property
    have hCDF : μ.real (Iic x.val) = ν.real (Ici y.val) := F.cdf y x' t
    simpa only [reverseAbsorbedRealCDF,dite_eq_left hx,← hCDF] using real_Iic_eq_one_sub_Ici ν hAtom
  · have hx' : x.val = l ∨ x.val = u := by
      rcases lt_or_eq_of_le x.property.1 with hl | hl
      · exact Or.inr (le_antisymm x.property.2 (le_of_not_gt fun hu => hx ⟨hl,hu⟩))
      · exact Or.inl hl.symm
    rcases hx' with hxl | hxu
    · have hX : x = (⟨l,le_rfl,hlu.le⟩ : Icc l u) := Subtype.ext hxl
      have hAtom : μ {l} = 0 :=
        Y.fixedTime_singleton_zero E.regular (mem_univ _) hAl hlu huC (subset_univ _) ht l
      have hMass : μ (Iic l) = 0 := by
        rw [← hAtom,show μ = P.map (Y.path t) from rfl,
          Measure.map_apply hY measurableSet_Iic,Measure.map_apply hY (measurableSet_singleton _)]
        apply measure_congr
        filter_upwards [hSupport] with ω hω
        exact propext ⟨fun h => le_antisymm h hω.1,fun h => h.le⟩
      rw [hX,F.reverseAbsorbedRealCDF_lower hlu]
      change 1 = 1-μ.real (Iic l)
      simp [Measure.real,hMass]
    · have hX : x = (⟨u,hlu.le,le_rfl⟩ : Icc l u) := Subtype.ext hxu
      have hMass : μ (Iic u) = 1 := by
        rw [show μ = P.map (Y.path t) from rfl,Measure.map_apply hY measurableSet_Iic]
        exact (mem_ae_iff_prob_eq_one (hY measurableSet_Iic)).mp
          (hSupport.mono fun _ h => h.2)
      rw [hX,F.reverseAbsorbedRealCDF_upper hlu]
      change 0 = 1-μ.real (Iic u)
      simp [Measure.real,hMass]

/-- The same source CDF is the actual reflected upper tail, including
when the absorbed primal start is one of its endpoints. -/
theorem reverseAbsorbedRealCDF_eq_reflected_tail
    (hlu : l < u) {t : ℝ≥0} (ht : 0 < t) (x : Icc l u) (y : Ioo l u) :
    F.reverseAbsorbedRealCDF t x y =
      (P.map ((F.reflected ⟨y.val,Ioo_subset_Icc_self y.property⟩).path t)).real (Ici x.val) := by
  let Y := F.reflected ⟨y.val,Ioo_subset_Icc_self y.property⟩
  let μ := P.map (Y.path t)
  have hY : Measurable (Y.path t) := ((Y.path_adapted t).mono (ℱ.le t)).measurable
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have hAtom : μ {x.val} = 0 := Y.fixedTime_singleton_zero E.regular (mem_univ _)
    (by linarith) hlu (by linarith) (subset_univ _) ht x.val
  rw [F.reverseAbsorbedRealCDF_eq_one_sub_reflectedRealCDF hlu ht]
  change 1-μ.real (Iic x.val) = μ.real (Ici x.val)
  rw [real_Iic_eq_one_sub_Ici μ hAtom]
  ring

/-- Joint continuity up to both absorbing start endpoints, at positive
times and for interior terminal thresholds. -/
theorem continuous_reverseAbsorbedRealCDF_joint
    (hlu : l < u) (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u)) :
    Continuous (fun q : Ioi (0 : ℝ≥0) × Icc l u × Ioo l u =>
      F.reverseAbsorbedRealCDF q.1.val q.2.1 q.2.2) := by
  let e (q : Ioi (0 : ℝ≥0) × Icc l u × Ioo l u) : Ioi (0 : ℝ≥0) × Icc l u × ℝ :=
    (q.1, ⟨q.2.2.val,Ioo_subset_Icc_self q.2.2.property⟩,q.2.1.val)
  have he : Continuous e :=
    continuous_fst.prodMk (((continuous_subtype_val.comp continuous_snd.snd).subtype_mk _).prodMk
      (continuous_subtype_val.comp continuous_snd.fst))
  refine ((continuous_const (y := (1 : ℝ))).sub ((F.continuous_reflectedRealCDF_joint hlu hNull L hb).comp he)).congr ?_
  intro q
  exact (F.reverseAbsorbedRealCDF_eq_one_sub_reflectedRealCDF hlu q.1.property q.2.1 q.2.2).symm
/-- The reflected partner supplies the genuine interior starting derivative
of the full absorbed row. Its Lebesgue density carries the negative sign
from differentiating an upper tail. -/
theorem reverseAbsorbedRealCDF_start_hasDerivAt
    (hlu : l < u) (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
    (R : ScalarDiffusionRegularOn a b (Ioo l u))
    {t : ℝ≥0} (ht : 0 < t) (x y : Ioo l u) :
    HasDerivAt (fun z => F.reverseAbsorbedRealCDF t (projIcc l u hlu.le z) y)
      (-F.reflectedLebesgueDensity hlu hNull L hb R t y.val x.val) x.val := by
  have hd := (hasDerivAt_const x.val (1 : ℝ)).sub
    (F.reflectedClosedRealCDF_terminal_hasDerivAt hlu hNull L hb R ht y.val x)
  simp only [zero_sub] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds x.property] with z hz
  have hY : y.val ∈ Icc l u := Ioo_subset_Icc_self y.property
  have hZ : z ∈ Icc l u := Ioo_subset_Icc_self hz
  change F.reverseAbsorbedRealCDF t (projIcc l u hlu.le z) y =
    1 - F.reflectedClosedRealCDF hlu t y.val z
  rw [F.reverseAbsorbedRealCDF_eq_one_sub_reflectedRealCDF hlu ht,
    projIcc_of_mem hlu.le hZ,F.reflectedClosedRealCDF_eq_of_mem hlu t hY]
/-- In the exchanged orientation, the lower-left block entry of the
absorbing primal is the normalized starting derivative of the genuine
reflected dual density. -/
theorem reverseAbsorbed_diffusionTerminalC_eq_reflected_deriv
    (hlu : l < u) (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) {c k : ℝ}
    {D : ScalarInteriorExhaustion (Ioo l u) c}
    (G : ScalarStartLaw.LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
    (hc : c ∈ Ioo l u) (hk : 0 < k)
    {t : ℝ≥0} (ht : 0 < t) (mhat : ℝ → ℝ) (x y : Ioo l u) :
    diffusionTerminalC
      (ScalarStartLaw.actualLifetimeRegularDensity G (dualInteriorRegular (E := E))
        hNull hc hk t) mhat x.val y.val =
      (deriv (fun z => F.reflectedLebesgueDensity hlu hNull L hb R t z x.val) y.val) / mhat x.val := by
  rw [diffusionTerminalC,
    (F.reflectedLebesgueDensity_start_hasDerivAt hlu hNull L hb R G hc hk ht y x).deriv]
  ring


end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
