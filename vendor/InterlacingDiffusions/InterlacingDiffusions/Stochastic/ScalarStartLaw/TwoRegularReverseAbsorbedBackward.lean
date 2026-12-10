module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedTailFlux

/-! Classical backward jets of the full absorbed CDF when the absorbed
member of the finite regular Siegmund pair is the primal diffusion. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory Interval
open InterlacingDiffusions.Analysis
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
  (hlu : l < u) (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c k : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u) (hk : 0 < k)

local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "T" => Ioi (0 : ℝ)
local notation "S" => T ×ˢ I
local notation "bhat" => (fun z : ℝ => deriv a z - b z)
local notation "p" => F.reflectedLebesgueDensity hlu hNull L hb R
local notation "cdf" => (fun (y : I) (t x : ℝ) => F.reverseAbsorbedRealCDF t.toNNReal (projIcc l u hlu.le x) y)

include hNull hb in
/-- Joint continuity on the positive-time closed physical start strip. -/
theorem continuousOn_reverseAbsorbedRealCDF_closed_start :
    ContinuousOn (fun z : (ℝ × ℝ) × I => cdf z.2 z.1.1 z.1.2) ((T ×ˢ J) ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let Q := (T ×ˢ J) ×ˢ (univ : Set I)
  let e (z : Q) : Ioi (0 : ℝ≥0) × J × I :=
    (⟨z.val.1.1.toNNReal,Real.toNNReal_pos.mpr z.property.1.1⟩,
      projIcc l u hlu.le z.val.1.2,z.val.2)
  have he : Continuous e := (continuous_real_toNNReal.comp (continuous_fst.fst.comp continuous_subtype_val)).subtype_mk _ |>.prodMk
    ((continuous_projIcc.comp (continuous_fst.snd.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val))
  exact (F.continuous_reverseAbsorbedRealCDF_joint hlu hNull L hb).comp he

include G hc hk in
/-- Positive-time increments of the actual full absorbed cumulative in
its interior start are the time integral of the reflected dual flux. -/
theorem reverseAbsorbedRealCDF_sub_eq_integral_flux (y : I) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    {x : ℝ} (hx : x ∈ I) :
    cdf y t x - cdf y s x = ∫ r in s..t,
      (b x-deriv a x) * p r.toNNReal y.val x-a x*deriv (p r.toNNReal y.val) x := by
  have he (r : ℝ) (hr : 0 < r) : cdf y r x =
      (P.map ((F.reflected ⟨y.val,Ioo_subset_Icc_self y.property⟩).path r.toNNReal)).real (Ici x) := by
    change F.reverseAbsorbedRealCDF r.toNNReal (projIcc l u hlu.le x) y = _
    rw [F.reverseAbsorbedRealCDF_eq_reflected_tail hlu (Real.toNNReal_pos.mpr hr),
      projIcc_of_mem hlu.le (Ioo_subset_Icc_self hx)]
  rw [he t (hs.trans_le hst),he s hs]
  exact F.reflected_tail_sub_eq_integral_flux hlu hNull L hb R G hc hk y hs hst hx

include G hc hk in
/-- A genuine classical interior backward jet of the actual full
absorbed cumulative, with the dual of the reflected generator. -/
theorem exists_reverseAbsorbedRealCDF_backward_jets (y : I) :
    ∃ Q : C12JetsOn S (cdf y), ∀ t > 0, ∀ x ∈ I,
      Q.space t x 1 = -p t.toNNReal y.val x ∧
      Q.hessian t x 1 1 = -deriv (p t.toNNReal y.val) x ∧
      Q.time t x = a x * Q.hessian t x 1 1 + bhat x * Q.space t x 1 := by
  let e (v : ℝ × ℝ) := (v.1,y.val,v.2)
  have he : Continuous e := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have hP : ContinuousOn (uncurry (fun t x => p t.toNNReal y.val x)) S := by
    have h := (F.reflectedLebesgueDensity_continuousOn_positive hlu hNull L hb R).comp (f := e) he.continuousOn
      (fun _ (hv : _ ∈ S) => ⟨hv.1,mem_univ _,hv.2⟩)
    exact h.congr (fun _ _ => rfl)
  have hDP : ContinuousOn (uncurry (fun t x => deriv (p t.toNNReal y.val) x)) S := by
    have h := (F.reflectedLebesgueDensity_terminal_deriv_continuousOn hlu hNull L hb R G hc hk).comp
      (f := e) he.continuousOn (fun _ (hv : _ ∈ S) => ⟨hv.1,y.property,hv.2⟩)
    exact h.congr (fun _ _ => rfl)
  have hU : ContinuousOn (uncurry (cdf y)) S :=
    (F.continuousOn_reverseAbsorbedRealCDF_closed_start hlu hNull L hb).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hv => ⟨⟨hv.1,Ioo_subset_Icc_self hv.2⟩,mem_univ _⟩)
  have hD (r : ℝ) (hr : 0 < r) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (cdf y r) (-p r.toNNReal y.val x) x :=
    F.reverseAbsorbedRealCDF_start_hasDerivAt hlu hNull L hb R (Real.toNNReal_pos.mpr hr) ⟨x,hx⟩ y
  have hDD (r : ℝ) (hr : 0 < r) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (p r.toNNReal y.val) (deriv (p r.toNNReal y.val) x) x :=
    (F.reflectedLebesgueDensity_terminal_hasDerivAt hlu hNull L hb R G hc hk
      (Real.toNNReal_pos.mpr hr) y ⟨x,hx⟩).differentiableAt.hasDerivAt
  apply exists_cumulative_backward_jets_of_spatial_derivatives R.dual isOpen_Ioi (ordConnected_Ioi (a := (0 : ℝ)))
    hU hP hDP hD hDD
  intro s hs t _ hst x hx
  have hstI : Icc s t ⊆ T := fun _ h => hs.trans_le h.1
  change scalarDiffusionGenerator a bhat (fun w => ∫ r in s..t, cdf y r w) x = cdf y t x - cdf y s x
  rw [scalarDiffusionGenerator_timeIntegral isOpen_Ioo hst hx a bhat
    (U := cdf y) (Ux := fun r w => -p r.toNNReal y.val w) (Uxx := fun r w => -deriv (p r.toNNReal y.val) w)
    (hU.mono (prod_mono hstI Subset.rfl)) (hP.neg.mono (prod_mono hstI Subset.rfl))
    (hDP.neg.mono (prod_mono hstI Subset.rfl)) (fun r hr => hD r (hstI hr))
    (fun r hr w hw => (hDD r (hstI hr) w hw).neg),
    F.reverseAbsorbedRealCDF_sub_eq_integral_flux hlu hNull L hb R G hc hk y hs hst hx]
  apply intervalIntegral.integral_congr
  intro r _
  ring

include hNull hb R G hc hk in
/-- The time derivative of the actual full absorbed cumulative is its
primal generator, evaluated in the interior starting coordinate. -/
theorem reverseAbsorbedRealCDF_time_hasDerivAt_generator (y x : I) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => cdf y r x.val) (scalarDiffusionGenerator a bhat (cdf y t) x.val) t := by
  obtain ⟨Q,hJ⟩ := F.exists_reverseAbsorbedRealCDF_backward_jets hlu hNull L hb R G hc hk y
  have h := Q.hasDerivAt_time t x.val ⟨ht,x.property⟩
  obtain ⟨hx,hxx,hPDE⟩ := hJ t ht x.val x.property
  apply h.congr_deriv
  rw [hPDE,hx,hxx]
  have he := F.reverseAbsorbedRealCDF_generator_eq_reflected_flux hlu hNull L hb R G hc hk
    (Real.toNNReal_pos.mpr ht) x y
  dsimp only at he
  rw [he]
  ring

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
