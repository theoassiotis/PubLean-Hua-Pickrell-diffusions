module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarWeakTailFlux
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedDynkin
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedTerminalJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CumulativeBackwardJets

/-! The actual reflected tail satisfies forward flux in the physical
interior. In exchanged Siegmund roles this is the backward equation of
the full absorbed cumulative, including the contribution of absorption. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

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
local notation "p" => F.reflectedLebesgueDensity hlu hNull L hb R
local notation "K" => F.ambientReflectedTimeKernel hlu hNull L hb

include G hc hk in
/-- The inclusive upper tail of the actual reflected law changes by the
interior forward probability flux. Both physical reflectors are genuine. -/
theorem reflected_tail_sub_eq_integral_flux (y : I) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    let ν (r : ℝ) := P.map ((F.reflected ⟨y.val,Ioo_subset_Icc_self y.property⟩).path r.toNNReal)
    let U (r x : ℝ) := (ν r).real (Ici x)
    let W (r x : ℝ) := (b x - deriv a x) * p r.toNNReal y.val x -
      a x * deriv (p r.toNNReal y.val) x
    EqOn (fun x => U t x - U s x) (fun x => ∫ r in s..t, W r x) I := by
  intro ν U W
  let y₀ : J := ⟨y.val,Ioo_subset_Icc_self y.property⟩
  have hK (r : ℝ) : K r.toNNReal y.val = ν r := by
    change (F.reflectedTimeLaw hlu r.toNNReal (projIcc l u hlu.le y.val)).map Subtype.val = _
    rw [projIcc_of_mem hlu.le y₀.property,F.map_reflectedTimeLaw_coe]
  let e (z : ℝ × ℝ) := (z.1,y.val,z.2)
  have he : Continuous e := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have hEp : MapsTo e (Ioi (0 : ℝ) ×ˢ I) (Ioi (0 : ℝ) ×ˢ ((univ : Set ℝ) ×ˢ I)) :=
    fun _ hz => ⟨hz.1,mem_univ _,hz.2⟩
  have hEd : MapsTo e (Ioi (0 : ℝ) ×ˢ I) (Ioi (0 : ℝ) ×ˢ (I ×ˢ I)) :=
    fun _ hz => ⟨hz.1,y.property,hz.2⟩
  have hP : ContinuousOn (uncurry (fun r x => p r.toNNReal y.val x)) (Ioi (0 : ℝ) ×ˢ I) := by
    have h := (F.reflectedLebesgueDensity_continuousOn_positive hlu hNull L hb R).comp
      (f := e) he.continuousOn hEp
    exact h.congr (fun _ _ => rfl)
  have hDP : ContinuousOn (uncurry (fun r x => deriv (p r.toNNReal y.val) x)) (Ioi (0 : ℝ) ×ˢ I) := by
    have h := (F.reflectedLebesgueDensity_terminal_deriv_continuousOn hlu hNull L hb R G hc hk).comp
      (f := e) he.continuousOn hEd
    exact h.congr (fun _ _ => rfl)
  have hU (r : ℝ) (hr : 0 < r) : ContinuousOn (U r) I := by
    intro x hx
    let _ : IsFiniteMeasure (ν r) := Measure.isFiniteMeasure_map P ((F.reflected y₀).path r.toNNReal)
    have hDen : (ν r).restrict I = (volume.restrict I).withDensity (fun z => ENNReal.ofReal (p r.toNNReal y.val z)) := by
      rw [←hK r,F.ambientReflectedTimeKernel_eq_reflectedLebesgueDensity hlu hNull L hb R (Real.toNNReal_pos.mpr hr) y.val,
        restrict_withDensity measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,inter_self]
    exact (hasDerivAt_measureReal_Ici_of_interior_density (ν r) I isOpen_Ioo _ hDen
      (F.reflectedLebesgueDensity_continuousOn_terminal hlu hNull L hb R (Real.toNNReal_pos.mpr hr) y.val)
      (fun z hz => F.reflectedLebesgueDensity_nonneg hlu hNull L hb R (Real.toNNReal_pos.mpr hr) y.val hz)
      hx).continuousAt.continuousWithinAt
  have hDA : ContinuousOn (deriv a) I := by
    have hd : ContDiffOn ℝ 0 (derivWithin a I) I :=
      R.diffusion.derivWithin isOpen_Ioo.uniqueDiffOn (by norm_num)
    exact hd.continuousOn.congr (fun x hx => (derivWithin_of_isOpen isOpen_Ioo hx).symm)
  have hW : ContinuousOn (uncurry W) (Ioi (0 : ℝ) ×ˢ I) := by
    have hMem : MapsTo Prod.snd (Ioi (0 : ℝ) ×ˢ I) I := fun _ h => h.2
    have ha := R.diffusion.continuousOn.comp continuous_snd.continuousOn hMem
    have hb₀ := R.drift.comp continuous_snd.continuousOn hMem
    have hd := hDA.comp continuous_snd.continuousOn hMem
    exact ((hb₀.sub hd).mul hP).sub (ha.mul hDP)
  apply eqOn_tail_sub_eq_intervalIntegral_of_weak_flux isOpen_Ioo hs hst hU hW
  intro ψ hψ hKψ hKI
  obtain ⟨N,hN⟩ := D.eventually_contains_compact hKψ hKI
  let L₀ := D.lower N
  let U₀ := D.upper N
  have hlU : L₀ ≤ U₀ := ((D.lower_initial N).trans (D.upper_initial N)).le
  have hInside : Icc L₀ U₀ ⊆ I := D.inside N
  have hSup : tsupport ψ ⊆ Ioo L₀ U₀ := hN N le_rfl
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (WithTop.coe_le_coe.mpr (show (1 : ℕ∞) ≤ ⊤ from le_top))
  obtain ⟨g,Cg,hg,hgB,hgEq,hDyn⟩ :=
    F.reflected_tail_weak_dynkin hlu (fun N _ hN => hNull N hN) y₀ ψ hψ₁ hKψ hKI
  let g' : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound ⟨g,hg⟩ (Cg+Cg)
    (fun v z => (dist_le_norm_add_norm _ _).trans (add_le_add (hgB v) (hgB z)))
  have hAction (r : ℝ) : F.reflectedAction hlu g' r y.val = ∫ z, g z ∂ν r := by
    rw [reflectedAction,projIcc_of_mem hlu.le y₀.property]
    change (∫ z : J, g z.val ∂F.reflectedTimeLaw hlu r.toNNReal y₀) =
      ∫ z : ℝ, g z ∂P.map ((F.reflected y₀).path r.toNNReal)
    rw [←F.map_reflectedTimeLaw_coe hlu r.toNNReal y₀]
    exact (integral_map_of_stronglyMeasurable continuous_subtype_val.measurable hg.stronglyMeasurable).symm
  have hgInt (r : ℝ) : IntervalIntegrable (fun v => ∫ z, g z ∂ν v) volume 0 r :=
    ((F.reflectedAction_continuous_time hlu g' y.val).congr hAction).intervalIntegrable 0 r
  have hDyn' (r : ℝ) (hr : 0 ≤ r) :
      (∫ z, ψ z * U r z) - (∫ z in Iic y.val, ψ z) = ∫ v in Ioc 0 r, ∫ z, g z ∂ν v := by
    simpa only [ν,U,y₀,Real.coe_toNNReal r hr] using hDyn r.toNNReal
  refine ⟨L₀,U₀,hlU,hInside,hSup,?_⟩
  have hInc : (∫ z, ψ z * U t z) = (∫ z, ψ z * U s z) + ∫ r in s..t, ∫ z, g z ∂ν r := by
    rw [←intervalIntegral.integral_interval_sub_left (hgInt t) (hgInt s),
      intervalIntegral.integral_of_le (hs.le.trans hst),intervalIntegral.integral_of_le hs.le]
    linarith only [hDyn' t (hs.le.trans hst),hDyn' s hs.le]
  rw [hInc]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  have hrI : r ∈ Icc s t := by simpa only [uIcc_of_le hst] using hr
  have hr₀ : 0 < r := hs.trans_le hrI.1
  have hge (z : ℝ) : g z = a z * deriv ψ z + b z * ψ z := by
    rw [hgEq z]
    by_cases hz : z ∈ I
    · rw [E.diffusion_eq (Ioo_subset_Icc_self hz),E.drift_eq (Ioo_subset_Icc_self hz)]
    · have hn : z ∉ tsupport ψ := fun h => hz (hKI h)
      simp only [image_eq_zero_of_notMem_tsupport hn,deriv_of_notMem_tsupport hn,mul_zero,add_zero]
  simp_rw [hge]
  exact F.reflected_integral_generator_eq_flux_test hlu hNull L hb R G hc hk
    (Real.toNNReal_pos.mpr hr₀) y hlU hInside ψ hψ₁ hSup

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
