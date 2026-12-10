module

public import InterlacingDiffusions.Analysis.ClosedScalarC12Continuation
public import InterlacingDiffusions.Analysis.TwoRegularNeumannSecondClosure
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularARowJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReverseAbsorbedBackward

/-! Genuine backward jets of the full absorbed cumulative through both
physical starting endpoints. Their nonzero slopes are retained at
moving contacts even when a lower coordinate visits a fixed wall. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 500000

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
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
local notation "O" => Ioo ((4*l-u)/3) ((4*u-l)/3)
local notation "mid" => ((l+u)/2)
local notation "m" => scalarSpeedDensity E.diffusion E.drift mid 1
local notation "d" => F.reflectedRelativeDensity hlu hNull L hb R
local notation "p" => F.reflectedLebesgueDensity hlu hNull L hb R
local notation "cdf" => (fun (y : I) (t x : ℝ) => F.reverseAbsorbedRealCDF t.toNNReal (projIcc l u hlu.le x) y)
local notation "bhat" => (fun x : ℝ => deriv a x - b x)

/-- The normalized density of the actual dual determines the absorbed CDF
slope, using the global coefficient extension for the positive speed. -/
def reverseAbsorbedCDFStartSlope (y : I) (t x : ℝ) : ℝ :=
  -m x * d t.toNNReal x y.val

private theorem reverseAbsorbedCDFStartSlope_eq (y : I) (t : ℝ) {x : ℝ} (hx : x ∈ J) :
    F.reverseAbsorbedCDFStartSlope hlu hNull L hb R y t x = -p t.toNNReal y.val x := by
  have hmid : mid ∈ J := ⟨by linarith,by linarith⟩
  rw [reverseAbsorbedCDFStartSlope,reflectedLebesgueDensity,F.reflectedRelativeDensity_symm hlu hNull L hb R t.toNNReal x y.val]
  have hm : m x = scalarSpeedDensity a b mid 1 x := by
    rw [scalarSpeedDensity,scalarSpeedDensity,E.diffusion_eq hx,E.scaleDensity_eq hmid hx]
  rw [hm,neg_mul]

include G hc hk in
/-- The full absorbed cumulative has an actual C(1,2) continuation on a
neighbourhood of both regular starting endpoints. The closed backward
operator uses the true dual drift trace from the scalar chart. -/
theorem exists_reverseAbsorbedRealCDF_closed_joint_backward_jets :
    ∃ Q : C12JointFamilyOn (T ×ˢ O)
      (fun y t => twoWallScalarC12Continuation l u (cdf y t)),
      ∀ y t, 0 < t → ∀ x ∈ J,
        (Q.jets y).time t x = E.diffusion x * (Q.jets y).hessian t x 1 1 +
          E.dualDrift x * (Q.jets y).space t x 1 ∧
        (Q.jets y).space t x 1 = F.reverseAbsorbedCDFStartSlope hlu hNull L hb R y t x := by
  obtain ⟨dt,hdtC,hdt⟩ := F.exists_reverseAbsorbedRealCDF_joint_timeDerivative hlu hNull L hb R
  let Ft (y : I) (t x : ℝ) := dt t x y.val
  let Fx := F.reverseAbsorbedCDFStartSlope hlu hNull L hb R
  let Fxx (y : I) (t x : ℝ) := (Ft y t x - E.dualDrift x * Fx y t x) / E.diffusion x
  let Q := (T ×ˢ J) ×ˢ (univ : Set I)
  have hC := F.continuousOn_reverseAbsorbedRealCDF_closed_start hlu hNull L hb
  let e (z : (ℝ × ℝ) × I) := (z.1.1,z.1.2,z.2.val)
  have he : Continuous e := continuous_fst.fst.prodMk
    (continuous_fst.snd.prodMk (continuous_subtype_val.comp continuous_snd))
  have hTC : ContinuousOn (fun z : (ℝ × ℝ) × I => Ft z.2 z.1.1 z.1.2) Q :=
    (hdtC.comp (f := e) he.continuousOn (fun _ (hz : _ ∈ Q) => ⟨hz.1.1,mem_univ _,mem_univ _⟩)).congr
      (fun _ _ => rfl)
  have hSC : ContinuousOn (fun z : (ℝ × ℝ) × I => Fx z.2 z.1.1 z.1.2) Q := by
    have hm : Continuous m := continuousOn_univ.mp (E.regular.speedDensity_continuousOn (mem_univ mid) one_pos)
    have hd := (F.reflectedRelativeDensity_continuousOn_positive hlu hNull L hb R).comp
      (f := e) he.continuousOn (fun _ (hz : _ ∈ Q) => ⟨hz.1.1,mem_univ _⟩)
    exact (((hm.comp continuous_fst.snd).neg).continuousOn.mul hd).congr (fun _ _ => rfl)
  have hSS : ContinuousOn (fun z : (ℝ × ℝ) × I => Fxx z.2 z.1.1 z.1.2) Q := by
    let a₀ (z : (ℝ × ℝ) × I) := z.1.2
    have hc₀ : Continuous a₀ := continuous_fst.snd
    have ha := E.regular.diffusion.continuousOn.comp (s := Q) (f := a₀) hc₀.continuousOn
      (fun _ _ => mem_univ _)
    have hb₀ := E.regular.dual.drift.comp (s := Q) (f := a₀) hc₀.continuousOn
      (fun _ _ => mem_univ _)
    exact (hTC.sub (hb₀.mul hSC)).div ha (fun _ _ => (E.regular.positive _ (mem_univ _)).ne')
  have ht (y : I) (t : ℝ) (ht₀ : 0 < t) (x : ℝ) (_hx : x ∈ J) :
      HasDerivAt (fun r => cdf y r x) (Ft y t x) t := hdt t ht₀ x y
  have hx₀ (y : I) (t : ℝ) (ht₀ : 0 < t) (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (cdf y t) (Fx y t x) x := by
    rw [show Fx y t x = -p t.toNNReal y.val x from
      F.reverseAbsorbedCDFStartSlope_eq hlu hNull L hb R y t (Ioo_subset_Icc_self hx)]
    exact F.reverseAbsorbedRealCDF_start_hasDerivAt hlu hNull L hb R (Real.toNNReal_pos.mpr ht₀) ⟨x,hx⟩ y
  have hGen (y : I) (t : ℝ) (ht₀ : 0 < t) (x : ℝ) (hx : x ∈ I) :
      E.diffusion x * deriv (Fx y t) x + E.dualDrift x * Fx y t x = Ft y t x := by
    have hd' := F.reverseAbsorbedRealCDF_time_hasDerivAt_generator hlu hNull L hb R G hc hk y ⟨x,hx⟩ ht₀
    have h := hd'.unique (ht y t ht₀ x (Ioo_subset_Icc_self hx))
    change scalarDiffusionGenerator a bhat (cdf y t) x = Ft y t x at h
    have heq : deriv (cdf y t) =ᶠ[𝓝 x] Fx y t := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz using (hx₀ y t ht₀ z hz).deriv
    rw [scalarDiffusionGenerator,heq.deriv_eq,(hx₀ y t ht₀ x hx).deriv] at h
    rw [E.diffusion_eq (Ioo_subset_Icc_self hx),show E.dualDrift x = bhat x from E.dual_drift_eq hx]
    exact h
  have hValue (y : I) (t : ℝ) (ht₀ : 0 < t) : ContinuousOn (cdf y t) J :=
    (hC.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
      (fun _ hx => ⟨⟨ht₀,hx⟩,mem_univ _⟩)).congr (fun _ _ => rfl)
  have hSlope (y : I) (t : ℝ) (ht₀ : 0 < t) : ContinuousOn (Fx y t) J :=
    (hSC.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
      (fun _ hx => ⟨⟨ht₀,hx⟩,mem_univ _⟩)).congr (fun _ _ => rfl)
  have hTime (y : I) (t : ℝ) (ht₀ : 0 < t) : ContinuousOn (Ft y t) J :=
    (hTC.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
      (fun _ hx => ⟨⟨ht₀,hx⟩,mem_univ _⟩)).congr (fun _ _ => rfl)
  have hx (y : I) (t : ℝ) (ht₀ : 0 < t) (x : ℝ) (h : x ∈ J) :
      HasDerivWithinAt (cdf y t) (Fx y t x) J x :=
    hasDerivWithinAt_Icc_of_interior hlu h (hValue y t ht₀) (hSlope y t ht₀) (hx₀ y t ht₀)
  have hxx (y : I) (t : ℝ) (ht₀ : 0 < t) (x : ℝ) (h : x ∈ J) :
      HasDerivWithinAt (Fx y t) (Fxx y t x) J x := by
    have hDiff : DifferentiableOn ℝ (Fx y t) I := by
      have heAt (z : ℝ) (hz : z ∈ I) : Fx y t =ᶠ[𝓝 z] deriv (cdf y t) := by
        filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw using (hx₀ y t ht₀ w hw).deriv.symm
      obtain ⟨J₀,_⟩ := F.exists_reverseAbsorbedRealCDF_backward_jets hlu hNull L hb R G hc hk y
      exact fun z hz => (((J₀.scalar_hasDerivAt_second (isOpen_Ioi.prod isOpen_Ioo) ⟨ht₀,hz⟩).congr_of_eventuallyEq
        (heAt z hz)).differentiableAt.differentiableWithinAt)
    exact twoRegular_second_hasDerivWithinAt hlu (E.regular.diffusion.continuousOn.mono (subset_univ _))
      (E.regular.dual.drift.mono (subset_univ _)) (fun z _ => E.regular.positive z (mem_univ _))
      (hTime y t ht₀) (hSlope y t ht₀) hDiff (hGen y t ht₀) x h
  let Qs := twoWallScalarC12JointFamily isOpen_Ioi hlu cdf Ft Fx Fxx hC hTC hSC hSS ht hx hxx
  refine ⟨Qs,fun y t ht₀ x hxJ => ?_⟩
  obtain ⟨hT,hX,hXX⟩ := twoWallScalarC12Jet_readout_of_mem hlu (Qs.jets y) (ht y) (hx y) (hxx y) ht₀ hxJ
  refine ⟨?_,hX⟩
  rw [hT,hX,hXX]
  change Ft y t x = E.diffusion x * ((Ft y t x - E.dualDrift x * Fx y t x) / E.diffusion x) + _
  field_simp [(E.regular.positive x (mem_univ _)).ne']
  ring

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
