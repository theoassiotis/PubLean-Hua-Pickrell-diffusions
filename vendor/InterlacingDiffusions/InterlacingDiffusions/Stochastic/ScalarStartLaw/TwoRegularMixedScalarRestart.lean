module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedScalarKM
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedInteriorKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUpperRestart

/-! Exact earlier-event Karlin–McGregor transitions for a finite mixed
scalar interval, including starts at its physical reflecting endpoint. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1900000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u wall : ℝ} {isLower : Bool}
  {W : ScalarOneWallExhaustion (Ioo l u) isLower wall}
  {A : ScalarTwoRegularExtension a b l u}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  (hWall : wall = if isLower then l else u) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (D : ScalarRegularEndpointLimits a b (Ioo l u) wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u)) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)


variable {n : ℕ}

local notation "I" => Ioo l u
local notation "Row" => Fin (n+1) → ℝ
local notation "Interior" => interiorStrictChamber I (n+1)
local notation "Physical" => interiorStrictChamber (insert wall I) (n+1)
local notation "d" => F.actualFiniteMixedDensity G hWall hlu hNull R D L hb hρ hNoise
local notation "K" => actualFiniteMixedUpperInteriorKernel (m := n+1)
  F G hWall hlu hNull R D L hb hρ hNoise
local notation "Ref" => (volume : Measure Row).restrict Interior

local notation "clamped" => (fun (t : ℝ≥0) (x y : ℝ) => d t (projIcc l u hlu.le x) (projIcc l u hlu.le y))

private theorem measurable_finiteMixedClampedScalarDensity {t : ℝ≥0} (ht : 0 < t) :
    Measurable (uncurry (clamped t)) := by
  let e (p : ℝ × ℝ) : ℝ × ℝ × ℝ := (t,projIcc l u hlu.le p.1,projIcc l u hlu.le p.2)
  have he : Continuous e := continuous_const.prodMk
    ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)))
  have hRange : MapsTo e univ (Ioi (0:ℝ) ×ˢ (Icc l u ×ˢ Icc l u)) :=
    fun p _ => ⟨NNReal.coe_pos.mpr ht,(projIcc l u hlu.le p.1).property,
      (projIcc l u hlu.le p.2).property⟩
  apply Continuous.measurable
  apply continuousOn_univ.mp
  exact ((F.actualFiniteMixedDensity_continuousOn_time_start_terminal G hWall hlu hNull R D L hb
    hρ hNoise).comp he.continuousOn hRange).congr (fun _ _ => by
      simp only [e,Function.uncurry,Function.comp_apply,Real.toNNReal_coe])

/-- The finite mixed scalar determinant with its physical starts and
interior terminal measure. -/
def actualFiniteMixedUpperAmbientKernel (t : ℝ≥0) : Kernel Row Row :=
  densityKernel Ref (fun x y => ENNReal.ofReal (determinantKernel
    (clamped t) x y))

local notation "Ka" => actualFiniteMixedUpperAmbientKernel (n := n) F G hWall hlu hNull R D L hb hρ hNoise

theorem actualFiniteMixedUpperAmbientKernel_apply {t : ℝ≥0} (ht : 0 < t)
    (x : Physical) :
    Ka t x.val = (Ref).withDensity (fun y => ENNReal.ofReal (determinantKernel (d t) x.val y)) := by
  let p := clamped t
  have hM : Measurable (uncurry (determinantKernel (n := n+1) p)) := by
    have h := measurable_finiteMixedClampedScalarDensity F G hWall hlu hNull R D L hb hρ hNoise ht
    change Measurable (fun z : Row × Row => (Matrix.of (fun i j => p (z.1 i) (z.2 j))).det)
    simp_rw [Matrix.det_apply',Matrix.of_apply]
    apply Finset.measurable_fun_sum
    intro σ _
    apply measurable_const.mul
    apply Finset.measurable_fun_prod
    intro i _
    have hCoord : Measurable (fun z : Row × Row => (z.1 (σ i),z.2 i)) :=
      ((measurable_pi_apply (σ i)).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    exact h.comp hCoord
  rw [actualFiniteMixedUpperAmbientKernel,densityKernel_apply Ref hM.ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet] with y hy
  apply congrArg ENNReal.ofReal
  apply congrArg Matrix.det
  ext i j
  have hx (i : Fin (n+1)) : x.val i ∈ Icc l u := by
    rcases mem_insert_iff.mp (x.property.2 i) with he | hi
    · rw [he,hWall]
      cases isLower <;> simp [hlu.le]
    · exact Ioo_subset_Icc_self hi
  simp only [Matrix.of_apply,
    projIcc_of_mem hlu.le (hx i),projIcc_of_mem hlu.le (Ioo_subset_Icc_self (hy.2 j))]

theorem map_actualFiniteMixedUpperInteriorKernel_eq_ambient {t : ℝ≥0} (ht : 0 < t)
    (x : Interior) :
    Measure.map Subtype.val (K t x) = Ka t x.val := by
  rw [(map_actualFiniteMixedUpperInteriorKernel_pos F G hWall hlu hNull R D L hb hρ hNoise ht x).2,
    actualFiniteMixedUpperAmbientKernel_apply F G hWall hlu hNull R D L hb hρ hNoise ht
      (⟨x.val,x.property.1,fun i => mem_insert_of_mem wall (x.property.2 i)⟩ : Physical)]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet] with y hy
  simp only [finiteMixedUpperDensity,indicator_of_mem (mem_univ_pi.mpr hy.2)]

variable {Ξ : Type*} {mΞ : MeasurableSpace Ξ} {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {A' : Fin (n+1) → ℝ≥0 → Ξ → ℝ} {𝒢 : Filtration ℝ≥0 mΞ}
  {hA : ∀ i, IsBrownianReal (A' i) Q} {hAa : ∀ i, StronglyAdapted 𝒢 (A' i)}
  {hindA : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => A' i t ω-A' i s ω) inferInstance) (𝒢 s) Q}
  (hNullA : ∀ N : Set Ξ, Q N = 0 → MeasurableSet[𝒢 0] N)
  (hPaths : iIndepFun (fun i ω t => A' i t ω) Q)
  (hVector : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω i => A' i t ω-A' i s ω) inferInstance) (𝒢 s) Q)
  (V : ∀ i, OneWallLifetimeKernelFamily a b W (hA i) 𝒢 (hAa i) (hindA i))

include hNullA hPaths hVector in
open Classical in
theorem finiteMixedUpperCollisionKilledLaw_eq_bind
    (x : Physical) (s : ℝ≥0) {t : ℝ≥0} (ht : 0 < t) (S : Set Ξ) (hS : MeasurableSet[𝒢 s] S) :
    let z (i : Fin (n+1)) : ↑(insert wall I : Set ℝ) := ⟨x.val i,x.property.2 i⟩
    let X := oneWallUpperVectorPath V z
    let live := oneWallUpperSurvival V z
    Measure.map (X (s+t)) (Q.restrict (S ∩ live (s+t))) =
      (Measure.map (X s) (Q.restrict (S ∩ live s))).bind
        ((Physical : Set Row).piecewise (Ka t) (fun _ => 0)) := by
  classical
  let κ := (Physical : Set Row).piecewise (Ka t) (fun _ => 0)
  have hκ : Measurable κ :=
    (Ka t).measurable.piecewise (measurableSet_oneWallUpperState R.isOpen.measurableSet) measurable_const
  have hZero (y : Row) (hy : y ∉ Physical) : κ y = 0 :=
    piecewise_eq_of_notMem _ _ _ hy
  have hRows (y : Physical) : κ y.val =
      oneWallUpperCollisionKilledLaw V (fun i => ⟨y.val i,y.property.2 i⟩) t := by
    calc
      κ y.val = Ka t y.val := piecewise_eq_of_mem _ _ _ y.property
      _ = _ := (actualFiniteMixedUpperAmbientKernel_apply F G hWall hlu hNull R D L hb hρ hNoise ht y).trans
        (F.oneWallUpperCollisionKilledLaw_eq_finiteMixedDensity G hWall hlu hNull R D L hb hρ hNoise
          hNullA hPaths hVector V y ht).2.symm
  exact oneWallUpperCollisionKilledLaw_eq_bind_of_rows V R D L hb hρ hNoise
    hNullA hPaths hVector x s t S hS κ hκ hZero hRows

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
