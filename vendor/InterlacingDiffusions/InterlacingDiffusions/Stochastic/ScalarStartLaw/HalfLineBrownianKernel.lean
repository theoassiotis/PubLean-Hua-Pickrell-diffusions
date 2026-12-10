module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.HalfLineBrownianData
import Mathlib.Tactic

/-! Rank-one reflected Brownian row identities used for Proposition 3.5. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (u v : I)


variable (q₀ : I) (huv : u.val < v.val)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀ = ⊤ else scalarFellerLowerN a b I c k q₀ = ⊤))

local notation "K" => F.actualOneWallUpperKernel (m := 1) G R D hNull hc hk L hb hρ hNoise u v
local notation "d" => F.upperScalarDensity G R D hNull hc hk L hb hρ hNoise u v

include q₀ huv hEnd in
/-- The one-particle reflected determinant row is the actual scalar path row. -/
theorem halfLineBrownian_rankOne_map (t : ℝ≥0)
    (x : interiorStrictChamber (insert wall I) 1) :
    Measure.map (fun z : interiorStrictChamber (insert wall I) 1 => z.val 0) (K t x) =
      F.realTimeKernel hNull R D L hb hρ hNoise t (x.val 0) := by
  let eval0 : (Fin 1 → ℝ) → ℝ := fun z => z 0
  have hv : Measurable eval0 := measurable_pi_apply 0
  change Measure.map (eval0 ∘ (Subtype.val : interiorStrictChamber (insert wall I) 1 → (Fin 1 → ℝ))) (K t x) = _
  by_cases ht : 0 < t
  · rw [← Measure.map_map hv measurable_subtype_coe,
      F.map_actualOneWallUpperKernel_eq_ambient G R D hNull hc hk L hb hρ hNoise u v q₀ huv hEnd ht,
      F.actualOneWallUpperAmbientKernel_apply G R D hNull hc hk L hb hρ hNoise u v q₀ huv hEnd ht]
    have hOne : strictChamber 1 = univ := by
      ext y
      constructor
      · exact fun _ => mem_univ _
      · intro _ i j hij
        have hh : i = j := by omega
        exact (not_lt_of_ge hh.ge hij).elim
    let w : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (d t (x.val 0) y)
    have hw : Measurable w := Measurable.ennreal_ofReal
      ((F.measurable_upperScalarDensity G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd ht).comp
        (measurable_const.prodMk measurable_id))
    have hDet (y : Fin 1 → ℝ) :
        ENNReal.ofReal (determinantKernel (d t) x.val y) = (w ∘ eval0) y := by
      unfold determinantKernel
      rw [Matrix.det_fin_one]
      rfl
    have hPi : Measure.map eval0 (Measure.pi fun _ : Fin 1 => (volume : Measure ℝ).restrict I) =
        (volume : Measure ℝ).restrict I := by
      have h := (measurePreserving_funUnique ((volume : Measure ℝ).restrict I) (Fin 1)).map_eq
      change Measure.map (fun z : Fin 1 → ℝ => z default) _ = _ at h
      rw [show (default : Fin 1) = 0 by omega] at h
      exact h
    rw [upperInteriorVolume_eq,hOne,Measure.restrict_univ,funext hDet,
      map_withDensity_observable _ eval0 w hv hw,hPi]
    exact (F.realTimeKernel_eq_withDensity_upperScalarDensity G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd ht (x.val 0)).symm
  · have h0 : t = 0 := le_antisymm (not_lt.mp ht) bot_le
    subst t
    rw [F.actualOneWallUpperKernel_zero,Kernel.id_apply,Measure.map_dirac' (hv.comp measurable_subtype_coe)]
    exact (F.realTimeKernel_zero_of_mem hNull R D L hb hρ hNoise (x.property.2 0)).symm

include q₀ huv in
/-- A conservative reflected scalar path makes its rank-one determinant
kernel a probability kernel. -/
theorem halfLineBrownian_rankOne_mass_one
    (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤)
    (t : ℝ≥0) (x : interiorStrictChamber (insert wall I) 1) : K t x univ = 1 := by
  have hm := F.halfLineBrownian_rankOne_map G R D hNull hc hk L hb hρ hNoise u v q₀ huv
    (Or.inl hSigma) t x
  have hProb := F.reflected_realTimeKernel_eq_map R D hNull hc hk L hb hρ hNoise q₀ hSigma
    ⟨x.val 0,x.property.2 0⟩ t
  rw [hProb] at hm
  have he := congrArg (fun μ : Measure ℝ => μ univ) hm
  rw [Measure.map_apply (show Measurable (fun z : interiorStrictChamber (insert wall I) 1 => z.val 0) from
      (measurable_pi_apply 0).comp measurable_subtype_coe) MeasurableSet.univ,
    Measure.map_apply ((F.actual ⟨x.val 0,x.property.2 0⟩).path_adapted t |>.mono (ℱ.le t)).measurable
      MeasurableSet.univ] at he
  simpa only [preimage_univ,measure_univ] using he

include q₀ huv in
/-- The interior observation retains full probability at each fixed time;
the regular reflecting boundary has zero positive-time terminal mass. -/
theorem halfLineBrownian_rankOne_interior_mass_one
    (hSigma : if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤)
    (t : ℝ≥0) (x : interiorStrictChamber I 1) :
    regularInteriorUpperKernel R.isOpen (K t) x univ = 1 := by
  by_cases ht : 0 < t
  · let i := regularInteriorUpperInclusion (I := I) (wall := wall) (m := 1)
    have hi := measurableEmbedding_regularInteriorUpperInclusion (wall := wall) (m := 1) R.isOpen
    have hs := ae_regularInteriorUpperInclusion_of_density R.isOpen (K t) (i x)
      (fun y => ENNReal.ofReal (determinantKernel
        (F.averagedDensity G hNull R D L hb hρ hNoise hc hk t u v) (i x).val y))
      (F.map_actualOneWallUpperKernel_pos G R D hNull hc hk L hb hρ hNoise u v q₀ huv (Or.inl hSigma) ht (i x))
    have hm := map_kernelOnEmbeddedCarrier hi (K t) x hs
    have he := congrArg (fun μ => μ univ) hm
    rw [Measure.map_apply hi.measurable MeasurableSet.univ,preimage_univ] at he
    exact he.trans (F.halfLineBrownian_rankOne_mass_one G R D hNull hc hk L hb hρ hNoise u v q₀ huv hSigma t (i x))
  · have h0 : t = 0 := le_antisymm (not_lt.mp ht) bot_le
    subst t
    rw [F.actualOneWallUpperKernel_zero,regularInteriorUpperKernel,kernelOnEmbeddedCarrier_id,Kernel.id_apply]
    simp

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
