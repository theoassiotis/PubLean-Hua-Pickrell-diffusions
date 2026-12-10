module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularKMInteriorDominance
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedScalarRestart

/-! Dominance for the actual finite mixed chamber, retaining reflection
at one physical endpoint and absorption at the other. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open InterlacingDiffusions.Analysis InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

set_option maxHeartbeats 800000 in
/-- A surviving interior observation also belongs to the actual finite
mixed collision-killed law. The opposite regular endpoint remains
absorbing and its killing time is retained. -/
theorem actualLifetimeRegularKMMeasure_le_map_actualFiniteMixedUpperInteriorKernel
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {hB : IsBrownianReal B P}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {l u wall c : ℝ} {isLower : Bool}
    {E : ScalarInteriorExhaustion (Ioo l u) c}
    {W : ScalarOneWallExhaustion (Ioo l u) isLower wall} {A : ScalarTwoRegularExtension a b l u}
    (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
    (F₀ : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (G : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
    (hWall : wall = if isLower then l else u) (hlu : l < u)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b (Ioo l u))
    (D : ScalarRegularEndpointLimits a b (Ioo l u) wall)
    (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u)) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
      (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
    (hc : c ∈ Ioo l u) {k : ℝ} (hk : 0 < k)
    {n : ℕ} {t : ℝ≥0} (ht : 0 < t) (x : interiorStrictChamber (Ioo l u) (n+1)) :
    actualLifetimeRegularKMMeasure F₀ R hNull hc hk t x.val ≤
      (actualFiniteMixedUpperInteriorKernel F G hWall hlu hNull R D L hb hρ hNoise t x).map Subtype.val := by
  let Q := constructedBrownianDriverMeasure (Fin (n+1))
  let 𝒢 := constructedBrownianDriverFiltration (Fin (n+1))
  let : IsProbabilityMeasure Q := constructedBrownianDriverMeasure_probability _
  obtain ⟨hA,hAa,hindA,_,_,hNullA⟩ := constructedBrownianDrivers_contract (Fin (n+1))
  have hPaths := constructedBrownianDrivers_iIndepFun_paths (Fin (n+1))
  have hVector := constructedBrownianDrivers_vector_increment_indep (Fin (n+1))
  let x' : interiorStrictChamber (insert wall (Ioo l u)) (n+1) :=
    ⟨x.val, x.property.1, fun i => Or.inr (x.property.2 i)⟩
  let V (i : Fin (n+1)) := (exists_oneWallLifetimeKernelFamily_of_bcPlus (E := W)
    (hB := hA i) (hBa := hAa i) (hind := hindA i) hNullA R D L hb hρ hNoise
    (physicalWall_mem_closure (W := W))
    (fun _ hy => W.strict_side_of_mem R.ordConnected D.endpoint_outside hy)).some
  have hDom := actualLifetimeRegularKMMeasure_le_oneWallUpperCollisionKilledLaw F₀ R D hNull hc hk
    hNullA hPaths hVector V ht x
  rw [map_actualFiniteMixedUpperInteriorKernel_eq_ambient F G hWall hlu hNull R D L hb hρ hNoise ht x]
  change _ ≤ actualFiniteMixedUpperAmbientKernel F G hWall hlu hNull R D L hb hρ hNoise t x'.val
  rw [actualFiniteMixedUpperAmbientKernel_apply F G hWall hlu hNull R D L hb hρ hNoise ht x']
  exact hDom.trans_eq (F.oneWallUpperCollisionKilledLaw_eq_finiteMixedDensity G hWall hlu
    hNull R D L hb hρ hNoise hNullA hPaths hVector V x' ht).2

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
