module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualLifetimeRegularKMMeasure
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CollisionKilledPathDominance
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallInteriorSubmeasure
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUpperKernel

/-! The actual one-wall chamber kernel dominates the interior-killed
chamber law on the same independent coordinate drivers. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open InterlacingDiffusions.Analysis InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

set_option maxHeartbeats 800000 in
/-- An independently driven one-wall continuation dominates the actual
interior collision-killed row. The other endpoint keeps its genuine
killing time, whether regular or nonregular. -/
theorem actualLifetimeRegularKMMeasure_le_oneWallUpperCollisionKilledLaw
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {hB : IsBrownianReal B P}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
    (F₀ : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
    {n : ℕ} {Ξ : Type*} {mΞ : MeasurableSpace Ξ} {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {A : Fin (n+1) → ℝ≥0 → Ξ → ℝ} {𝒢 : Filtration ℝ≥0 mΞ}
    {hA : ∀ i, IsBrownianReal (A i) Q} {hAa : ∀ i, StronglyAdapted 𝒢 (A i)}
    {hindA : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => A i t ω - A i s ω) inferInstance) (𝒢 s) Q}
    (hNullA : ∀ N : Set Ξ, Q N = 0 → MeasurableSet[𝒢 0] N)
    (hPaths : iIndepFun (fun i ω t => A i t ω) Q)
    (hVector : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω i => A i t ω - A i s ω) inferInstance) (𝒢 s) Q)
    (V : ∀ i, OneWallLifetimeKernelFamily a b W (hA i) 𝒢 (hAa i) (hindA i))
    {t : ℝ≥0} (ht : 0 < t) (x : interiorStrictChamber I (n+1)) :
    actualLifetimeRegularKMMeasure F₀ R hNull hc hk t x.val ≤
      oneWallUpperCollisionKilledLaw V (fun i => ⟨x.val i, Or.inr (x.property.2 i)⟩) t := by
  let X (i : Fin (n+1)) : I := ⟨x.val i, x.property.2 i⟩
  let Y (i : Fin (n+1)) : ↥(insert wall I) := ⟨x.val i, Or.inr (x.property.2 i)⟩
  let U (i : Fin (n+1)) := (exists_lifetimeScalarKernelFamily_of_regular
    (hA i) 𝒢 (hAa i) (hindA i) (fun N _ hN => hNullA N hN) R hc E).some
  have hKilled := actualLifetimeRegularKMMeasure_eq_collisionKilled F₀ R hNull hc hk
    hNullA hPaths hVector X x.property.1.monotone t ht _ (fun i => (U i).interior (X i))
  rw [hKilled]
  unfold oneWallUpperCollisionKilledLaw
  apply lifetimeCollisionKilledLaw_le_of_surviving_prefix
  · exact Measurable.of_eval fun i => ((((U i).interior (X i)).path_adapted t).mono (𝒢.le t)).measurable
  · exact Measurable.of_eval fun i => ((((V i).actual (Y i)).path_adapted t).mono (𝒢.le t)).measurable
  · have hAgree (i : Fin (n+1)) := ((V i).actual (Y i)).agrees_before_interior_lifetime
      ((U i).interior (X i)) R D
    filter_upwards [ae_all_iff.mpr hAgree] with ω hω hT
    exact ⟨fun i => (hω i t (hT i)).1,
      fun s hs => funext fun i => (hω i s (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs) (hT i))).2.symm⟩

set_option maxHeartbeats 800000 in
/-- Introducing continuation at the physical reflecting endpoint only
enlarges the ambient collision-killed measure for a strict interior start. -/
theorem actualLifetimeRegularKMMeasure_le_map_actualOneWallUpperKernel
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {hB : IsBrownianReal B P}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
    (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
    (F₀ : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
    (u v q₀ : I) (huv : u.val < v.val)
    (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
        else scalarFellerLowerSigma a b I c k q₀ = ⊤) ∨
      (if isLower then scalarFellerUpperN a b I c k q₀ = ⊤
        else scalarFellerLowerN a b I c k q₀ = ⊤))
    {n : ℕ} {t : ℝ≥0} (ht : 0 < t) (x : interiorStrictChamber I (n+1)) :
    let x' : interiorStrictChamber (insert wall I) (n+1) :=
      ⟨x.val, x.property.1, fun i => Or.inr (x.property.2 i)⟩
    actualLifetimeRegularKMMeasure F₀ R hNull hc hk t x.val ≤
      (F.actualOneWallUpperKernel G R D hNull hc hk L hb hρ hNoise u v t x').map Subtype.val := by
  intro x'
  let Q := constructedBrownianDriverMeasure (Fin (n+1))
  let A := constructedBrownianDriver (Fin (n+1))
  let 𝒢 := constructedBrownianDriverFiltration (Fin (n+1))
  let : IsProbabilityMeasure Q := constructedBrownianDriverMeasure_probability _
  obtain ⟨hA,hAa,hindA,_,_,hNullA⟩ := constructedBrownianDrivers_contract (Fin (n+1))
  have hPaths := constructedBrownianDrivers_iIndepFun_paths (Fin (n+1))
  have hVector := constructedBrownianDrivers_vector_increment_indep (Fin (n+1))
  let V (i : Fin (n+1)) := (exists_oneWallLifetimeKernelFamily_of_bcPlus (E := W)
    (hB := hA i) (hBa := hAa i) (hind := hindA i) hNullA R D L hb hρ hNoise
    (physicalWall_mem_closure (W := W))
    (fun _ hy => W.strict_side_of_mem R.ordConnected D.endpoint_outside hy)).some
  rw [F.map_actualOneWallUpperKernel_eq_collisionKilledLaw G R D hNull hc hk L hb hρ hNoise
    u v q₀ huv hEnd hNullA hPaths hVector V ht x']
  exact actualLifetimeRegularKMMeasure_le_oneWallUpperCollisionKilledLaw F₀ R D hNull hc hk
    hNullA hPaths hVector V ht x

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
