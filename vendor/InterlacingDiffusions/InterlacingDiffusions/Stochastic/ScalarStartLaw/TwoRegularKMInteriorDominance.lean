module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualLifetimeRegularKMMeasure
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CollisionKilledPathDominance
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularSmallTimeComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUpperKernel

/-! The actual two-regular reflecting chamber kernel dominates the
interior-killed chamber law on the same independent coordinate drivers. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily

set_option maxHeartbeats 800000 in
/-- Continuing at the two physical reflecting endpoints preserves every
surviving interior collision-killed observation in the actual ambient law. -/
theorem actualLifetimeRegularKMMeasure_le_map_actualTwoRegularUpperKernel
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {hB : IsBrownianReal B P}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {l u c : ℝ} {E : ScalarTwoRegularExtension a b l u}
    {D : ScalarInteriorExhaustion (Ioo l u) c}
    (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
    (G : LifetimeScalarKernelFamily a b D hB ℱ hBa hind)
    (hlu : l < u) (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hc : c ∈ Ioo l u) {k : ℝ} (hk : 0 < k)
    {n : ℕ} {t : ℝ≥0} (ht : 0 < t) (x : interiorStrictChamber (Ioo l u) (n+1)) :
    let x' : interiorStrictChamber (Icc l u) (n+1) :=
      ⟨x.val, x.property.1, fun i => Ioo_subset_Icc_self (x.property.2 i)⟩
    actualLifetimeRegularKMMeasure G R hNull hc hk t x.val ≤
      (F.actualTwoRegularUpperKernel hlu hNull L hb R t x').map Subtype.val := by
  intro x'
  let Q := constructedBrownianDriverMeasure (Fin (n+1))
  let A := constructedBrownianDriver (Fin (n+1))
  let 𝒢 := constructedBrownianDriverFiltration (Fin (n+1))
  let : IsProbabilityMeasure Q := constructedBrownianDriverMeasure_probability _
  obtain ⟨hA,hAa,hindA,_,_,hNullA⟩ := constructedBrownianDrivers_contract (Fin (n+1))
  have hPaths := constructedBrownianDrivers_iIndepFun_paths (Fin (n+1))
  have hVector := constructedBrownianDrivers_vector_increment_indep (Fin (n+1))
  let X (i : Fin (n+1)) : Ioo l u := ⟨x.val i, x.property.2 i⟩
  let Y (i : Fin (n+1)) : Icc l u := ⟨x'.val i, x'.property.2 i⟩
  let U (i : Fin (n+1)) := (exists_lifetimeScalarKernelFamily_of_regular
    (hA i) 𝒢 (hAa i) (hindA i) (fun N _ hN => hNullA N hN) R hc D).some
  let V (i : Fin (n+1)) := (exists_scalarTwoRegularSiegmundFamily (hA i) 𝒢 (hAa i)
    (hindA i) (fun N _ hN => hNullA N hN) E hlu).some
  have hKilled := actualLifetimeRegularKMMeasure_eq_collisionKilled G R hNull hc hk
    hNullA hPaths hVector X x.property.1.monotone t ht _ (fun i => (U i).interior (X i))
  rw [hKilled, F.map_actualTwoRegularUpperKernel_eq_collisionKilledLaw hlu hNull L hb R
    hNullA hPaths hVector V ht x']
  let Z := twoRegularUpperPath V Y
  have hZ : lifetimeCollisionKilledLaw Q Z (fun _ _ => ⊤) t =
      twoRegularUpperCollisionKilledLaw V Y t := by
    have hLive : {ω : ConstructedBrownianDriverSpace (Fin (n+1)) |
      ∀ _ : Fin (n+1), (t : WithTop ℝ≥0) < ⊤} = univ :=
      eq_univ_of_forall fun _ _ => WithTop.coe_lt_top t
    rw [lifetimeCollisionKilledLaw, hLive, inter_univ]
    rfl
  change _ ≤ twoRegularUpperCollisionKilledLaw V Y t
  rw [← hZ]
  apply lifetimeCollisionKilledLaw_le_of_surviving_prefix
  · exact Measurable.of_eval fun i => ((((U i).interior (X i)).path_adapted t).mono (𝒢.le t)).measurable
  · exact (((twoRegularUpperPath_adapted V Y) t).mono (𝒢.le t)).measurable
  · have hAgree (i : Fin (n+1)) := (V i).reflectedPath_agrees_before_interior_lifetime
      hlu hNullA R (U i) (X i)
    filter_upwards [ae_all_iff.mpr hAgree] with ω hω hT
    exact ⟨fun _ => WithTop.coe_lt_top t,
      fun s hs => funext fun i => (hω i s (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs) (hT i))).symm⟩

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
