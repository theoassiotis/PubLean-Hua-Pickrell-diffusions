module

public import InterlacingDiffusions.Stochastic.GreaterYRegularStageConstruction
public import InterlacingDiffusions.Stochastic.GreaterYRegularLowerKernel
public import InterlacingDiffusions.Stochastic.InterlacingContactAtomlessness

/-! Fixed positive-time health of the actual regular greater-Y equations.
The autonomous lower coordinates retain both physical regulators. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.GreaterYRegularCompactStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {a b d b₀ : ℝ → ℝ} {l u : ℝ} {y : Fin (n+1) → ℝ}
  (G : PhysicalReflectedLowerRow P n YB hYB ℱ hYBa hindY a d l u y)
  (E : ScalarTwoRegularExtension a b₀ l u) (hlu : l < u)
  (hd : ContinuousOn d (Icc l u))

include E hlu hd in
/-- Every autonomous lower observation is interior at a fixed positive
time. This uses its actual scalar reflected equation, without killing at
the physical walls or a Lipschitz strengthening of its drift. -/
theorem ae_lower_interior_at_positive {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, ∀ i, G.path t ω i ∈ Ioo l u := by
  obtain ⟨_,hσ,hσpos,f,hf,hNorm⟩ := scalarTwoRegularUnitNoise_data E
  have hAtom (i : Fin (n+1)) (e : ℝ) : P {ω | G.path t ω i = e} = 0 := by
    have h := (G.equation t i).fixedTime_null_of_C2_unitNoise
      f hf hd hσ hσpos hNorm hlu ht e
    simpa only [G.equation_path,le_refl,true_and] using h
  have hI (i : Fin (n+1)) : ∀ᵐ ω ∂P, G.path t ω i ∈ Ioo l u := by
    have hl : ∀ᵐ ω ∂P, G.path t ω i ≠ l :=
      ae_iff.mpr (by simpa only [not_not] using hAtom i l)
    have hu : ∀ᵐ ω ∂P, G.path t ω i ≠ u :=
      ae_iff.mpr (by simpa only [not_not] using hAtom i u)
    filter_upwards [hl,hu] with ω hl hu
    exact ⟨lt_of_le_of_ne (G.domain ω t i).1 hl.symm,
      lt_of_le_of_ne (G.domain ω t i).2 hu⟩
  exact ae_all_iff.mpr hI

variable (hb : ContinuousOn b (Icc l u))
  {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  {δ : ℝ} {T : ℝ≥0} {x : Fin n → ℝ}
  (S : CompactCoordinatePrefixFamily P XB hXB ℱ hXBa hindX
    (fun z => Real.sqrt (2*a z)) b l u T (lower G δ T) (upper G δ T) (fun i _ => x i))

include E hlu hd hb in
/-- Both adjacent moving contacts are strict at every fixed positive
surviving stage observation, even though the autonomous wall itself has
genuine physical reflection terms. -/
theorem ae_strict_movingWalls_at_positive
    (hδ : 0 < δ) (hgap : ∀ i : Fin n, 2*δ ≤ y i.succ-y i.castSucc)
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, t ≤ clock G δ T ω → ∀ i,
      G.path t ω i.castSucc < (S.equation i).path t ω ∧
        (S.equation i).path t ω < G.path t ω i.succ := by
  obtain ⟨_,hσ,hσpos,f,hf,hNorm⟩ := scalarTwoRegularUnitNoise_data E
  have hX (i : Fin n) : ∀ᵐ ω ∂P, ∀ s ≤ clock G δ T ω,
      (upperEquation G S i).path s ω ∈ Icc l u :=
    Eventually.of_forall fun ω s _ => S.domain i ω s
  have hPair (i : Fin n) (k : Fin (n+1)) :=
    (upperEquation G S i).fixedTime_reflectedWallContact_null_of_C2
      (G.equation T k) (hInd i k) hlu Subset.rfl f hf hb hd hσ hσpos hNorm (hX i) ht
  have hL (i : Fin n) : ∀ᵐ ω ∂P,
      ¬(t ≤ clock G δ T ω ∧ t ≤ T ∧ lower G δ T i ω t < upper G δ T i ω t ∧
        (S.equation i).path t ω = G.path t ω i.castSucc) := by
    apply ae_iff.mpr
    simpa only [not_not,G.equation_path,upperEquation,
      ReflectedPrefixEquation.restrictPrefix,ReflectedPrefixEquation.restrictPrefixOfContact] using (hPair i i.castSucc).1
      (Eventually.of_forall fun ω s hs _ => by
        rw [G.equation_path]
        change walls G δ T s ω i.castSucc = G.path s ω i.castSucc
        rw [walls_eq_path G δ T ω hs])
  have hU (i : Fin n) : ∀ᵐ ω ∂P,
      ¬(t ≤ clock G δ T ω ∧ t ≤ T ∧ lower G δ T i ω t < upper G δ T i ω t ∧
        (S.equation i).path t ω = G.path t ω i.succ) := by
    apply ae_iff.mpr
    simpa only [not_not,G.equation_path,upperEquation,
      ReflectedPrefixEquation.restrictPrefix,ReflectedPrefixEquation.restrictPrefixOfContact] using (hPair i i.succ).2
      (Eventually.of_forall fun ω s hs _ => by
        rw [G.equation_path]
        change walls G δ T s ω i.succ = G.path s ω i.succ
        rw [walls_eq_path G δ T ω hs])
  filter_upwards [ae_all_iff.mpr hL,ae_all_iff.mpr hU] with ω hL hU htω i
  have hSep : lower G δ T i ω t < upper G δ T i ω t :=
    walls_strictMono G hδ hgap T ω t i.castSucc_lt_succ
  have hBounds := prefix_interlaces G S ω t htω i
  have htT := htω.trans (clock_le_horizon G δ T ω)
  exact ⟨lt_of_le_of_ne hBounds.1 (fun h => hL i ⟨htω,htT,hSep,h.symm⟩),
    lt_of_le_of_ne hBounds.2 (fun h => hU i ⟨htω,htT,hSep,h⟩)⟩

include E hlu hd hb in
/-- The entire merged source rank is strictly ordered and physically
interior at each positive deterministic surviving compact observation. -/
theorem ae_strictRank_and_interior_at_positive
    (hδ : 0 < δ) (hgap : ∀ i : Fin n, 2*δ ≤ y i.succ-y i.castSucc)
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, t ≤ clock G δ T ω →
      let X := fun i => (S.equation i).path t ω
      StrictMono (Sum.elim X (G.path t ω) ∘ greaterYFlowRankEquiv n) ∧
        (∀ i, X i ∈ Ioo l u) ∧ (∀ k, G.path t ω k ∈ Ioo l u) := by
  filter_upwards [ae_strict_movingWalls_at_positive G E hlu hd hb S hδ hgap hInd ht,
    ae_lower_interior_at_positive G E hlu hd ht] with ω hMove hLower htω
  have hM := hMove htω
  refine ⟨strictMono_greaterYFlowRankEquiv _ _ hM,?_,hLower⟩
  intro i
  exact ⟨(hLower i.castSucc).1.trans (hM i).1,(hM i).2.trans (hLower i.succ).2⟩

variable (C : StageConstruction (b := b) (XB := XB) (hXB := hXB)
  (hXBa := hXBa) (hindX := hindX) G x)

include E hlu hd hb in
/-- Countable stage assembly gives strict rank and interior support for
the actual patched upper paths before the physical lower collision. -/
theorem ae_live_strictRank_and_interior
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < G.collisionTime ω →
      let X := path G C.delta x C.prefixes t ω
      StrictMono (Sum.elim X (G.path t ω) ∘ greaterYFlowRankEquiv n) ∧
        (∀ i, X i ∈ Ioo l u) ∧ (∀ k, G.path t ω k ∈ Ioo l u) := by
  have hStage (j : ℕ) := ae_strictRank_and_interior_at_positive G E hlu hd hb (C.prefixes j)
    (C.delta_pos j) (C.gap j) hInd ht
  filter_upwards [ae_all_iff.mpr hStage,C.patch] with ω hStage hPatch hLive
  have hLife : (t : WithTop ℝ≥0) < lifetime G C.delta ω := by
    rwa [lifetime_eq_collisionTime G C.delta C.delta_pos C.delta_zero C.gap ω]
  obtain ⟨j,hj⟩ := (lt_lifetime_iff G C.delta ω t).mp hLife
  have h := hStage j hj.le
  have hxEq : (fun i => ((C.prefixes j).equation i).path t ω) =
      path G C.delta x C.prefixes t ω :=
    funext fun i => (hPatch j t hj.le i).1
  change StrictMono (Sum.elim (fun i => ((C.prefixes j).equation i).path t ω)
      (G.path t ω) ∘ greaterYFlowRankEquiv n) ∧ _ at h
  rw [hxEq] at h
  exact h

include E hlu hd hb in
/-- The genuine killed positive-time ranked observation lies in the
strict physical terminal chamber almost surely. -/
theorem ae_live_rank_mem_strictInterior
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < G.collisionTime ω →
      Sum.elim (path G C.delta x C.prefixes t ω) (G.path t ω) ∘ greaterYFlowRankEquiv n ∈
        interiorStrictChamber (Ioo l u) (2*n+1) := by
  filter_upwards [ae_live_strictRank_and_interior G E hlu hd hb C hInd ht] with ω h hLive
  obtain ⟨hStrict,hX,hY⟩ := h hLive
  refine ⟨hStrict,fun i => ?_⟩
  rcases he : greaterYFlowRankEquiv n i with k | k
  · simpa only [Function.comp_def,he,Sum.elim_inl] using hX k
  · simpa only [Function.comp_def,he,Sum.elim_inr] using hY k

include E hlu hd hb in
/-- The actual collision-killed ranked law gives no mass outside the
strict open terminal chamber at every positive deterministic time. -/
theorem killed_rankObservation_apply_strictInterior_compl
    (hInd : ∀ i k, IndepFun (fun ω s => XB i s ω) (fun ω s => YB k s ω) P)
    {t : ℝ≥0} (ht : 0 < t) :
    (P.restrict {ω | (t : WithTop ℝ≥0) < G.collisionTime ω}).map
      (fun ω => Sum.elim (path G C.delta x C.prefixes t ω) (G.path t ω) ∘ greaterYFlowRankEquiv n)
      ((interiorStrictChamber (Ioo l u) (2*n+1))ᶜ) = 0 := by
  let Z (ω : Ω) := Sum.elim (path G C.delta x C.prefixes t ω) (G.path t ω) ∘ greaterYFlowRankEquiv n
  have hZ : Measurable Z := by
    apply Measurable.of_eval
    intro i
    rcases he : greaterYFlowRankEquiv n i with k | k
    · simpa only [Z,Function.comp_def,he,Sum.elim_inl] using (measurable_pi_apply k).comp
        (((path_adapted G C.delta x C.prefixes t).mono (ℱ.le t)).measurable)
    · simpa only [Z,Function.comp_def,he,Sum.elim_inr] using (measurable_pi_apply k).comp
        (((G.adapted t).mono (ℱ.le t)).measurable)
  have hM := (isOpen_interiorStrictChamber (isOpen_Ioo : IsOpen (Ioo l u)) (2*n+1)).measurableSet.compl
  change (Measure.map Z (P.restrict _)) _ = 0
  rw [Measure.map_apply hZ hM,Measure.restrict_apply (hZ hM)]
  apply measure_mono_null_ae (s := _) (t := (∅ : Set Ω)) _ measure_empty
  filter_upwards [ae_live_rank_mem_strictInterior G E hlu hd hb C hInd ht] with ω h hω
  exact (hω.1 (h hω.2)).elim

end InterlacingDiffusions.Stochastic.GreaterYRegularCompactStage
