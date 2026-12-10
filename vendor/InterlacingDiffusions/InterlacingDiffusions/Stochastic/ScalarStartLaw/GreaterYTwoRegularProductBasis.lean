module

public import InterlacingDiffusions.Stochastic.GreaterYRegularInitialGapReferenceBasis
public import InterlacingDiffusions.Stochastic.GreaterYRegularLowerFiltrationLift
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularInitialGapInteriorKilledLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularSourceKernelAlgebra
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYInitialFibreProduct
public import InterlacingDiffusions.Stochastic.RandomInitialFixedTimeDoobHorizons
public import InterlacingDiffusions.Stochastic.RandomInitialSourceBrownianBasis

/-! The actual random-start regular greater-Y reference on the
independent initial-fibre and Brownian product. The autonomous lower
row is built in its own filtration, and both upper pushes are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 220000
set_option maxRecDepth 650

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open ScalarTwoRegularSiegmundFamily GreaterYRegularInitialGapStage
open TwoRegularJointRandomStage (twoRegularLowerContactGap twoRegularUpperContactGap)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {m : ℕ}
local notation "Idx" => Fin (m+1) ⊕ Fin (m+2)

variable (B : (Fin (m+1) ⊕ Fin (m+2)) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
  (hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  {a b : ℝ → ℝ} {l u : ℝ} {hlu : l < u}
  {Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l}
  {Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u}
  {Ld : ℝ≥0} {x : Fin (m+1) → ℝ} {y : Fin (m+2) → ℝ}
  (S : GreaterYTwoRegularSourceSetup (P := P)
    (YB := fun i => B (.inr i)) (hYB := fun i => hB (.inr i))
    (ℱ := ℱ) (hYBa := fun i => hBa (.inr i)) (hindY := fun i => hind (.inr i))
    (XB := fun i => B (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i)) hlu Dₗ Dᵤ Ld x y)

variable
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hcross : ∀ i j : (Fin (m+1) ⊕ Fin (m+2)), i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
  (hjoint : ∀ i j : (Fin (m+1) ⊕ Fin (m+2)), i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω =>
      (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
  (hInd : ∀ i k, IndepFun (fun ω v => B (.inl i) v ω) (fun ω v => B (.inr k) v ω) P)

variable {Ωp : Type*} {mΩp : MeasurableSpace Ωp} (Pp : Measure Ωp) [IsProbabilityMeasure Pp]
  (D : (Fin (m+1) ⊕ Fin (m+2)) → ℝ≥0 → Ωp → ℝ)
  (hD : ∀ i, IsBrownianReal (D i) Pp) (hDm : ∀ i t, Measurable (D i t))
  (hDi : iIndepFun (fun i ω t => D i t ω) Pp)
  (x₀ : interiorStrictChamber (Ioo l u) (m+1))
  (μ : Measure (StrictGreaterYInitialFibre x₀)) [IsProbabilityMeasure μ]

local notation "I" => Ioo l u
local notation "weak" => {z : (Fin (m+1) → ℝ) × (Fin (m+2) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "Pair" => interlacingLiveSet weak I I
local notation "Phys" => twoRegularGreaterYBlockLiveSet l u (m+1)
local notation "Ξ" => InitialProductSpace μ Pp
local notation "Pj" => (μ.prod Pp).completion
local notation "ℱj" => initialProductCompleteFiltration μ Pp (driverVectorNaturalFiltration D hDm)
local notation "ℱl" => initialProductCompleteFiltration μ Pp
  (driverVectorNaturalFiltration (D ∘ Sum.inr) (fun i => hDm (.inr i)))
local notation "Y" => (fun ω : Ξ => ω.1.lowerState)
local notation "QB" => (fun (i : Idx) (t : ℝ≥0) (ω : Ξ) => D i t ω.2)
local notation "w" => InterlacingWallIndices.greaterY (m+1)
local notation "Q" => S.scalar.actualGreaterYTwoRegularInteriorPairKernel (n := m+1)
  hlu hNull Ld S.reflectedLipschitz S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos

include hNull hcross hjoint hInd hD hDi in
/-- The actual joint random-start reference is built on the original
completed independent product for every law on the strict fibre. -/
theorem exists_greaterYTwoRegularProductCouplingBasis
    (R : ScalarDiffusionRegularOn a b I)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I) :
    letI : IsProbabilityMeasure Pj := completion_probability (μ.prod Pp)
    ∃ C : ReflectedFixedTimeKernelBasis Pj ℱj ℱl
      (fun i => QB (.inl i)) a b (twoRegularLowerContactGap w l) (twoRegularUpperContactGap w u)
        x₀.val Y Q,
      (∀ᵐ ω ∂Pj, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < C.lifetime ω → C.observation t ω ∈ Phys) ∧
      ∀ t : ℝ≥0, ∀ᵐ ω ∂Pj, (t : WithTop ℝ≥0) < C.lifetime ω →
        (C.observation t ω).1 ∈ interiorStrictChamber I (m+1) := by
  let _ : IsProbabilityMeasure Pj := completion_probability (μ.prod Pp)
  let BL := D ∘ Sum.inr
  let hBLm : ∀ i t, Measurable (BL i t) := fun i => hDm (.inr i)
  have hLe : ℱl ≤ ℱj := initialProductComplete_driverFiltration_precomp_le μ Pp D hDm Sum.inr
  obtain ⟨hB',hBa',hInd',hCross,hJoint⟩ := initialProductComplete_driverVector_contract μ Pp D hD hDm hDi
  obtain ⟨_,hLBa,hLInd,_,_⟩ := initialProductComplete_driverVector_contract μ Pp BL
    (fun i => hD (.inr i)) hBLm (hDi.precomp Sum.inr_injective)
  have hNullJ (N : Set Ξ) (hN : Pj N = 0) : MeasurableSet[ℱj 0] N :=
    initialProductCompleteFiltration_null_initial μ Pp _ N hN
  have hNullL (N : Set Ξ) (hN : Pj N = 0) : MeasurableSet[ℱl 0] N :=
    initialProductCompleteFiltration_null_initial μ Pp _ N hN
  have hPaths := initialProductComplete_iIndepFun_paths μ Pp D hDm hDi
  have hPathInd (i : Fin (m+1)) (j : Fin (m+2)) :
      IndepFun (fun ω t => QB (.inl i) t ω) (fun ω t => QB (.inr j) t ω) Pj :=
    hPaths.indepFun (show (Sum.inl i : Idx) ≠ Sum.inr j from Sum.inl_ne_inr)
  have hY₀ : Measurable[ℱl 0] (fun ω : Ξ => ω.1) :=
    initialProductCompleteFiltration_initial_measurable μ Pp _
  have hyM : Measurable[ℱl 0] Y := StrictGreaterYInitialFibre.lowerState_measurable.comp hY₀
  have hyI (ω : Ξ) (i : Fin (m+2)) : Y ω i ∈ I := ω.1.lower_mem_interval i
  have hy (ω : Ξ) : StrictMono (Y ω) := ω.1.strictMono
  have h0 (ω : Ξ) : (x₀.val,Y ω) ∈ Pair :=
    ⟨ω.1.interlaces,hy ω,x₀.property.2,hyI ω⟩
  obtain ⟨J,G,⟨C⟩⟩ := exists_source_twoFiltration_stageConstruction
    (YB := fun i => QB (.inr i)) (hYB := fun i => hB' (.inr i))
    (hYBa := hLBa) (hindY := hLInd) (hYBg := fun i => hBa' (.inr i))
    (hindYg := fun i => hInd' (.inr i))
    (XB := fun i => QB (.inl i)) (hXB := fun i => hB' (.inl i))
    (hXBa := fun i => hBa' (.inl i)) (hindX := fun i => hInd' (.inl i))
    (ξ := fun i _ => x₀.val i)
    S.extension R hlu Dₗ Dᵤ Lb Ld hb S.reflectedLipschitz hLe
    (fun N _ => hNullL N) hyM (fun ω i => Ioo_subset_Icc_self (hyI ω i)) hy
    (fun _ => stronglyMeasurable_const) (fun ω => ω.1.interlaces)
  let G' := G.enlargeFiltration (hBg := fun i => hBa' (.inr i)) (hindg := fun i => hInd' (.inr i)) hLe
  let J' := J.enlargeFiltration hLe
  have hSame : G'.path = G.path :=
    G.enlargeFiltration_path (hBg := fun i => hBa' (.inr i)) (hindg := fun i => hInd' (.inr i)) hLe
  have hLC : ∀ᵐ ω ∂Pj, Continuous (G.path · ω) := by
    rw [← hSame]
    exact C.lower_regular.mono (fun _ hz => hz.1)
  have hTL := reflectedFirstCollisionTime_isStoppingTime G.path G.path_adapted hLC hNullL
  have hFixed := initialGapPairObservation_interior_at_deterministic (E := S.swapped)
    hlu QB hB' ℱj hBa' hInd' G' J' C hPathInd S.primal_drift_eq S.dual_drift_eq hy h0
  have hRows {t : ℝ≥0} (ht : 0 < t) :=
    greaterYTwoRegular_source_block_rows B hB ℱ hBa hind S hNull hcross hjoint hInd R Lb hb ht
  have hKill (z₀ : Pair) (s t : ℝ≥0) (hst : s < t) (A : Set Ξ)
      (hA : MeasurableSet[ℱj s] A) :=
    S.scalar.initialGapInteriorPairKilledLaw_eq_bind (P := Pj) (n := m+1) hlu hNull Ld S.reflectedLipschitz
      S.reflectedRegular S.lifetime S.anchor_mem S.normalization_pos QB hB' ℱj hBa' hInd' G' J' C
      hNullJ hCross hJoint hPathInd S.primal_drift_eq S.dual_drift_eq hy h0 z₀ hst A hA
      (hRows (tsub_pos_of_lt hst))
  have hLowAd : StronglyAdapted ℱl G'.path := hSame.symm ▸ G.path_adapted
  have hLowStop : IsStoppingTime ℱl (reflectedFirstCollisionTime G'.path) := hSame.symm ▸ hTL
  have hStrict (t : ℝ≥0) : ∀ᵐ ω ∂Pj, (t : WithTop ℝ≥0) < reflectedFirstCollisionTime G'.path ω →
      (C.pairObservation t ω).1 ∈ interiorStrictChamber I (m+1) := by
    rcases eq_zero_or_pos t with rfl | ht
    · exact Eventually.of_forall fun ω _ => by
        rw [C.pairObservation_initial]
        exact x₀.property
    have hbc : ContinuousOn b (Icc l u) :=
      (S.swapped.regular.dual.drift.mono (subset_univ _)).congr (fun _ hz => S.primal_drift_eq hz)
    have hRank := C.ae_live_strictRank S.swapped hlu hbc S.lower_drift_continuous hPathInd ht
    filter_upwards [hRank,hFixed t] with ω hr hi hAlive
    let z := C.pairObservation t ω
    have ho := hi hAlive
    have hRank' := (hr hAlive).1
    have hMono : Monotone z.1 := by
      intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hij
      · exact le_rfl
      exact (ho.1 i).2.trans ((ho.2.1.monotone
        (show i.succ ≤ j.castSucc from hij)).trans (ho.1 j).1)
    have hInj : Function.Injective z.1 := by
      intro i j hij
      let r := greaterYFlowRankEquiv (m+1)
      have he : (Sum.elim z.1 z.2 ∘ r) (r.symm (.inl i)) =
          (Sum.elim z.1 z.2 ∘ r) (r.symm (.inl j)) := by
        simpa only [Function.comp_apply,Equiv.apply_symm_apply,Sum.elim_inl] using hij
      exact Sum.inl.inj (r.symm.injective (hRank'.injective he))
    exact ⟨hMono.strictMono_of_injective hInj,ho.2.2.1⟩
  exact exists_fixedTimeKernelBasis_of_selected_stages (P := Pj) (n := m+1) C ℱl hLe hLowAd hLowStop hy Q hFixed hStrict hKill

end InterlacingDiffusions.Stochastic.ScalarStartLaw
