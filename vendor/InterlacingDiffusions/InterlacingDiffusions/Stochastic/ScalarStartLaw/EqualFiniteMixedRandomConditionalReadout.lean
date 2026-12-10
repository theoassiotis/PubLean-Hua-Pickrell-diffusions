module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedRandomStoppedBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedRandomStrictTime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedConditionalFromIncrements
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedInteriorSemigroup
public import InterlacingDiffusions.Kernel.FixedTimeKilledCarrierTransition

/-! The ambient and interior conditional laws of the actual finite mixed
random-start system. Observations use the interior carrier at each
deterministic time, while physical paths may touch a reflecting wall. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

open Set Filter MeasureTheory ProbabilityTheory Matrix Function
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualFiniteMixedRandomStage

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B : ℝ≥0 → Ω₀ → ℝ} {hB : IsBrownianReal B P₀} {ℱ : Filtration ℝ≥0 mΩ₀}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P₀}
  {a b : ℝ → ℝ} {l u : ℝ} {A : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P₀) (hB := hB) (ℱ := ℱ) (hBa := hBa)
    (hind := hind) A)
  {E₁ : ScalarOneWallExhaustion (Ioo l u) false u} {E₂ : ScalarOneWallExhaustion (Ioo l u) true l}
  (X : OneWallLifetimeKernelFamily a b E₁ hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a A.dualDrift E₂ hB ℱ hBa hind)
  (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (Y₀ : ScalarTwoRegularSiegmundFamily P₀ B hB ℱ hBa hind (A.swap Dₗ Dᵤ hlu))
  (hNull : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (RY : ScalarDiffusionRegularOn a A.dualDrift (Ioo l u))
  (DY : ScalarRegularEndpointLimits a A.dualDrift (Ioo l u) l)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (LY : ℝ≥0) (hbY : LipschitzOnWith LY A.dualDrift (Ioo l u))
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

variable (X₀ : ScalarTwoRegularSiegmundFamily P₀ B hB ℱ hBa hind A)

local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "Q₀" => finiteMixedProductBlockTest X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {𝒢 ℱ' : Filtration ℝ≥0 mΩ}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted 𝒢 (YB i)}
  {hindY : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (𝒢 s) P}
  {XB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ' (XB i)}
  {hindX : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ' s) P}
  {x : Fin (n+1) → ℝ} {y : Ω → Fin (n+1) → ℝ}
  (C : Construction (P := P) (𝒢 := 𝒢) (ℱ := ℱ') (YB := YB) (hYB := hYB)
    (hYBa := hYBa) (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    a b A.dualDrift l u x y)
  {hYJ : ∀ i, StronglyAdapted ℱ' (YB i)}
  {hindYJ : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ' s) P}

local notation "Idx" => Fin (n+1) ⊕ Fin (n+1)
local notation "rank" => equalFlowRankEquiv (n+1)
local notation "O" => rankedInteriorTerminal rank I
local notation "Live" => finiteMixedEqualLiveCarrier (n+1) l u
local notation "τ" => C.lifetime
local notation "Pair" => (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)
local notation "weak" => {z : Pair | equalInterlaces z.1 z.2}
local notation "Icar" => interlacingLiveSet weak I I
local notation "K" => finiteMixedEqualAmbientSemigroupKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "Ki" => actualFiniteMixedEqualInteriorKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀

theorem finiteMixed_random_mem_physical (hPatch : C.UpperPatch) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      C.observation t ω ∈ interlacingLiveSet weak (Icc l u) (Ico l u) := by
  filter_upwards [C.live_geometry hPatch] with ω h t ht
  obtain ⟨hI,hX,hY,hRank⟩ := h t ht
  exact ⟨hI,hRank,hX,hY⟩

theorem finiteMixed_random_mem_live (hPatch : C.UpperPatch) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → C.blockPath t ω ∈ Live := by
  filter_upwards [C.live_geometry hPatch] with ω h t ht
  obtain ⟨hI,hX,hY,hRank⟩ := h t ht
  refine ⟨hI,hRank,fun i => ?_⟩
  cases i with
  | inl i => exact hX i
  | inr i => exact hY i

include hYJ hindYJ in
theorem finiteMixed_random_fixedTime_live (hPatch : C.UpperPatch)
    (hInd : ∀ i j, IndepFun (fun ω s => XB i s ω) (fun ω s => YB j s ω) P)
    (hx : ∀ i, x i ∈ I) (hy : ∀ ω i, y ω i ∈ I) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω → C.observation t ω ∈ Icar := by
  rcases eq_zero_or_pos t with rfl | ht
  · filter_upwards [finiteMixed_random_mem_physical C hPatch] with ω hh hLive
    have h := hh 0 hLive
    rw [C.observation_initial] at h ⊢
    exact ⟨h.1,h.2.1,hx,hy ω⟩
  · have hd : ContinuousOn A.dualDrift J := A.regular.dual.drift.mono (subset_univ _)
    have hS := C.fixedTime_blockPath_rank_interior
      (hYJ := hYJ) (hindYJ := hindYJ) hPatch A hd hInd ht
    filter_upwards [finiteMixed_random_mem_physical C hPatch,hS] with ω hh hs hLive
    have h := hh t hLive
    have ho : C.blockPath t ω ∈ O := hs hLive
    exact ⟨h.1,h.2.1,fun i => rankedInteriorTerminal_mem_coordinates rank ho (.inl i),
      fun i => rankedInteriorTerminal_mem_coordinates rank ho (.inr i)⟩

include hYJ hindYJ in
theorem finiteMixed_random_fixedTime_upper_strict (hPatch : C.UpperPatch)
    (hInd : ∀ i j, IndepFun (fun ω s => XB i s ω) (fun ω s => YB j s ω) P)
    (hx : x ∈ interiorStrictChamber I (n+1)) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ ω →
      (C.observation t ω).1 ∈ interiorStrictChamber I (n+1) := by
  rcases eq_zero_or_pos t with rfl | ht
  · exact Eventually.of_forall fun ω _ => by rw [C.observation_initial]; exact hx
  · have hd : ContinuousOn A.dualDrift J := A.regular.dual.drift.mono (subset_univ _)
    filter_upwards [C.fixedTime_blockPath_rank_interior
      (hYJ := hYJ) (hindYJ := hindYJ) hPatch A hd hInd ht] with ω h hLive
    have ho : C.blockPath t ω ∈ O := h hLive
    refine ⟨?_,fun i => rankedInteriorTerminal_mem_coordinates rank ho (.inl i)⟩
    intro i j hij
    have hIdx : (rank).symm (.inl i) < (rank).symm (.inl j) := by
      simp only [Fin.lt_def,equalFlowRankEquiv_symm_val,equalFlowRank]
      have hi : i.val < j.val := hij
      omega
    change C.blockPath t ω (.inl i) < C.blockPath t ω (.inl j)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using ho.1 hIdx

include F hYJ hindYJ in
/-- The actual random-start finite mixed conditional law on the original
joint filtration, with the literal absorbing-right lower clock. -/
theorem finiteMixed_equal_random_killedEventLaw_eq_bind [P.IsComplete]
    (hPatch : C.UpperPatch)
    {c₀ : ℝ} {E : ScalarInteriorExhaustion I c₀}
    (U : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
    (V₀ : LifetimeScalarKernelFamily a A.dualDrift E hB ℱ hBa hind)
    (hNull' : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ' 0] N)
    (hPaths : iIndepFun (fun i ω t => YB i t ω) P)
    (hcross : ∀ i j : Idx, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω) P)
    (hjoint : ∀ i j : Idx, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω,
          (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω)) inferInstance) (ℱ' s) P)
    (hInd : ∀ i j, IndepFun (fun ω s => XB i s ω) (fun ω s => YB j s ω) P)
    (s t : ℝ≥0) (hst : s < t) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ' s] A₀) :
    let At (p : ℝ≥0) := {ω : Ω | (p : WithTop ℝ≥0) < τ ω}
    (P.restrict (A₀ ∩ At t)).map (C.blockPath t) =
      ((P.restrict (A₀ ∩ At s)).map (C.blockPath s)).bind (K (t-s)) := by
  have hAdd := F.finiteMixedEqualAmbientSemigroupKernel_add
    (hYB := hYB) (hYBa := hYJ) (hindY := hindYJ) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ hNull' hPaths hcross hjoint hInd
  have hRows (r : ℝ≥0) (hr : 0 < r) (w : Idx → ℝ) :=
    F.finiteMixedEqualAmbientBlockKernel_subprobability
      (hYB := hYB) (hYBa := hYJ) (hindY := hindYJ) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ hNull' hPaths hcross hjoint hInd hr w
  have hd : ContinuousOn A.dualDrift J := A.regular.dual.drift.mono (subset_univ _)
  apply F.finiteMixed_equal_killedEventLaw_eq_bind_of_product_increments X Y hlu Dₗ Dᵤ Y₀
    hNull R RY DY L hb LY hbY hρ hNoise X₀ U V₀ hAdd
    (fun r hr w => (hRows r hr w).1) (fun r hr w hw => (hRows r hr w).2 hw)
    C.blockPath τ C.blockPath_adapted C.lifetime_isStoppingTime
    (fun r => (finiteMixed_random_mem_live C hPatch).mono fun _ h => h r)
    (fun r hr => C.fixedTime_blockPath_rank_interior (hYJ := hYJ) (hindYJ := hindYJ) hPatch A hd hInd hr)
    s t hst A₀ hA₀
  intro p q _ hJ f f' hf _ _ _ _ θ hθ
  let μ := Measure.pi (fun _ : Idx => volume.restrict (Icc p q))
  let g (w : Idx → ℝ) := ∏ j, f j (w j)
  have hμ : μ ≤ volume.restrict (blockTerminalBox (n+1) (n+1) (Icc p q) (Icc p q)) := by
    rw [blockTerminalBox,volume_pi,Measure.restrict_pi_pi]
    apply le_of_eq
    apply congrArg Measure.pi
    funext i
    cases i <;> rfl
  have hg : Continuous g :=
    continuous_finsetProd _ fun j _ => (hf j).comp (continuous_apply j)
  exact (F.finiteMixed_random_killed_product_block_increment X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY
    L hb LY hbY hρ hNoise X₀ C (hYJ := hYJ) (hindYJ := hindYJ) hcross hjoint
    isCompact_Icc hJ isCompact_Icc hJ μ hμ g hg θ s t hst.le hθ A₀ hA₀).2

/-- Read the same earlier-event transition on the deterministic-time
interior carrier of the continuous physical path. -/
theorem finiteMixed_equal_random_killedCarrier_eq_bind
    (z₀ : Icar) (s t : ℝ≥0) (A₀ : Set Ω)
    (hLive : ∀ r : ℝ≥0, ∀ᵐ ω ∂P, (r : WithTop ℝ≥0) < τ ω → C.observation r ω ∈ Icar)
    (hAmbient : let At (p : ℝ≥0) := {ω : Ω | (p : WithTop ℝ≥0) < τ ω}
      (P.restrict (A₀ ∩ At t)).map (C.blockPath t) =
        ((P.restrict (A₀ ∩ At s)).map (C.blockPath s)).bind (K (t-s))) :
    nnrealKilledCarrierMeasure (P.restrict A₀) z₀ C.observation τ t =
      (nnrealKilledCarrierMeasure (P.restrict A₀) z₀ C.observation τ s).bind (Ki (t-s)) := by
  have hS : MeasurableSet (Icar : Set Pair) :=
    interlacingLiveSet_measurableSet (isClosed_equalInterlacing (n+1))
      R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Idx => ℝ)).symm
  have hEmb : MeasurableEmbedding (fun z : Icar => e z.val) :=
    e.measurableEmbedding.comp (MeasurableEmbedding.subtype_coe hS)
  have hAt (r : ℝ≥0) : MeasurableSet {ω | (r : WithTop ℝ≥0) < τ ω} :=
    ℱ'.le r _ (C.lifetime_isStoppingTime.measurableSet_gt r)
  apply nnrealKilledCarrierMeasure_bind_of_ambient (P.restrict A₀) hS z₀ C.observation τ e
    e.measurable hEmb s t (Ki (t-s)) (K (t-s))
    (fun r => ((C.observation_adapted r).mono (ℱ'.le r)).measurable) hAt
    (fun r => ae_restrict_of_ae (hLive r))
    (map_sum_actualFiniteMixedEqualInteriorKernel X Y hlu Dₗ Dᵤ Y₀ hNull
      R RY DY L hb LY hbY hρ hNoise X₀ (t-s))
  have he (r : ℝ≥0) : (e ∘ C.observation r) = C.blockPath r := rfl
  rw [he t,he s,Measure.restrict_restrict (hAt t),Measure.restrict_restrict (hAt s),
    inter_comm _ A₀, inter_comm _ A₀]
  exact hAmbient

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
