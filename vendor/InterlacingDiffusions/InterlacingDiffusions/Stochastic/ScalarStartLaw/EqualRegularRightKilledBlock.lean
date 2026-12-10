module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularActualStoppedBlock
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularRightDeathFaces

/-! Release of the positive-delay equal-size block test at a right
reflecting wall. The lower clock supplies the only two death faces. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false

open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage

open ScalarStartLaw

variable {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {mΩ₀ : MeasurableSpace Ω₀}
  {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hB₀a : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω - B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ}
  {W : ScalarOneWallExhaustion I false wall} {E₀ : ScalarInteriorExhaustion I c}
  (X₀ : OneWallLifetimeKernelFamily a b W hB₀ ℱ₀ hB₀a hind₀)
  (Y₀ : LifetimeScalarKernelFamily a (fun r => deriv a r-b r) E₀ hB₀ ℱ₀ hB₀a hind₀)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hN : scalarFellerLowerN a b I c k q₀.val = ⊤)
  {n : ℕ}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ j, IsBrownianReal (YB j) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ j, StronglyAdapted ℱ (YB j)}
  {hindY : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB j t ω - YB j s ω) inferInstance) (ℱ s) P}
  {y : Fin (n+1) → ℝ} {E : ∀ j, ScalarInteriorExhaustion I (y j)}
  (F : ∀ j, ScalarInteriorFamily P (YB j) (hYB j) ℱ (hYBa j) (hindY j)
    a (fun r => deriv a r-b r) (E j))
  (x : Fin (n+1) → ℝ)
  {XB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω - XB i s ω) inferInstance) (ℱ s) P}
  (A : StageConstruction (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) F (InterlacingWallIndices.equal (n+1)) false wall x)

local notation "w" => InterlacingWallIndices.equal (n+1)
local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "C" => A.charts
local notation "δ" => A.delta
local notation "S" => A.prefixes
local notation "κ" => clock F w δ C S
local notation "τ" => lifetime F w δ C S
local notation "raw" => rawState C F w δ S
local notation "rank" => fun (i j : Fin (n+1)) => if i.val < j.val then (1 : ℝ) else 0
local notation "Q" => X₀.actualProductBlockTest Y₀ R D hNull₀ hc hk L hb hρ hNoise u v

include q₀ huv hN in
set_option maxHeartbeats 950000 in
/-- The actual capped tests are uniformly bounded. Their limit is zero
along every killed observation on a single full-measure event. -/
theorem equalRightRegular_blockCutoff_bound_and_death
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX ⊆ I)
    (hKY : IsCompact KY) (hKYI : KY ⊆ I)
    (μ : Measure (ι → ℝ)) (hμ : μ ≤ volume.restrict (blockTerminalBox (n+1) (n+1) KX KY))
    (f : (ι → ℝ) → ℝ) {Mf : ℝ} (hMf : 0 ≤ Mf) (hf : ∀ᵐ z ∂μ, |f z| ≤ Mf)
    (θ : ℝ) (T : ℝ≥0) (hTθ : (T : ℝ) < θ) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ j ω, ‖cutoffTest C F w δ S (Q μ rank f θ) T j ω‖ ≤ M) ∧
      (∀ᵐ ω ∂P, ¬ (T : WithTop ℝ≥0) < τ ω →
        Tendsto (fun j => cutoffTest C F w δ S (Q μ rank f θ) T j ω) atTop (𝓝 0)) := by
  have hRank (i j : Fin (n+1)) : rank i j ∈ Icc (0 : ℝ) 1 := by
    by_cases h : i.val < j.val <;> simp [h]
  obtain ⟨M,hM,hEst⟩ := X₀.actualProductBlockTest_bound_and_death_of_opposite_sigma
    Y₀ R D hNull₀ hc hk L hb hρ hNoise q₀ u v huv (Or.inr hN) hKX hKXI hKY hKYI μ hμ rank hRank f hMf hf θ
    (sub_pos.mpr hTθ)
  let s (ω : Ω) (j : ℕ) := min T (κ j ω)
  let Z (ω : Ω) (j : ℕ) := raw j (s ω j) ω
  have hBand (ω : Ω) (j : ℕ) : θ-(s ω j : ℝ) ∈ Icc (θ-(T : ℝ)) θ :=
    ⟨sub_le_sub_left (NNReal.coe_le_coe.mpr (min_le_left _ _)) θ,sub_le_self _ (s ω j).coe_nonneg⟩
  have hDomain (ω : Ω) (j : ℕ) :
      (∀ i, Z ω j (.inl i) ∈ insert wall I) ∧ (∀ i, Z ω j (.inr i) ∈ I) :=
    rawState_mem C F w δ S A.delta_pos A.gap j ω (s ω j) (min_le_right _ _)
  have hSample (ω : Ω) := hEst (s ω) (Z ω) (hBand ω)
    (fun j => (hDomain ω j).1) (fun j => (hDomain ω j).2)
  refine ⟨M,hM,fun j ω => (hSample ω).1 j,?_⟩
  have hFaces := equalRightRegular_cutoff_death_faces F w wall x C S
    (fun i => ⟨i,InterlacingWallIndices.equal_lower i⟩) R hNull hc hk q₀.property hN
    A.delta_pos A.delta_zero A.gap A.clock_mono T
  filter_upwards [hFaces,A.lifetime_eq] with ω hω hLife hDead
  rcases hω (by simpa only [← hLife] using hDead) with hColl | hWall
  · exact (hSample ω).2 (Or.inl hColl)
  · exact (hSample ω).2 (Or.inr (Or.inl hWall))

include q₀ huv hN in
/-- Positive-delay conditional block identity on the actual regular system,
with all compact stops removed. The compact stopped means, scalar envelope,
and killed traces are proved, rather than supplied as premises. -/
theorem equalRightRegular_killedBlock_conditional_increment_zero
    (hcross : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω) P)
    (hjoint : ∀ i j : ι, i≠j → ∀ s t, s≤t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω,
         (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω)) inferInstance) (ℱ s) P)
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {KX KY : Set ℝ} (hKX : IsCompact KX) (hKXI : KX⊆I)
    (hKY : IsCompact KY) (hKYI : KY⊆I)
    (μ : Measure (ι → ℝ)) (hμ : μ≤volume.restrict (blockTerminalBox (n+1) (n+1) KX KY))
    (f : (ι → ℝ) → ℝ) (hf : Continuous f)
    (θ : ℝ) (s t : ℝ≥0) (hst : s≤t) (htθ : (t:ℝ)<θ)
    (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ s] A₀) :
    let V := killedTest C F w δ S (Q μ rank f θ)
    Integrable (fun ω => V t ω-V s ω) P ∧ (∫ω in A₀,V t ω-V s ω ∂P)=0 := by
  have hH : IsCompact (blockTerminalBox (n+1) (n+1) KX KY) :=
    isCompact_univ_pi fun i => by cases i <;> assumption
  obtain ⟨M,hM⟩ := hH.exists_bound_of_continuousOn hf.continuousOn
  have hMf : 0≤max M 0 := le_max_right _ _
  have hfBound : ∀ᵐz ∂μ,|f z|≤max M 0 := by
    filter_upwards [ae_mono hμ (ae_restrict_mem hH.measurableSet)] with z hz
    exact (hM z hz).trans (le_max_left _ _)
  obtain ⟨Mt,_,ht,hDeathT⟩ := equalRightRegular_blockCutoff_bound_and_death X₀ Y₀ R D hNull₀ hc hk
    L hb hρ hNoise q₀ u v huv hN F x A hNull hKX hKXI hKY hKYI μ hμ f hMf hfBound θ t htθ
  obtain ⟨Ms,_,hs,hDeathS⟩ := equalRightRegular_blockCutoff_bound_and_death X₀ Y₀ R D hNull₀ hc hk
    L hb hρ hNoise q₀ u v huv hN F x A hNull hKX hKXI hKY hKYI μ hμ f hMf hfBound θ s
    ((NNReal.coe_le_coe.mpr hst).trans_lt htθ)
  apply killedTest_setIntegral_increment_zero C F w δ S A.patch A.clock_mono
    (Q μ rank f θ) s t A₀ hDeathT hDeathS (fun _ => Mt+Ms) (integrable_const _)
  · exact fun j => Eventually.of_forall fun ω => (norm_sub_le _ _).trans (add_le_add (ht j ω) (hs j ω))
  · intro j
    exact actualProductBlockCutoff_setIntegral_increment_zero_of_endpoint X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
      q₀ u v huv (Or.inr hN) F w x A hcross hjoint hKX hKXI hKY hKYI μ hμ rank f hf θ s t hst htθ A₀ hA₀ j

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
