module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularRightSourceLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularBoundaryFirstJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartVector

/-! Chapman–Kolmogorov for the actual equal-size right-regular
kernel. A genuine source stage is constructed for every half-closed live
start; its fixed-time and conditional source laws identify the same rows. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option quotPrecheck false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
open ScalarStartLaw

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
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

local notation "weak" => {z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak (insert wall I) I
local notation "w" => InterlacingWallIndices.equal (n+1)
local notation "Q" => X₀.actualEqualRightRegularBlockKernel (n := n+1) Y₀ R D hNull₀ hc hk
  L hb hρ hNoise u v

include q₀ huv hN in
/-- Positive-time Chapman–Kolmogorov on the half-closed equal-size
state space. The comparison stage is built from independent Brownian drivers. -/
theorem actualEqualRightRegularBlockKernel_add_pos
    (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) :
    Q ⟨s+t,add_pos hs ht⟩ = Q ⟨t,ht⟩ ∘ₖ Q ⟨s,hs⟩ := by
  let J := Fin (n+1) ⊕ Fin (n+1)
  let P := constructedBrownianDriverMeasure J
  let : IsProbabilityMeasure P := constructedBrownianDriverMeasure_probability J
  let B := constructedBrownianDriver J
  let ℱ := constructedBrownianDriverFiltration J
  obtain ⟨hB,hBa,hind,hcross,hjoint,hNull⟩ := constructedBrownianDrivers_contract J
  have hPaths := constructedBrownianDrivers_iIndepFun_paths J
  have hInd (i j : Fin (n+1)) :
      IndepFun (fun ω t => B (.inl i) t ω) (fun ω t => B (.inr j) t ω) P :=
    hPaths.indepFun (show (Sum.inl i : J) ≠ Sum.inr j from by intro he; cases he)
  have hSum : Sum.elim (fun i => B (.inl i)) (fun j => B (.inr j)) = B := by
    funext i
    cases i <;> rfl
  ext1 z
  let x := z.val.1
  let y := z.val.2
  obtain ⟨ER,⟨FR⟩⟩ := TwoLevelCompactStage.exists_autonomous_dual_prefixes
    (YB := fun j => B (.inr j)) (hYB := fun j => hB (.inr j))
    (hYBa := fun j => hBa (.inr j)) (hindY := fun j => hind (.inr j))
    R hNull (show ∀ j, y j ∈ I from z.property.2.2.2)
  obtain ⟨A⟩ := exists_equalRightRegular_stageConstruction FR wall
    (x' := x) (XB' := fun i => B (.inl i)) (hXB' := fun i => hB (.inl i))
    (hXBa' := fun i => hBa (.inl i)) (hindX' := fun i => hind (.inl i))
    R D hNull (OneWallLifetimeKernelFamily.physicalWall_mem_closure (W := W))
    (fun r hr => by
      have h := W.strict_side_of_mem R.ordConnected D.endpoint_outside hr
      simpa only [Bool.false_eq_true,ite_false] using h)
    L hb hρ hNoise z.property.2.1 z.property.2.2.1 z.property.1
  let z₀ := equalRightRegularInitialState FR x A z.property.1 z.property.2.1
  let Z := fun (a : ℝ≥0) (ω : ConstructedBrownianDriverSpace J) =>
    (path FR w A.delta A.charts A.prefixes a ω,DualInterlacingClock.path FR a ω)
  let τ := lifetime FR w A.delta A.charts A.prefixes
  have emb : MeasurableEmbedding (Subtype.val : Live → (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) :=
    MeasurableEmbedding.subtype_coe
      (OneWallLifetimeKernelFamily.measurableSet_oneWallBlockLiveCarrier (wall := wall)
        weak R.isOpen (isClosed_equalInterlacing (n+1)))
  have hRow (a : ℝ≥0) (ha : 0 < a) :
      nnrealKilledCarrierMeasure P z₀ Z τ a = Q ⟨a,ha⟩ z := by
    apply emb.map_injective
    have hBlock := equalRightRegular_killedLaw_eq_block X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
      q₀ u v huv hN FR x A (by simpa only [hSum] using hcross) (by simpa only [hSum] using hjoint) hInd z.property.1 z.property.2.1 (fun N _ hN => hNull N hN) ha
    have hKernel := X₀.map_actualEqualRightRegularBlockKernel_apply Y₀ R D hNull₀ hc hk
      L hb hρ hNoise q₀ u v huv hN ⟨a,ha⟩ z
    exact hBlock.trans hKernel.symm
  have hst : s < s+t := lt_add_of_pos_right s ht
  have hTrans := equalRightRegular_killedLaw_eq_bind X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
    q₀ u v huv hN FR x A (by simpa only [hSum] using hcross) (by simpa only [hSum] using hjoint) hInd z.property.1 z.property.2.1 (fun N _ hN => hNull N hN)
    hst univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at hTrans
  change nnrealKilledCarrierMeasure P z₀ Z τ (s+t) =
    (nnrealKilledCarrierMeasure P z₀ Z τ s).bind (Q ⟨s+t-s,tsub_pos_of_lt hst⟩) at hTrans
  have hTime : (⟨s+t-s,tsub_pos_of_lt hst⟩ : ScalarPositiveTime) = ⟨t,ht⟩ :=
    Subtype.ext (add_tsub_cancel_left s t)
  have hRowSum : nnrealKilledCarrierMeasure P z₀ Z τ ((s : ℝ)+(t : ℝ)) =
      Q ⟨s+t,add_pos hs ht⟩ z := by
    simpa only [NNReal.coe_add] using hRow (s+t) (add_pos hs ht)
  rw [hTime,hRow s hs,hRowSum] at hTrans
  exact hTrans.trans (Kernel.comp_apply _ _ _).symm

/-- The actual equal-size right-regular transition for every nonnegative time.
At zero it is the identity on the same half-closed live carrier. -/
def actualEqualRightRegularSemigroupKernel (t : ℝ≥0) : Kernel Live Live :=
  if ht : t = 0 then Kernel.id else Q ⟨t,pos_iff_ne_zero.mpr ht⟩

local notation "S" => actualEqualRightRegularSemigroupKernel (n := n) X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise u v

@[simp] theorem actualEqualRightRegularSemigroupKernel_zero : S 0 = Kernel.id := by
  simp [actualEqualRightRegularSemigroupKernel]

/-- Every positive-time row of the all-time wrapper is literally the
original determinant kernel, with no renormalization or replacement. -/
theorem actualEqualRightRegularSemigroupKernel_pos (t : ℝ≥0) (ht : 0 < t) :
    S t = Q ⟨t,ht⟩ := by
  simp only [actualEqualRightRegularSemigroupKernel,dite_eq_right ht.ne']

include q₀ huv hN in
/-- All-time Chapman–Kolmogorov for the actual right-regular equal-size kernel,
with its genuine half-closed starts and identity zero-time transition. -/
theorem actualEqualRightRegularSemigroupKernel_add (s t : ℝ≥0) :
    S (s+t) = S t ∘ₖ S s := by
  by_cases hs : s = 0
  · subst s
    simp
  by_cases ht : t = 0
  · subst t
    simp
  have hs' : 0 < s := pos_iff_ne_zero.mpr hs
  have ht' : 0 < t := pos_iff_ne_zero.mpr ht
  rw [actualEqualRightRegularSemigroupKernel_pos X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise u v
      (s+t) (add_pos hs' ht'),
    actualEqualRightRegularSemigroupKernel_pos X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise u v t ht',
    actualEqualRightRegularSemigroupKernel_pos X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise u v s hs']
  exact actualEqualRightRegularBlockKernel_add_pos X₀ Y₀ R D hNull₀ hc hk L hb hρ hNoise
    q₀ u v huv hN s t hs' ht'

end InterlacingDiffusions.Stochastic.OneWallRegularTwoLevelStage
