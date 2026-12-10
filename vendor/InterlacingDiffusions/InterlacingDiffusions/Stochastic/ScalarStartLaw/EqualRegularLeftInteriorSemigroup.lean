module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftConditionalLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftNormalizedKernel

/-! The source semigroup on the interior observation carrier and its
lower-coordinate Doob transform. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2500000

open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I true wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)

variable {n : ℕ}
local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "weak" => {z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak I I
local notation "Upper" => interiorStrictChamber I (n+1)
local notation "Q" => actualAbsorbingLeftEqualInteriorKernel (n := n)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "A" => absorbingLeftEqualAmbientSemigroupKernel (n := n)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "Qh" => actualAbsorbingLeftEqualJointDoobKernel (n := n) X Y G R R' D'
  hNull hc hk L hbd hρ hNoise u v
local notation "Kw" => Y.actualOneWallUpperKernel (m := n+1) G R' D' hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk)) L hbd hρ hNoise u v
local notation "Ky" => fun t => regularInteriorUpperKernel R.isOpen (Kw t)
local notation "e" => (fun w : Live => Sum.elim w.val.1 w.val.2)

include D hd q₀ huv in
theorem map_sum_actualAbsorbingLeftEqualInteriorKernel
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    (t : ℝ≥0) (z : Live) : Measure.map e (Q t z) = A t (e z) := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [actualAbsorbingLeftEqualInteriorKernel_zero]
    simp only [absorbingLeftEqualAmbientSemigroupKernel,ite_true,Kernel.id_apply]
    exact Measure.map_dirac'
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : ι => ℝ)).symm.measurable.comp
        measurable_subtype_coe) z
  have hz : e z ∈ absorbingLeftEqualLiveCarrier (n+1) I wall := by
    refine ⟨z.property.1,z.property.2.1,?_⟩
    intro i
    cases i with
    | inl i => exact mem_insert_of_mem _ (z.property.2.2.1 i)
    | inr i => exact mem_insert_of_mem _ (z.property.2.2.2 i)
  rw [map_sum_actualAbsorbingLeftEqualInteriorKernel_pos X Y G R R' D D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv (Or.inl hSigma) ht z]
  simp only [absorbingLeftEqualAmbientSemigroupKernel,ite_eq_right ht.ne']
  exact (absorbingLeftEqualAmbientBlockKernel_apply X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv ht (Or.inl hSigma) hz).symm

include D hd q₀ huv in
/-- The same semigroup on the interior typed carrier used by the weighted
and normalized intertwining identities. -/
theorem actualAbsorbingLeftEqualInteriorKernel_add
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I) (s t : ℝ≥0) :
    Q (s+t) = Q t ∘ₖ Q s := by
  let P' := constructedBrownianDriverMeasure ι
  let ℱ' := constructedBrownianDriverFiltration ι
  let B' := constructedBrownianDriver ι
  let : IsProbabilityMeasure P' := constructedBrownianDriverMeasure_probability ι
  let : P'.IsComplete := constructedBrownianDriverMeasure_complete ι
  obtain ⟨hB',hBa',hind',hCross,hJoint,hNull'⟩ := constructedBrownianDrivers_contract ι
  have hPaths := constructedBrownianDrivers_iIndepFun_paths ι
  have hSum : Sum.elim (fun i => B' (.inl i)) (fun j => B' (.inr j)) = B' := by
    funext i
    cases i <;> rfl
  have hInd (i j : Fin (n+1)) :
      IndepFun (fun ω t => B' (.inl i) t ω) (fun ω t => B' (.inr j) t ω) P' :=
    hPaths.indepFun (show (Sum.inl i : ι) ≠ Sum.inr j from Sum.inl_ne_inr)
  have hAdd := absorbingLeftEqualAmbientSemigroupKernel_add
    (P := P') (ℱ' := ℱ') (YB := fun i => B' (.inr i)) (hYB := fun i => hB' (.inr i))
    (hYBa := fun i => hBa' (.inr i)) (hindY := fun i => hind' (.inr i))
    (XB := fun i => B' (.inl i)) (hXB := fun i => hB' (.inl i))
    (hXBa := fun i => hBa' (.inl i)) (hindX := fun i => hind' (.inl i))
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hSigma Lb hb
    (fun N _ hn => hNull' N hn) (hPaths.precomp Sum.inr_injective)
    (by simpa only [hSum] using hCross) (by simpa only [hSum] using hJoint) hInd s t
  have he : MeasurableEmbedding e :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι => ℝ)).symm.measurableEmbedding.comp
      (MeasurableEmbedding.subtype_coe
        (interlacingLiveSet_measurableSet (isClosed_equalInterlacing (n+1))
          R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed))
  have hRow := map_sum_actualAbsorbingLeftEqualInteriorKernel
    (n := n) X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hSigma
  ext1 z
  apply he.map_injective
  rw [hRow,hAdd,Kernel.comp_apply,Kernel.comp_apply,
    Measure.map_bind (Q t).aemeasurable he.measurable.aemeasurable,
    ← hRow s z,Measure.bind_map he.measurable.aemeasurable (A t).aemeasurable]
  simp_rw [hRow t]

include D hd q₀ huv in
/-- The normalized joint kernels form a Markov semigroup for the actual
all-time killed lower eigenrelation. -/
theorem actualAbsorbingLeftEqualJointDoobKernel_semigroup
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (rate : ℝ) (h : Upper → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y) :
    Qh rate h 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (Qh rate h t)) ∧
      ∀ s t, Qh rate h (s+t) = Qh rate h t ∘ₖ Qh rate h s := by
  let _ (t : ℝ≥0) : IsSFiniteKernel (Q t) := actualAbsorbingLeftEqualInteriorKernel_isSFinite
    X Y G R R' D' hNull hc hk L hbd hρ hNoise u v t
  exact hTransform_semigroup Q (fellerDoobEigenvalue rate)
    (hh.comp measurable_liveYProjection) (fun z => hPos (liveYProjection z))
    (fellerDoobEigenvalue_pos_finite rate) (fellerDoobEigenvalue_zero rate)
    (fellerDoobEigenvalue_add rate)
    (actualAbsorbingLeftEqualInteriorKernel_zero X Y G R R' D' hNull hc hk L hbd hρ hNoise u v)
    (actualAbsorbingLeftEqualInteriorKernel_add X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hSigma Lb hb)
    (fun t => eigen_comp_projection measurable_liveYProjection (Q t) (Ky t)
      (actualAbsorbingLeftEqualInteriorKernel_project_y X Y G R R' D D' hd hNull
        hc hk L hbd hρ hNoise q₀ u v huv hSigma Lb hb t) hh (hEigen t))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
