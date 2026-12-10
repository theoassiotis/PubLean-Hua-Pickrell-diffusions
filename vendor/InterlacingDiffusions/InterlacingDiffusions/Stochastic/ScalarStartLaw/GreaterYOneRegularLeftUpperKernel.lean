module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftTypedReflection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftScalarKernels
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerUnequalKernelIntertwining

/-! Reflection of the original primal collision-killed Karlin--McGregor operator. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}

local notation "Iᵣ" => (fun z : ℝ => -z) ⁻¹' I
local notation "aᵣ" => fun z : ℝ => a (-z)
local notation "bᵣ" => fun z : ℝ => -b (-z)
local notation "han" => (fun t => (hBa t).neg)
local notation "hn" => indep_brownianIncrement_neg ℱ hind

variable (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  {Eᵣ : ScalarInteriorExhaustion ((fun z : ℝ => -z) ⁻¹' I) (-c)}
  (Xᵣ : LifetimeScalarKernelFamily (fun z => a (-z)) (fun z => -b (-z)) Eᵣ hB.neg ℱ
    (fun t => (hBa t).neg) (indep_brownianIncrement_neg ℱ hind))
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "hcᵣ" => (reflectedScalarStart (⟨c,hc⟩ : I)).property
local notation "p" => actualLifetimeRegularDensity X R hNull hc hk
local notation "pᵣ" => actualLifetimeRegularDensity Xᵣ R.reflectSpace hNull hcᵣ hk

/-- The literal primal Karlin--McGregor kernel is conjugate under the
same reflection of both source chambers as the interlacing block. -/
theorem actualFellerKMKernel_eq_reflectSpace {n : ℕ} (t : ℝ≥0) :
    actualFellerKMKernel (n := n) X R hNull hc hk t =
      transportKernelBetween (greaterYInteriorChamberReflection I n) (greaterYInteriorChamberReflection I n)
        (actualFellerKMKernel Xᵣ R.reflectSpace hNull hcᵣ hk t) := by
  let s := greaterYInteriorChamberReflection I n
  let e := greaterYRowReflection n
  let U := interiorStrictChamber I n
  let Uᵣ := interiorStrictChamber Iᵣ n
  rcases eq_zero_or_pos t with rfl | ht
  · have h₀ := actualFellerKMKernel_zero (n := n) Xᵣ R.reflectSpace hNull hcᵣ hk
    rw [actualFellerKMKernel_zero,h₀]
    exact (transportKernel_id s).symm
  ext1 x
  let xᵣ := s x
  have hX : ∀ i, xᵣ.val i = -x.val i.rev := fun _ => rfl
  have hS : e ⁻¹' U = Uᵣ := by
    ext z
    change e z ∈ U ↔ z ∈ Uᵣ
    have hPred (x : Fin n → ℝ) : e x ∈ Uᵣ ↔ x ∈ U :=
      and_congr (strictMono_reverseNegate_iff x) (greaterYRowReflection_interior_iff x)
    rw [← hPred (e z)]
    change e (e z) ∈ Uᵣ ↔ z ∈ Uᵣ
    rw [show e (e z) = z from e.left_inv z]
  have hν : Measure.map e (volume.restrict Uᵣ) = volume.restrict U := by
    have hV : Measure.map e (volume : Measure (Fin n → ℝ)) = volume :=
      (measurePreserving_reverseNegateCoordinates (Fin.revPerm (n := n))).map_eq
    rw [← hS,← e.measurableEmbedding.restrict_map,hV]
  have hmap : (Subtype.val : U → (Fin n → ℝ)) ∘ s.symm = e ∘ (Subtype.val : Uᵣ → (Fin n → ℝ)) := rfl
  apply (MeasurableEmbedding.subtype_coe (isOpen_interiorStrictChamber R.isOpen n).measurableSet).map_injective
  rw [transportKernelBetween_apply,Measure.map_map measurable_subtype_coe s.symm.measurable,hmap,
    ← Measure.map_map e.measurable measurable_subtype_coe,
    (actualFellerKMKernel_map_physicalDensity X R hNull hc hk ht x).2,
    (actualFellerKMKernel_map_physicalDensity Xᵣ R.reflectSpace hNull hcᵣ hk ht xᵣ).2,
    map_withDensity_measurableEquiv_of_inverse,hν]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (isOpen_interiorStrictChamber R.isOpen n).measurableSet] with z hz
  have hM : (Matrix.of (fun i j : Fin n => pᵣ t (xᵣ.val i) (e.symm z j))) =
      (Matrix.of (fun i j : Fin n => p t (x.val i) (z j))).submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    exact actualLifetimeRegularDensity_reflectSpace X Xᵣ R hNull hc hk ht
      (x.val i.rev) ⟨z j.rev,hz.2 j.rev⟩
  exact congrArg ENNReal.ofReal (by
    unfold determinantKernel
    rw [hM,Matrix.det_submatrix_equiv_self])

end InterlacingDiffusions.Stochastic.ScalarStartLaw
