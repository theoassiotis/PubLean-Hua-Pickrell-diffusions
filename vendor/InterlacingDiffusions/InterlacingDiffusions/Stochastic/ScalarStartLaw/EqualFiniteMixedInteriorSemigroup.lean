module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedSemigroup
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedLowerKernelProjection

/-! The finite mixed source semigroup on the typed interior carrier. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 2400000

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualFiniteMixedStage
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage.CompactStage
  (stageBrownian stageBrownian_isBrownian stageBrownian_adapted stageBrownian_increment)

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
local notation "mid" => (l+u)/2
local notation "mhat" => scalarScaleDensity a b mid 1
local notation "Q₀" => finiteMixedProductBlockTest X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀


variable {n : ℕ}
local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "weak" => {z : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak I I
local notation "Q" => actualFiniteMixedEqualInteriorKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "K" => finiteMixedEqualAmbientSemigroupKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "e" => (fun w : Live => Sum.elim w.val.1 w.val.2)

theorem map_sum_actualFiniteMixedEqualInteriorKernel (t : ℝ≥0) (z : Live) :
    Measure.map e (Q t z) = K t (e z) := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [actualFiniteMixedEqualInteriorKernel_zero]
    simp only [finiteMixedEqualAmbientSemigroupKernel,ite_true,Kernel.id_apply]
    exact Measure.map_dirac'
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : ι => ℝ)).symm.measurable.comp
        measurable_subtype_coe) z
  have hz : e z ∈ finiteMixedEqualLiveCarrier (n+1) l u := by
    refine ⟨z.property.1,z.property.2.1,?_⟩
    intro i
    cases i with
    | inl i => exact Ioo_subset_Icc_self (z.property.2.2.1 i)
    | inr i => exact Ioo_subset_Ico_self (z.property.2.2.2 i)
  rw [map_sum_actualFiniteMixedEqualInteriorKernel_pos X Y hlu Dₗ Dᵤ Y₀ hNull
    R RY DY L hb LY hbY hρ hNoise X₀ ht z]
  simp only [finiteMixedEqualAmbientSemigroupKernel,ite_eq_right ht.ne']
  exact (finiteMixedEqualAmbientBlockKernel_apply X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY
    L hb LY hbY hρ hNoise X₀ ht hz).symm

include F in
/-- The original mixed determinant satisfies Chapman–Kolmogorov on
the interior observation carrier. -/
theorem actualFiniteMixedEqualInteriorKernel_add (s t : ℝ≥0) : Q (s+t) = Q t ∘ₖ Q s := by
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
  have hAdd := F.finiteMixedEqualAmbientSemigroupKernel_add
    (P := P') (ℱ' := ℱ') (YB := fun i => B' (.inr i)) (hYB := fun i => hB' (.inr i))
    (hYBa := fun i => hBa' (.inr i)) (hindY := fun i => hind' (.inr i))
    (XB := fun i => B' (.inl i)) (hXB := fun i => hB' (.inl i))
    (hXBa := fun i => hBa' (.inl i)) (hindX := fun i => hind' (.inl i))
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
    (fun N _ hn => hNull' N hn) (hPaths.precomp Sum.inr_injective)
    (by simpa only [hSum] using hCross) (by simpa only [hSum] using hJoint) hInd s t
  have he : MeasurableEmbedding e :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι => ℝ)).symm.measurableEmbedding.comp
      (MeasurableEmbedding.subtype_coe
        (interlacingLiveSet_measurableSet (isClosed_equalInterlacing (n+1))
          R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed))
  have hRow := map_sum_actualFiniteMixedEqualInteriorKernel
    (n := n) X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
  ext1 z
  apply he.map_injective
  rw [hRow,hAdd,Kernel.comp_apply,Kernel.comp_apply,
    Measure.map_bind (Q t).aemeasurable he.measurable.aemeasurable,
    ← hRow s z,Measure.bind_map he.measurable.aemeasurable (K t).aemeasurable]
  simp_rw [hRow t]

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
