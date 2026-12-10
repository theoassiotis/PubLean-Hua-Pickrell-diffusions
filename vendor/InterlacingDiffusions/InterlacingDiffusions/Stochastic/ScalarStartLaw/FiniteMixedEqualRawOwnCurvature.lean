module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualOwnCurvatureCost
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualOwnTraceOccupation
public import InterlacingDiffusions.Stochastic.LinearTraceOwnPushCurvature

/-! Own moving push as the limit of the actual smooth trace curvature
through an earlier stopping time in one original joint stage. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.FiniteMixedEqualRawPrefixData

open LinearTraceOccupation

variable {Ω : Type*} {m : MeasurableSpace Ω} {n : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
  {B : (Fin (n+1) ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} (E : ScalarTwoRegularExtension a b l u)
  {Z : ℝ≥0 → Ω → (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)}
  {pL pU : ℝ≥0 → Ω → Fin (n+1) → ℝ} {κ : ℕ → Ω → ℝ≥0} {τ : Ω → WithTop ℝ≥0}
  (C : FiniteMixedEqualRawPrefixData P ℱ B hB hBa hind a b E.dualDrift l u Z pL pU κ τ)

local notation "J" => Fin (n+1) ⊕ Fin (n+1)
local notation "w" => InterlacingWallIndices.equal (n+1)

variable
  (hcross : ∀ i k : Fin (n+1) ⊕ Fin (n+1), i ≠ k → ∀ s t, s ≤ t → IndepFun
    (fun ω => B i t ω-B i s ω) (fun ω => B k t ω-B k s ω) P)
  (hjoint : ∀ i k : Fin (n+1) ⊕ Fin (n+1), i ≠ k → ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B k t ω-B k s ω)) inferInstance) (ℱ s) P)

include E C hcross hjoint in
/-- On an actual original stage, the smooth own-gap curvature, including
the lower coordinate's noise, converges to precisely the original
individual moving push. -/
theorem curvature_tendsto_actual_ownPush
    (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (k : ℕ) (T : ℝ≥0) (q : Ω → ℝ≥0)
    (hStop : IsStoppingTime ℱ (fun ω => (q ω : WithTop ℝ≥0)))
    (hq : ∀ ω, q ω ≤ min T (κ k ω)) (lower : Bool) (i j : Fin (n+1))
    (hOwn : if lower then (w).lower i = some j else (w).upper i = some j)
    (hChart : ∀ᵐ ω ∂P, ∀ t ≤ q ω, (Z t ω).1 i ∈ Ioo l u) :
    let F (m : ℕ) (ω : Ω) := ∫ r in Ioc (0 : ℝ) (q ω : ℝ),
      ownCurvatureRealCost E lower i j m (Z r.toNNReal ω)
    (∀ m, AEStronglyMeasurable (F m) P) ∧
    TendstoInMeasure P F atTop (fun ω => if lower then pL (q ω) ω i else pU (q ω) ω i) := by
  intro F
  let D := C.traceData hcross hjoint k T
  let S := C.equation k T
  let c := ownCoefficients lower i j
  let Ψ (t : ℝ≥0) (ω : Ω) := trace c 0 (D.X t ω)
  let Qv (t : ℝ≥0) (ω : Ω) := quadratic c (D.K t ω)
  have hIncluded : ∀ᵐ ω ∂P, q ω ≤ min T (κ k ω) := Eventually.of_forall hq
  have hG : ∀ᵐ ω ∂P, ∀ t ≤ q ω, Ψ t ω = ownGap lower i j (Z t ω) ∧
      Qv t ω = 2*a ((Z t ω).1 i)+2*a ((Z t ω).2 j) :=
    C.traceData_ownGap_quadratic hcross hjoint E k T q hIncluded lower i j
  have hGeom := C.ownContactGeometry k T q hIncluded lower i j hOwn hChart
  have hNonneg : ∀ᵐ ω ∂P, ∀ t ≤ q ω, 0 ≤ Ψ t ω := by
    filter_upwards [hG,hGeom] with ω hg hC t ht
    rw [(hg t ht).1]
    exact hC.1 t ht
  have hOwnNorm : (if lower then c (.inl i) else -c (.inl i)) = 1 := by
    cases lower <;> simp [c,ownCoefficients,differenceCoefficients]
  have hRelevant (p : J) (hp : c p ≠ 0) : p = .inl i ∨ p = .inr j := by
    by_contra! he
    exact hp (abs_eq_zero.mp (by simp [c,abs_ownCoefficients,he.1,he.2]))
  have hContact : ∀ᵐ ω ∂P,
      (∀ᵐ t ∂((if lower then D.kL else D.kU) (.inl i) ω).measure.restrict (Icc 0 (q ω)), Ψ t ω = 0) ∧
      (∀ p, c p ≠ 0 → ¬ (lower = true ∧ p = .inl i) →
        ∀ᵐ t ∂(D.kL p ω).measure.restrict (Icc 0 (q ω)), Ψ t ω ≠ 0) ∧
      (∀ p, c p ≠ 0 → ¬ (lower = false ∧ p = .inl i) →
        ∀ᵐ t ∂(D.kU p ω).measure.restrict (Icc 0 (q ω)), Ψ t ω ≠ 0) := by
    filter_upwards [hG,hGeom] with ω hg hC
    have hIcc : Icc (0 : ℝ≥0) (q ω) = Iic (q ω) := by ext t; simp
    simp only [hIcc]
    have hc (K : StieltjesFunction ℝ≥0) (F : ℝ → Prop)
        (hK : ∀ᵐ t ∂K.measure.restrict (Iic (q ω)), F (ownGap lower i j (Z t ω))) :
        ∀ᵐ t ∂K.measure.restrict (Iic (q ω)), F (Ψ t ω) := by
      filter_upwards [hK,ae_restrict_mem measurableSet_Iic] with t ht htq
      rwa [(hg t htq).1]
    refine ⟨?_,?_,?_⟩
    · cases lower
      · exact hc ((S (.inl i)).upperPush ω) (fun x => x = 0) hC.2.1
      · exact hc ((S (.inl i)).lowerPush ω) (fun x => x = 0) hC.2.1
    · intro p hp hNot
      rcases hRelevant p hp with rfl | rfl
      · cases lower
        · exact hc ((S (.inl i)).lowerPush ω) (fun x => x ≠ 0) hC.2.2.1
        · exact (hNot ⟨rfl,rfl⟩).elim
      · exact hc ((S (.inr j)).lowerPush ω) (fun x => x ≠ 0) hC.2.2.2.1
    · intro p hp hNot
      rcases hRelevant p hp with rfl | rfl
      · cases lower
        · exact (hNot ⟨rfl,rfl⟩).elim
        · exact hc ((S (.inl i)).upperPush ω) (fun x => x ≠ 0) hC.2.2.1
      · exact hC.2.2.2.2.mono fun _ h => h.elim
  have hOcc := C.ae_ownTrace_ne_zero E hcross hjoint hNull k T q hStop hq lower i j
  let R (m : ℕ) (ω : Ω) := (1/2:ℝ)*curvatureIntegral Ψ Qv q (1 / (m+1 : ℝ)) ω
  have hR : TendstoInMeasure P R atTop (fun ω => (if lower then c (.inl i) else -c (.inl i))*
      ((if lower then D.kL else D.kU) (.inl i) ω) (q ω)) :=
    D.curvature_tendsto_selectedPush c 0 T q hStop
      (Eventually.of_forall fun ω => (hq ω).trans (min_le_left _ _)) hNonneg hOcc (.inl i) lower hContact
  have hSame (m : ℕ) : R m =ᵐ[P] F m := by
    filter_upwards [hG,C.geometry] with ω hg hcoords
    change (1/2:ℝ)*(∫ r in Ioc (0 : ℝ) (q ω : ℝ),
      softAbsoluteCurvature (1 / (m+1 : ℝ)) (Ψ r.toNNReal ω)*Qv r.toNNReal ω) = _
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have ht := Real.toNNReal_le_iff_le_coe.mpr hr.2
    have he := hg r.toNNReal ht
    have h := hcoords k _ (ht.trans ((hq ω).trans (min_le_right _ _)))
    dsimp only
    rw [he.1,he.2,ownCurvatureRealCost_eq_of_mem E lower i j m _ (h.2.1 i) (Ico_subset_Icc_self (h.2.2.1 j))]
    ring
  refine ⟨fun m => ((D.curvatureIntegral_aestronglyMeasurable c 0 q hStop (1 / (m+1 : ℝ))
    (by positivity)).const_mul (1/2:ℝ)).congr (hSame m),?_⟩
  refine hR.congr hSame ?_
  filter_upwards [C.upper_push_eq] with ω hp
  have h := hp k T (q ω) (hq ω) i
  rw [hOwnNorm,one_mul]
  cases lower
  · exact h.2
  · exact h.1

end InterlacingDiffusions.Stochastic.FiniteMixedEqualRawPrefixData
