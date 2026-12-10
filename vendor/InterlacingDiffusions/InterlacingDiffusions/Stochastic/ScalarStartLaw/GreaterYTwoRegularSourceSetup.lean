module

public import InterlacingDiffusions.Stochastic.GreaterYRegularLiveContact
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKilling

/-! Original-source setup for two regular absorbing primal endpoints.
The actual equations use the original drivers. The analytic scalar pair
uses the exact swapped chart, with reflected dual and absorbed primal. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open GreaterYRegularCompactStage ScalarTwoRegularSiegmundFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hYBa : ∀ i, StronglyAdapted ℱ (YB i)}
  {hindY : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => YB i t ω-YB i s ω) inferInstance) (ℱ s) P}
  {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ}

/-- All process and scalar analytic inputs for the regular absorbing
greater-Y branch, retaining their exact original-source compatibility. -/
structure GreaterYTwoRegularSourceSetup (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (Ld : ℝ≥0) (x : Fin n → ℝ) (y : Fin (n+1) → ℝ) where
  extension : ScalarTwoRegularExtension a b l u
  lower : PhysicalReflectedLowerRow P n YB hYB ℱ hYBa hindY a extension.dualDrift l u y
  stages : StageConstruction (b := b) (XB := XB) (hXB := hXB)
    (hXBa := hXBa) (hindX := hindX) lower x
  scalar : ScalarTwoRegularSiegmundFamily P (YB 0) (hYB 0) ℱ (hYBa 0) (hindY 0)
    (extension.swap Dₗ Dᵤ hlu)
  anchor : Ioo l u
  normalization : ℝ
  normalization_pos : 0 < normalization
  interior : ScalarInteriorExhaustion (Ioo l u) anchor.val
  lifetime : LifetimeScalarKernelFamily (extension.swap Dₗ Dᵤ hlu).diffusion
    (extension.swap Dₗ Dᵤ hlu).dualDrift interior (hYB 0) ℱ (hYBa 0) (hindY 0)
  reflectedRegular : ScalarDiffusionRegularOn a extension.dualDrift (Ioo l u)
  reflectedLipschitz : LipschitzOnWith Ld extension.dualDrift (Ioo l u)

variable {hlu : l < u}
  {Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l}
  {Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u}
  {Ld : ℝ≥0} {x : Fin n → ℝ} {y : Fin (n+1) → ℝ}
  (S : GreaterYTwoRegularSourceSetup (P := P) (YB := YB) (hYB := hYB)
    (ℱ := ℱ) (hYBa := hYBa) (hindY := hindY) (XB := XB) (hXB := hXB)
    (hXBa := hXBa) (hindX := hindX) hlu Dₗ Dᵤ Ld x y)

namespace GreaterYTwoRegularSourceSetup

/-- The exact coefficient chart used by the analytic reflected dual. -/
def swapped : ScalarTwoRegularExtension a S.extension.dualDrift l u :=
  S.extension.swap Dₗ Dᵤ hlu

/-- The common scalar anchor lies in the actual physical interior. -/
theorem anchor_mem : S.anchor.val ∈ Ioo l u := S.anchor.property

/-- The actual upper equations keep the original primal drift even at
the two physical endpoints. -/
theorem primal_drift_eq : EqOn b S.swapped.dualDrift (Icc l u) := by
  intro z hz
  rw [swapped,S.extension.swap_dualDrift Dₗ Dᵤ hlu]
  exact (S.extension.drift_eq hz).symm

/-- The autonomous lower equations use exactly the reflected analytic
drift on the entire physical carrier. -/
theorem dual_drift_eq : EqOn S.extension.dualDrift S.swapped.drift (Icc l u) :=
  fun _ _ => rfl

/-- Before a physical endpoint is reached, the autonomous lower drift
is the literal original Siegmund expression. At the endpoints it keeps
the finite traces supplied by the original coefficient chart. -/
theorem lower_drift_eq_original_dual :
    EqOn S.extension.dualDrift (fun z => deriv a z-b z) (Ioo l u) :=
  fun _ hz => S.extension.dual_drift_eq hz

/-- The genuine physical lower drift is continuous through both walls. -/
theorem lower_drift_continuous : ContinuousOn S.extension.dualDrift (Icc l u) :=
  S.extension.regular.dual.drift.mono (subset_univ _)

/-- The original dual YW constant extends to both physical endpoints. -/
theorem reflectedLipschitz_closed : LipschitzOnWith Ld S.extension.dualDrift (Icc l u) := by
  have hc := S.lower_drift_continuous
  rw [← closure_Ioo hlu.ne] at hc ⊢
  exact LipschitzOnWith.closure hc S.reflectedLipschitz

end GreaterYTwoRegularSourceSetup

/-- Every admissible source start has actual stages on the original
Brownian basis using one already fixed original coefficient extension.
In particular, the autonomous lower drift is exactly `E.dualDrift`, so
the scalar analytic family can remain fixed while the start varies. -/
theorem exists_greaterYRegularStageConstruction_of_fixed_extension
    (E : ScalarTwoRegularExtension a b l u)
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    (hy : StrictMono y) (hyD : ∀ i, y i ∈ Icc l u) (hxy : greaterYInterlaces x y) :
    ∃ G : PhysicalReflectedLowerRow P n YB hYB ℱ hYBa hindY a E.dualDrift l u y,
      Nonempty (StageConstruction (b := b) (XB := XB) (hXB := hXB)
        (hXBa := hXBa) (hindX := hindX) G x) := by
  let V (i : Fin (n+1)) : ScalarTwoRegularSiegmundFamily P (YB i) (hYB i)
      ℱ (hYBa i) (hindY i) (E.swap Dₗ Dᵤ hlu) :=
    (exists_scalarTwoRegularSiegmundFamily (hYB i) ℱ (hYBa i) (hindY i)
      (fun N _ hN => hNull N hN) (E.swap Dₗ Dᵤ hlu) hlu).some
  obtain ⟨G,_⟩ := PhysicalReflectedLowerRow.exists_of_scalarFamilies V hlu hyD hNull
  exact ⟨G,exists_stageConstruction G x R hlu Dₗ Dᵤ Lb hb hy hxy hNull⟩

/-- Original (R), both (BC+) limits and the two original YW drift bounds
construct all equations and the exact swapped scalar analytic inputs.
Only scalar Brownian independent-past data are needed for this setup;
cross-driver independence remains available for the subsequent law proof. -/
theorem exists_greaterYTwoRegularSourceSetup
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hlu : l < u)
    (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
    (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
    (Lb Ld : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
    (hdual : LipschitzOnWith Ld (fun z => deriv a z-b z) (Ioo l u))
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    (hy : StrictMono y) (hyD : ∀ i, y i ∈ Icc l u) (hxy : greaterYInterlaces x y) :
    Nonempty (GreaterYTwoRegularSourceSetup (P := P) (YB := YB) (hYB := hYB)
      (ℱ := ℱ) (hYBa := hYBa) (hindY := hindY) (XB := XB) (hXB := hXB)
      (hXBa := hXBa) (hindX := hindX) hlu Dₗ Dᵤ Ld x y) := by
  obtain ⟨E,G,⟨C⟩⟩ := exists_source_stageConstruction
    (P := P) (YB := YB) (hYB := hYB) (hYBa := hYBa) (hindY := hindY)
    (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    x R hlu Dₗ Dᵤ Lb hb hy hyD hxy hNull
  let A := E.swap Dₗ Dᵤ hlu
  obtain ⟨F⟩ := exists_scalarTwoRegularSiegmundFamily (hYB 0) ℱ (hYBa 0) (hindY 0)
    (fun N _ hN => hNull N hN) A hlu
  have hc : (l+u)/2 ∈ Ioo l u := ⟨by linarith,by linarith⟩
  obtain ⟨D⟩ := exists_scalarInteriorExhaustion R.isOpen R.ordConnected hc
  obtain ⟨H⟩ := exists_lifetimeScalarKernelFamily_of_regular (hYB 0) ℱ (hYBa 0) (hindY 0)
    (fun N _ hN => hNull N hN) (dualInteriorRegular (E := A)) hc D
  have hReg : ScalarDiffusionRegularOn a E.dualDrift (Ioo l u) :=
    { R with drift := R.dual.drift.congr (fun z hz => E.dual_drift_eq hz) }
  have hLip : LipschitzOnWith Ld E.dualDrift (Ioo l u) := by
    intro z hz v hv
    rw [show E.dualDrift z = deriv a z-b z from E.dual_drift_eq hz,
      show E.dualDrift v = deriv a v-b v from E.dual_drift_eq hv]
    exact hdual hz hv
  exact ⟨⟨E,G,C,F,⟨(l+u)/2,hc⟩,1,one_pos,D,H,hReg,hLip⟩⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
