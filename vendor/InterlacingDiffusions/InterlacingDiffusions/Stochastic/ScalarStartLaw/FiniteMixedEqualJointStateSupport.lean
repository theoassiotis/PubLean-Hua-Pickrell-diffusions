module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedDoobContinuousCoupling

/-! The finite mixed source determinant and its Doob transform both
place positive-time observations on the strict interior joint carrier. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option quotPrecheck false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw OneWallLifetimeKernelFamily

/-- The strict joint starts belong to the interior observation carrier
and have no moving contact at the starting time. -/
def finiteMixedEqualStrictStates (l u : ℝ) (m : ℕ) : Set (EqualInitialLive (Ioo l u) m) :=
  {z | z.val.1 ∈ interiorStrictChamber (Ioo l u) m ∧ ∀ i j, z.val.1 i ≠ z.val.2 j}

theorem measurableSet_finiteMixedEqualStrictStates (l u : ℝ) (m : ℕ) :
    MeasurableSet (finiteMixedEqualStrictStates l u m) := by
  let S := EqualInitialLive (Ioo l u) m
  have hX : Measurable (fun z : S => z.val.1) := measurable_fst.comp measurable_subtype_coe
  have hY : Measurable (fun z : S => z.val.2) := measurable_snd.comp measurable_subtype_coe
  unfold finiteMixedEqualStrictStates
  simp only [ofPred_and,ofPred_forall]
  exact (hX (isOpen_interiorStrictChamber isOpen_Ioo m).measurableSet).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      (measurableSet_eq_fun ((measurable_pi_apply i).comp hX) ((measurable_pi_apply j).comp hY)).compl)

/-- A strict joint state is exactly a strict lower fibre point over
its original upper coordinates. -/
theorem exists_finiteMixedStrictFibrePair_eq_of_mem {l u : ℝ} {m : ℕ}
    {z : EqualInitialLive (Ioo l u) m} (hz : z ∈ finiteMixedEqualStrictStates l u m) :
    ∃ (x : interiorStrictChamber (Ioo l u) m) (y : StrictEqualInitialFibre x), y.pair = z := by
  let x : interiorStrictChamber (Ioo l u) m := ⟨z.val.1,hz.1⟩
  exact ⟨x,⟨z,rfl,fun i j => (hz.2 j i).symm⟩,rfl⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {A : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P) (hB := hB) (ℱ := ℱ) (hBa := hBa)
    (hind := hind) A)
  {E₁ : ScalarOneWallExhaustion (Ioo l u) false u}
  {E₂ : ScalarOneWallExhaustion (Ioo l u) true l}
  (X : OneWallLifetimeKernelFamily a b E₁ hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a A.dualDrift E₂ hB ℱ hBa hind)
  (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (Y₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind (A.swap Dₗ Dᵤ hlu))
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (RY : ScalarDiffusionRegularOn a A.dualDrift (Ioo l u))
  (DY : ScalarRegularEndpointLimits a A.dualDrift (Ioo l u) l)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (LY : ℝ≥0) (hbY : LipschitzOnWith LY A.dualDrift (Ioo l u))
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y)) ^ 2 ≤ ρ |x-y|)
  (X₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)
  {n : ℕ}

local notation "Row" => Fin (n+1) → ℝ
local notation "Pair" => Row × Row
local notation "weak" => {z : Pair | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weak (Ioo l u) (Ioo l u)
local notation "Physical" => interlacingLiveSet weak (Icc l u) (Ico l u)
local notation "Xi" => interiorStrictChamber (Ioo l u) (n+1)
local notation "Xphysical" => interiorStrictChamber (Ioc l u) (n+1)
local notation "Λ" => actualFiniteMixedEqualNormalizedLink (n := n) R
local notation "Ki" => actualFiniteMixedEqualInteriorKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "Qh" => actualFiniteMixedEqualJointDoobKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀

/-- The literal normalized fibre is supported on the same strict joint
state carrier used by the actual deterministic joint restarts. -/
theorem ae_finiteMixedEqualNormalizedLink_strict
    (h : Xi → ℝ≥0∞) (x : Xi) :
    ∀ᵐ z ∂Λ h x, z ∈ finiteMixedEqualStrictStates l u (n+1) := by
  let mid := (l+u)/2
  have hMid : mid ∈ Ioo l u := ⟨by dsimp [mid]; linarith [(x.property.2 0).1,(x.property.2 0).2],
    by dsimp [mid]; linarith [(x.property.2 0).1,(x.property.2 0).2]⟩
  let speed := actualPhysicalDualSpeed (Ioo l u) a b mid 1
  have hSpeed : Measurable speed := measurable_actualPhysicalDualSpeed R hMid 1
  have hSpeedFin (r : ℝ) : speed r ≠ ∞ := actualPhysicalDualSpeed_ne_top r
  let hf : Live → ℝ≥0∞ := h ∘ liveYProjection
  have hMap : (StrictEqualInitialFibre.measure (x := x) R.isOpen hSpeedFin hf).map
      StrictEqualInitialFibre.pair = Λ h x :=
    StrictEqualInitialFibre.map_measure (x := x) R.isOpen hSpeed hSpeedFin hf
  rw [← hMap]
  apply (ae_map_iff StrictEqualInitialFibre.pair_embedding.measurable.aemeasurable
    (measurableSet_finiteMixedEqualStrictStates l u _)).mpr
  apply ae_of_all
  intro y
  change y.val.val.1 ∈ Xi ∧ _
  rw [y.property.1]
  exact ⟨x.property,fun i j => (y.property.2 j i).symm⟩

/-- The finite mixed joint Doob kernel places every positive elapsed
observation on the strict interior joint starting carrier. -/
theorem actualFiniteMixedEqualJointDoobKernel_ae_strict
    (rate : ℝ) (h : Xi → ℝ≥0∞) (hh : Measurable h)
    {t : ℝ≥0} (ht : 0 < t) (z : Live) :
    ∀ᵐ y ∂Qh rate h t z, y ∈ finiteMixedEqualStrictStates l u (n+1) := by
  let _ : IsSFiniteKernel (Ki t) :=
    actualFiniteMixedEqualInteriorKernel_isSFinite X Y hlu Dₗ Dᵤ Y₀ hNull
      R RY DY L hb LY hbY hρ hNoise X₀ t
  let hf : Live → ℝ≥0∞ := h ∘ liveYProjection
  have hm : Measurable hf := hh.comp measurable_liveYProjection
  change ∀ᵐ y ∂(Ki t).withDensity (fun z y => (fellerDoobEigenvalue rate t)⁻¹ * hf y / hf z) z,
    y ∈ finiteMixedEqualStrictStates l u (n+1)
  rw [Kernel.withDensity_apply _ (measurable_weight hm hm _)]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  let e (w : Live) : (Fin (n+1) ⊕ Fin (n+1)) → ℝ := Sum.elim w.val.1 w.val.2
  have he : Measurable e :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (n+1) ⊕ Fin (n+1) => ℝ)).symm.measurable.comp
      measurable_subtype_coe
  let r := equalFlowRankEquiv (n+1)
  let O := rankedInteriorTerminal r (Ioo l u)
  have hO : MeasurableSet O := (isOpen_rankedInteriorTerminal r R.isOpen).measurableSet
  have hRank : ∀ᵐ w ∂(Ki t z).map e, w ∈ O := by
    rw [show (Ki t z).map e = _ from map_sum_actualFiniteMixedEqualInteriorKernel_pos
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ ht z]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hO)
  filter_upwards [ae_of_ae_map he.aemeasurable hRank] with w hw
  refine ⟨⟨?_,w.property.2.2.1⟩,?_⟩
  · intro i j hij
    have hIdx : r.symm (.inl i) < r.symm (.inl j) := by
      simp only [r,Fin.lt_def,equalFlowRankEquiv_symm_val,equalFlowRank]
      have hlt : i.val < j.val := hij
      omega
    have h := hw.1 hIdx
    simpa only [Function.comp_apply,Equiv.apply_symm_apply,e,Sum.elim_inl] using h
  · intro i j hEq
    have h := hw.1.injective (show (e w ∘ r) (r.symm (.inl i)) = (e w ∘ r) (r.symm (.inr j)) by
      simpa only [Function.comp_apply,Equiv.apply_symm_apply,e,Sum.elim_inl,Sum.elim_inr] using hEq)
    apply Sum.inl_ne_inr (a := i) (b := j)
    simpa only [Equiv.apply_symm_apply] using congrArg r h

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
