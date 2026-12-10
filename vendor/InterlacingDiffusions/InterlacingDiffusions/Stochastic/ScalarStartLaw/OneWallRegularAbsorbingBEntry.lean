module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularAbsorbingSource
public import InterlacingDiffusions.Analysis.ScalarAffineBackwardJets

/-! Actual B-row backward jets from the original source (R), (BC+), YW
and (10)–(11), with either single regular absorbing primal endpoint.
All auxiliary scalar dual families are constructed inside the producer. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 500000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall c : ℝ}
  {E : ScalarInteriorExhaustion I c}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hWall : wall ∈ closure I)
  (hSide : ∀ z ∈ I, if isLower then wall < z else z < wall)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L (fun z => deriv a z-b z) I)
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ : I)
  (hN : if isLower then scalarFellerUpperN a b I c k q₀.val = ⊤
    else scalarFellerLowerN a b I c k q₀.val = ⊤)

local notation "Dom" => (Ioi (0 : ℝ) ×ˢ I)
local notation "mhat" => scalarScaleDensity a b c k

include R D hWall hSide hNull hc hk q₀ hN hb hρ hNoise in
/-- Under the source assumptions, the actual full primal cumulative has
joint backward jets. Every auxiliary reflected dual and its canonical
partner is constructed rather than required as an analytic premise. -/
theorem exists_actualCDF_joint_backward_jets_of_one_regular_absorbing :
    let U (z : I) (t x : ℝ) := X.absorbedRealCDF t.toNNReal x z.val
    ∃ J : C12JointFamilyOn Dom U, ∀ z t x, (t,x) ∈ Dom →
      (J.jets z).time t x = a x * (J.jets z).hessian t x 1 1 + b x * (J.jets z).space t x 1 := by
  let W : ScalarOneWallExhaustion I isLower wall := ScalarOneWallExhaustion.ofInterior E R.ordConnected hWall hSide
  obtain ⟨d,hd,Rd,Dd⟩ := D.exists_dual_extension R
  have hbd : LipschitzOnWith L d I := lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => by
    rw [hd hx,hd hy]
    exact hb.dist_le_mul x hx y hy
  obtain ⟨Y⟩ := exists_oneWallLifetimeKernelFamily_of_bcPlus (E := W)
    (hB := hB) (hBa := hBa) (hind := hind) hNull Rd Dd L hbd hρ hNoise hWall hSide
  let G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind :=
    (exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind (fun N _ => hNull N) Rd.dual hc E).some
  obtain ⟨l,r,hl,hr,hI⟩ := scalar_open_interval_margin R.isOpen hc
  let u : I := ⟨c,hc⟩
  let v : I := ⟨r,hI ⟨(hl.trans hr).le,le_rfl⟩⟩
  exact exists_regularAbsorbing_oneWall_absorbedRealCDF_joint_backward_jets X Y G R Rd Dd hd hNull hc hk
    L hbd hρ hNoise q₀ u v hr hN

include R D hWall hSide hNull hc hk q₀ hN hb hρ hNoise in
/-- The literal source B scalar row, including its fixed rank shift and
terminal dual-speed factor, has genuine jointly continuous backward jets. -/
theorem exists_actualBEntry_joint_backward_jets_of_one_regular_absorbing (shift : ℝ) :
    let B (z : I) (t x : ℝ) := mhat z.val * (X.absorbedRealCDF t.toNNReal x z.val-shift)
    ∃ J : C12JointFamilyOn Dom B, ∀ z t x, (t,x) ∈ Dom →
      (J.jets z).time t x = a x * (J.jets z).hessian t x 1 1 + b x * (J.jets z).space t x 1 := by
  obtain ⟨JU,hU⟩ := X.exists_actualCDF_joint_backward_jets_of_one_regular_absorbing R D hWall hSide hNull hc hk
    L hb hρ hNoise q₀ hN
  have hm : ContinuousOn (fun w : (ℝ × ℝ) × I => mhat w.2.val) (Dom ×ˢ univ) :=
    (R.scaleDensity_continuousOn hc k).comp
      (continuous_subtype_val.comp continuous_snd).continuousOn (fun w _ => w.2.property)
  let J (z : I) := (JU.jets z).scalarAffine (mhat z.val) shift
  let K : C12JointFamilyOn Dom (fun z : I => fun t x =>
      mhat z.val * (X.absorbedRealCDF t.toNNReal x z.val-shift)) :=
    ⟨J,hm.mul (JU.value.sub continuousOn_const),hm.mul JU.time,hm.smul JU.space,hm.smul JU.hessian⟩
  exact ⟨K,fun z => (JU.jets z).scalarAffine_backward a b (hU z) _ _⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
