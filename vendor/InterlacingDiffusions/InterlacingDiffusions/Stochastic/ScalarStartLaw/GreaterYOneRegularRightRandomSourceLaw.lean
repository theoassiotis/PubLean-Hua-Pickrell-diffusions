module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageRandomProducts
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightLowerRandomContact
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightKernelIdentification
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightKernelProjection

/-! Exact eventwise source kernel laws for the actual compact random
initial right-regular stages, without uniform initial separation. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1500000

open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily GreaterYOneRegularRightStage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall) (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerLowerN a b I c k q₀.val = ⊤)

variable {Ξ : Type*} {mΞ : MeasurableSpace Ξ} {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {n : ℕ} (A : (Fin n ⊕ Fin (n+1)) → ℝ≥0 → Ξ → ℝ)
  (hA : ∀ i, IsBrownianReal (A i) Q) (ℱA : Filtration ℝ≥0 mΞ)
  (hAa : ∀ i, StronglyAdapted ℱA (A i))
  (hindA : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => A i t ω-A i s ω) inferInstance) (ℱA s) Q)
  {x : Fin n → ℝ} {y : Ξ → Fin (n+1) → ℝ}
  (C : RandomSourceConstruction A hA ℱA hAa hindA a b d I wall x y)
  (hSide : ∀ z ∈ I, z < wall)
  (hCross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    IndepFun (fun ω => A i t ω-A i s ω) (fun ω => A j t ω-A j s ω) Q)
  (hJoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => (A i t ω-A i s ω,A j t ω-A j s ω)) inferInstance) (ℱA s) Q)


variable (hNullA : ∀ N : Set Ξ, Q N=0 → MeasurableSet[ℱA 0] N)
  (hInd : ∀ i j, IndepFun (fun ω t => A (.inl i) t ω) (fun ω t => A (.inr j) t ω) Q)

local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "Live" => greaterYOneRegularRightLiveState n I wall
local notation "O" => rankedInteriorTerminal (greaterYFlowRankEquiv n) I
local notation "raw" => absorbingRightBlockDensity X Y G R R' D' hNull hc hk L hbd hρ hNoise u v (greaterYRankStep n)
local notation "K" => actualGreaterYOneRegularRightAmbientBlockKernel (n := n) X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "prodTest" => fun (f : Idx → ℝ → ℝ) (z : Idx → ℝ) => ∏ i, f i (z i)

include D hd q₀ huv hEnd hNullA hSide hCross hJoint hInd in
/-- The actual compact random-start source restarts through the literal
ambient block kernel on every earlier-filtration event. The only killing
is the genuine first autonomous lower collision. -/
theorem absorbingRight_random_source_killedLawOn_eq_bind
    {s t : ℝ≥0} (hst : s < t) (S : Set Ξ) (hS : MeasurableSet[ℱA s] S) :
    C.upper.killedLawOn S t = (C.upper.killedLawOn S s).bind (K (t-s)) := by
  let Alive (v : ℝ≥0) : Set Ξ := {ω | (v : WithTop ℝ≥0) < C.lowerRow.collisionTime ω}
  have hAlive (v : ℝ≥0) : MeasurableSet (Alive v) := ℱA.le v _
    (RandomStageConstruction.measurableSet_survives (G := C.lowerRow) hNullA v)
  have hmS : MeasurableSet S := ℱA.le s _ hS
  have hZ (v : ℝ≥0) : Measurable (C.upper.state v) := ((C.upper.state_adapted v).mono (ℱA.le v)).measurable
  have hLive : ∀ᵐ ω ∂Q.restrict (S ∩ Alive s), C.upper.state s ω ∈ Live := by
    apply (ae_restrict_iff' (hmS.inter (hAlive s))).mpr
    filter_upwards [C.upper.state_physical_and_interlaces_before_collision] with ω h hω
    have hh := h s hω.2
    exact ⟨hh.2.1,hh.2.2,hh.1⟩
  have hSupp : ∀ᵐ ω ∂Q.restrict (S ∩ Alive t), C.upper.state t ω ∈ O :=
    (ae_restrict_iff' (hmS.inter (hAlive t))).mpr
      ((C.ae_live_rankedInterior R D R' D' hSide hInd (zero_le.trans_lt hst)).mono fun _ h hω => h hω.2)
  have hLaw (v : ℝ≥0) : C.upper.killedLawOn S v = (Q.restrict (S ∩ Alive v)).map (C.upper.state v) := by
    rw [RandomStageConstruction.killedLawOn,Measure.restrict_restrict (hAlive v),inter_comm]
  have hEvent (v : ℝ≥0) (g : (Idx → ℝ) → ℝ) :
      (∫ ω in S ∩ Alive v, g (C.upper.state v ω) ∂Q) =
        ∫ ω in S, C.upper.killedTest (fun _ => g) v ω ∂Q := by
    have hEq : (Alive v).indicator (fun ω => g (C.upper.state v ω)) = C.upper.killedTest (fun _ => g) v := by
      funext ω
      simp only [Set.indicator_apply,Alive,mem_ofPred_eq,RandomStageConstruction.killedTest]
    rw [← hEq,integral_indicator (hAlive v),Measure.restrict_restrict (hAlive v),inter_comm]
  rw [hLaw t,hLaw s]
  apply measure_map_restrict_eq_absorbingRight_ambientBlockKernel_bind_of_products X Y G R R' D D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd Q (C.upper.state s) (C.upper.state t) (hZ s) (hZ t)
    (S ∩ Alive s) (S ∩ Alive t) (tsub_pos_of_lt hst) hLive hSupp
    (fun _ hw => actualGreaterYOneRegularRightAmbientBlockKernel_mass_le_one X Y G R R' D D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd (tsub_pos_of_lt hst) hw)
  intro lo hi hlt hBox f hf hfS
  rw [hEvent t (prodTest f),hEvent s (fun w => ∫ z in Icc lo hi, prodTest f z * raw (t-s : ℝ≥0) w z)]
  exact (absorbingRight_random_conditional_product_terminal X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd A hA ℱA hAa hindA C hSide hCross hJoint lo hi hlt hBox f hf hfS hst S hS).2.2

end InterlacingDiffusions.Stochastic.ScalarStartLaw
