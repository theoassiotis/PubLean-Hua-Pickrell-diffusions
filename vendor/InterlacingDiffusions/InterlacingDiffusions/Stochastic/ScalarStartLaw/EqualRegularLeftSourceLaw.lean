module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftKilledLawBoxes
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftSourceStage

/-! Construct the original absorbing-left equal-size SDER on the given
Brownian basis and identify its killed source determinant. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B : ℝ≥0 → Ω₀ → ℝ} {hB : IsBrownianReal B P₀} {ℱ : Filtration ℝ≥0 mΩ₀}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P₀}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I true wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)

local notation "Q₀" => absorbingLeftProductBlockTest X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {ℱ' : Filtration ℝ≥0 mΩ}
  {YB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hYB : ∀ i, IsBrownianReal (YB i) P}
  {hYBa : ∀ i, StronglyAdapted ℱ' (YB i)}
  {hindY : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => YB i t sample-YB i s sample) inferInstance) (ℱ' s) P}
  {XB : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ' (XB i)}
  {hindX : ∀ (i : Fin (n+1)) (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => XB i t sample-XB i s sample) inferInstance) (ℱ' s) P}
  {x y : Fin (n+1) → ℝ}

local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "q" => absorbingLeftEqualBlockDensity X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

include D hd q₀ huv in
/-- The absorbing-left, opposite nonarrival branch of Proposition 5.7.
The constructed process keeps the original Brownian drivers and
predeath regulators from the glued source stage. -/
theorem exists_absorbingLeft_equal_sder_with_sourceBlock
    [P.IsComplete]
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hNull' : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ' 0] N)
    (hPaths : iIndepFun (fun i ω t => YB i t ω) P)
    (hcross : ∀ i j : ι, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => (Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω)
        (fun ω => (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω) P)
    (hjoint : ∀ i j : ι, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω =>
        ((Sum.elim XB YB i) t ω-(Sum.elim XB YB i) s ω,
          (Sum.elim XB YB j) t ω-(Sum.elim XB YB j) s ω)) inferInstance) (ℱ' s) P)
    (hInd : ∀ i j, IndepFun (fun ω s => XB i s ω) (fun ω s => YB j s ω) P)
    (hx : ∀ i, x i ∈ insert wall I) (hy : ∀ i, y i ∈ insert wall I)
    (hyRank : StrictMono y) (hxy : equalInterlaces x y) :
    ∃ C : StageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ')
      (hYBa := hYBa) (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
      (fun z => Real.sqrt (2*a z)) b d I wall c x y,
      C.Glued ∧ ∀ t : ℝ≥0, 0 < t →
        let O := rankedInteriorTerminal (equalFlowRankEquiv (n+1)) I
        (∀ z ∈ O, 0 ≤ q t (Sum.elim x y) z) ∧
          C.killedLaw t = (volume.restrict O).withDensity
            (fun z => ENNReal.ofReal (q t (Sum.elim x y) z)) := by
  have hWall : wall ∈ closure I :=
    OneWallLifetimeKernelFamily.physicalWall_mem_closure (W := W)
  have hSide (z : ℝ) (hz : z ∈ I) : wall < z :=
    W.strict_side_of_mem R.ordConnected D.endpoint_outside hz
  obtain ⟨C⟩ := exists_stageSequence_of_bcPlus
    (P := P) (YB := YB) (hYB := hYB) (hYBa := hYBa) (hindY := hindY)
    (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    R R' D D' hc hWall hSide Lb L hb hbd hρ hNoise hNull' hPaths hx hy hyRank hxy
  let A : C.Glued := C.glued_of_bcPlus R D hc hk q₀.property hSigma Lb hb hρ hNoise
  obtain ⟨U⟩ := exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind
    (fun N _ hN => hNull N hN) R' hc E
  exact ⟨C,A,fun t ht => absorbingLeft_equal_killedLaw_eq_sourceBlock X Y G R R' D D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv C A U hSigma hcross hjoint hInd ht⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
