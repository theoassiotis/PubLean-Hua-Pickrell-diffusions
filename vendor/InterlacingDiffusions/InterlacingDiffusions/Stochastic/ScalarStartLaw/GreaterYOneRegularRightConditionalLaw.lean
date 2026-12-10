module

public import InterlacingDiffusions.Stochastic.GreaterYOneRegularRightStageLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightKernelIdentification

/-! The signed terminal product identities give the actual conditional
killed transition of the constructed absorbing-right greater-Y process. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Set Matrix Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open GreaterYOneRegularRightStage

section Stage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {I : Set ℝ} {wall : ℝ}
  {y : Fin (n+1) → ℝ} {LRow : LowerRow ℱ n I wall (fun _ => y)}
  {E : ScalarOneWallExhaustion I false wall} {x : Fin n → ℝ}
  {a b : ℝ → ℝ} {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (C : StageConstruction (a := a) (b := b) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) LRow E x)

/-- Strict lower survival and the genuine moving-wall equations place
every live observation in the physical Borel carrier, allowing contacts. -/
theorem state_mem_absorbingRight_live :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < LRow.collisionTime ω →
      C.state t ω ∈ greaterYOneRegularRightLiveState n I wall := by
  have hy : StrictMono y := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact sub_pos.mp ((mul_pos (by norm_num : (0 : ℝ) < 2) (C.delta_pos 0)).trans_le (C.gap 0 i))
  filter_upwards [C.interlaces_before_collision,C.eventually_observe_live] with ω hInter hStage t hLive
  have hOrd : StrictMono (LRow.path t ω) :=
    strictMono_of_no_collision (fun r => LRow.path r ω) (LRow.continuous ω)
      ((LRow.initial ω).symm ▸ hy) t (fun r hr => by
        by_contra hbad
        exact ((LRow.lt_collisionTime_iff ω t).mp hLive) ⟨r,hr,hbad⟩)
  refine ⟨hInter t hLive,hOrd,?_⟩
  obtain ⟨j,hj⟩ := (hStage t hLive).exists
  intro i
  cases i with
  | inl i =>
    change path LRow E C.delta x C.prefixes t ω i ∈ insert wall I
    rw [← (hj.2.1 i).1]
    exact E.chart_subset_state j ((C.prefixes j).domain i ω t)
  | inr i => exact LRow.domain ω t i

end Stage

section Conditional

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B₀ t sample-B₀ s sample) inferInstance) (ℱ₀ s) P₀}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (Y : OneWallLifetimeKernelFamily a d W hB₀ ℱ₀ hBa₀ hind₀)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall) (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull₀ : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerLowerN a b I c k q₀.val = ⊤)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ}
  {y : Fin (n+1) → ℝ} {LRow : LowerRow ℱ n I wall (fun _ => y)}
  {E' : ScalarOneWallExhaustion I false wall} {x : Fin n → ℝ}
  {XB : Fin n → ℝ≥0 → Ω → ℝ} {hXB : ∀ i, IsBrownianReal (XB i) P}
  {hXBa : ∀ i, StronglyAdapted ℱ (XB i)}
  {hindX : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => XB i t ω-XB i s ω) inferInstance) (ℱ s) P}
  (C : StageConstruction (a := a) (b := b) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX) LRow E' x)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)

local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "Live" => greaterYOneRegularRightLiveState n I wall
local notation "O" => rankedInteriorTerminal (greaterYFlowRankEquiv n) I
local notation "raw" => absorbingRightBlockDensity X Y G R R' D' hNull₀ hc hk
  L hbd hρ hNoise u v (greaterYRankStep n)
local notation "K" => actualGreaterYOneRegularRightAmbientBlockKernel (n := n) X Y G R R' D' hNull₀ hc hk
  L hbd hρ hNoise u v
local notation "prodTest" => fun (f : Idx → ℝ → ℝ) (z : Idx → ℝ) => ∏ i, f i (z i)

include D hd q₀ huv hEnd hNull in
/-- The actual fixed-start killed law at positive elapsed time follows
from the separated product identity on the original Brownian basis. -/
theorem absorbingRight_killedLaw_eq_sourceBlock_of_products
    {t : ℝ≥0} (ht : 0 < t) (hInitial : Sum.elim x y ∈ Live)
    (hStrict : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < LRow.collisionTime ω → C.state t ω ∈ O)
    (hTest : ∀ lo hi : Idx → ℝ, (∀ i, lo i < hi i) → Icc lo hi ⊆ O →
      ∀ f : Idx → ℝ → ℝ, (∀ i, ContDiff ℝ 2 (f i)) →
        (∀ i, tsupport (f i) ⊆ Icc (lo i) (hi i)) →
        (∫ ω, C.killedTest (fun _ => prodTest f) t ω ∂P) =
          ∫ z in Icc lo hi, prodTest f z * raw t (Sum.elim x y) z) :
    C.killedLawOn univ t = K t (Sum.elim x y) := by
  let Alive : Set Ω := {ω | (t : WithTop ℝ≥0) < LRow.collisionTime ω}
  have hAlive : MeasurableSet Alive := ℱ.le t _ (StageConstruction.measurableSet_survives (G := LRow) hNull t)
  have hSupport : ∀ᵐ z ∂(C.killedLawOn univ t), z ∈ O := by
    rw [StageConstruction.killedLawOn,Measure.restrict_univ]
    apply (ae_map_iff ((C.state_adapted t).mono (ℱ.le t)).measurable.aemeasurable
      (isOpen_rankedInteriorTerminal (greaterYFlowRankEquiv n) R.isOpen).measurableSet).mpr
    exact (ae_restrict_iff' hAlive).mpr hStrict
  apply measure_eq_absorbingRight_ambientBlockKernel_of_products X Y G R R' D D' hd hNull₀ hc hk
    L hbd hρ hNoise q₀ u v huv hEnd ht hInitial (C.killedLawOn univ t) hSupport
  intro lo hi hlt hBox f hf hfS
  have hg : Continuous (prodTest f) := continuous_finsetProd _ fun i _ => (hf i).continuous.comp (continuous_apply i)
  rw [C.integral_killedLawOn hNull univ t (prodTest f) hg.stronglyMeasurable,Measure.restrict_univ]
  exact hTest lo hi hlt hBox f hf hfS

include D hd q₀ huv hEnd hNull in
/-- The same fixed-start kernel at elapsed time `t-s` gives the killed
conditional law on every earlier-filtration event with a checked
terminal product-test identity. -/
theorem absorbingRight_killedLawOn_eq_bind_of_products
    {s t : ℝ≥0} (hst : s < t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A)
    (hBound : ∀ w ∈ Live, K (t-s) w univ ≤ 1)
    (hStrict : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < LRow.collisionTime ω → C.state t ω ∈ O)
    (hTest : ∀ lo hi : Idx → ℝ, (∀ i, lo i < hi i) → Icc lo hi ⊆ O →
      ∀ f : Idx → ℝ → ℝ, (∀ i, ContDiff ℝ 2 (f i)) →
        (∀ i, tsupport (f i) ⊆ Icc (lo i) (hi i)) →
        (∫ ω in A, C.killedTest (fun _ => prodTest f) t ω ∂P) =
          ∫ ω in A, C.killedTest (fun _ w => ∫ z in Icc lo hi, prodTest f z * raw (t-s : ℝ≥0) w z) s ω ∂P) :
    C.killedLawOn A t = (C.killedLawOn A s).bind (K (t-s)) := by
  let Alive (v : ℝ≥0) : Set Ω := {ω | (v : WithTop ℝ≥0) < LRow.collisionTime ω}
  have hAlive (v : ℝ≥0) : MeasurableSet (Alive v) := ℱ.le v _
    (StageConstruction.measurableSet_survives (G := LRow) hNull v)
  have hmA : MeasurableSet A := ℱ.le s _ hA
  have hZ (v : ℝ≥0) : Measurable (C.state v) := ((C.state_adapted v).mono (ℱ.le v)).measurable
  have hLive : ∀ᵐ ω ∂P.restrict (A ∩ Alive s), C.state s ω ∈ Live :=
    (ae_restrict_iff' (hmA.inter (hAlive s))).mpr
      ((state_mem_absorbingRight_live C).mono fun _ h hω => h s hω.2)
  have hSupp : ∀ᵐ ω ∂P.restrict (A ∩ Alive t), C.state t ω ∈ O :=
    (ae_restrict_iff' (hmA.inter (hAlive t))).mpr (hStrict.mono fun _ h hω => h hω.2)
  have hLaw (v : ℝ≥0) : C.killedLawOn A v = (P.restrict (A ∩ Alive v)).map (C.state v) := by
    rw [StageConstruction.killedLawOn,Measure.restrict_restrict (hAlive v),inter_comm]
  have hEvent (v : ℝ≥0) (g : (Idx → ℝ) → ℝ) :
      (∫ ω in A ∩ Alive v, g (C.state v ω) ∂P) =
        ∫ ω in A, C.killedTest (fun _ => g) v ω ∂P := by
    have hEq : (Alive v).indicator (fun ω => g (C.state v ω)) = C.killedTest (fun _ => g) v := by
      funext ω
      simp only [Set.indicator_apply,Alive,mem_ofPred_eq,StageConstruction.killedTest]
    rw [← hEq,integral_indicator (hAlive v),Measure.restrict_restrict (hAlive v),inter_comm]
  rw [hLaw t,hLaw s]
  apply measure_map_restrict_eq_absorbingRight_ambientBlockKernel_bind_of_products X Y G R R' D D' hd
    hNull₀ hc hk L hbd hρ hNoise q₀ u v huv hEnd P (C.state s) (C.state t) (hZ s) (hZ t)
    (A ∩ Alive s) (A ∩ Alive t) (tsub_pos_of_lt hst) hLive hSupp hBound
  intro lo hi hlt hBox f hf hfS
  rw [hEvent t (prodTest f),hEvent s (fun w => ∫ z in Icc lo hi, prodTest f z * raw (t-s : ℝ≥0) w z)]
  exact hTest lo hi hlt hBox f hf hfS

end Conditional

end InterlacingDiffusions.Stochastic.ScalarStartLaw
