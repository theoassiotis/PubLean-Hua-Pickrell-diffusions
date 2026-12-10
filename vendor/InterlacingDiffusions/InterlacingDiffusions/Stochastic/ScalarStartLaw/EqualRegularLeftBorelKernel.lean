module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftSourceLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftBlockJointContinuity
public import InterlacingDiffusions.Kernel.DensityComposition

/-! The source absorbing-left determinant as an ambient Borel kernel. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1700000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- This half-closed carrier permits moving-wall contact while the lower
coordinates are distinct. -/
def absorbingLeftEqualLiveCarrier (n : ℕ) (I : Set ℝ) (wall : ℝ) :
    Set ((Fin n ⊕ Fin n) → ℝ) :=
  {w | equalInterlaces (fun i => w (.inl i)) (fun j => w (.inr j)) ∧
    StrictMono (fun j => w (.inr j)) ∧ ∀ i, w i ∈ insert wall I}

theorem measurableSet_absorbingLeftEqualLiveCarrier (n : ℕ) {I : Set ℝ}
    (hI : IsOpen I) (wall : ℝ) : MeasurableSet (absorbingLeftEqualLiveCarrier n I wall) := by
  let X (w : (Fin n ⊕ Fin n) → ℝ) (i : Fin n) := w (.inl i)
  let Y (w : (Fin n ⊕ Fin n) → ℝ) (i : Fin n) := w (.inr i)
  have hX : Continuous X := continuous_pi (fun i => continuous_apply (Sum.inl i : Fin n ⊕ Fin n))
  have hY : Continuous Y := continuous_pi (fun i => continuous_apply (Sum.inr i : Fin n ⊕ Fin n))
  have hInter := (isClosed_equalInterlacing n).measurableSet.preimage (hX.prodMk hY).measurable
  have hStrict := (isOpen_strictChamber n).measurableSet.preimage hY.measurable
  have hCoords : MeasurableSet (univ.pi fun _ : Fin n ⊕ Fin n => insert wall I) :=
    MeasurableSet.univ_pi (fun _ => hI.measurableSet.insert wall)
  have h := hInter.inter (hStrict.inter hCoords)
  convert h using 1
  ext w
  exact and_congr_right fun _ => and_congr_right fun _ => mem_univ_pi.symm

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
local notation "Live" => absorbingLeftEqualLiveCarrier (n+1) I wall
local notation "O" => rankedInteriorTerminal (equalFlowRankEquiv (n+1)) I

/-- Outside the source and terminal carriers the ambient density is zero. -/
def absorbingLeftEqualAmbientDensity (t : ℝ≥0) (w z : ι → ℝ) : ℝ≥0∞ :=
  (Live ×ˢ O).indicator (fun p => ENNReal.ofReal (q t p.1 p.2)) (w,z)

local notation "p" => absorbingLeftEqualAmbientDensity X Y G R R' D' hNull hc hk L hbd hρ hNoise u v (n := n)

include D hd q₀ huv in
theorem measurable_absorbingLeftEqualAmbientDensity (t : ℝ≥0) (ht : 0 < t)
    (hEnd : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
      scalarFellerUpperN a b I c k q₀.val = ⊤) :
    Measurable (Function.uncurry (p t)) := by
  let S := Live ×ˢ O
  have hS : MeasurableSet S := (measurableSet_absorbingLeftEqualLiveCarrier (n+1) R.isOpen wall).prod
    (isOpen_rankedInteriorTerminal (equalFlowRankEquiv (n+1)) R.isOpen).measurableSet
  have hOn : ContinuousOn (fun z : (ι → ℝ) × (ι → ℝ) => q t z.1 z.2) S := by
    apply (absorbingLeftEqualBlockMatrix_det_continuousOn_halfClosed_terminal X Y G R R' D D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd (NNReal.coe_pos.mpr ht)).mono
    exact fun z hz => ⟨mem_univ_pi.mpr hz.1.2.2,
      mem_univ_pi.mpr (rankedInteriorTerminal_mem_coordinates _ hz.2)⟩
  apply measurable_of_restrict_of_restrict_compl hS
  · have hEq : S.domRestrict (Function.uncurry (p t)) = fun z : S => ENNReal.ofReal (q t z.val.1 z.val.2) := by
      funext z
      exact indicator_of_mem (s := S) z.property (fun z : (ι → ℝ) × (ι → ℝ) => ENNReal.ofReal (q t z.1 z.2))
    rw [hEq]
    exact (continuousOn_iff_continuous_domRestrict.mp hOn).measurable.ennreal_ofReal
  · have hEq : Sᶜ.domRestrict (Function.uncurry (p t)) = fun _ => (0:ℝ≥0∞) := by
      funext z
      exact indicator_of_notMem (s := S) (show z.val ∉ S from z.property)
        (fun z : (ι → ℝ) × (ι → ℝ) => ENNReal.ofReal (q t z.1 z.2))
    rw [hEq]
    exact measurable_const

/-- An ambient Borel kernel for each positive remaining time. -/
def absorbingLeftEqualAmbientBlockKernel (t : ℝ≥0) : Kernel (ι → ℝ) (ι → ℝ) :=
  densityKernel (volume.restrict O) (p t)

local notation "K" => absorbingLeftEqualAmbientBlockKernel X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

include D hd q₀ huv in
/-- Every legal row of the Borel kernel is exactly the continued signed
determinant's positive density on the strict terminal chamber. -/
theorem absorbingLeftEqualAmbientBlockKernel_apply {t : ℝ≥0} (ht : 0 < t)
    (hEnd : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
      scalarFellerUpperN a b I c k q₀.val = ⊤) {w : ι → ℝ} (hw : w ∈ Live) :
    K t w = (volume.restrict O).withDensity (fun z => ENNReal.ofReal (q t w z)) := by
  unfold absorbingLeftEqualAmbientBlockKernel
  rw [densityKernel_apply _ (measurable_absorbingLeftEqualAmbientDensity X Y G R R' D D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv t ht hEnd)]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (isOpen_rankedInteriorTerminal
    (equalFlowRankEquiv (n+1)) R.isOpen).measurableSet] with z hz
  exact indicator_of_mem (s := Live ×ˢ O) ⟨hw,hz⟩
    (fun z : (ι → ℝ) × (ι → ℝ) => ENNReal.ofReal (q t z.1 z.2))


include D hd q₀ huv hYB hYBa hindY hXB hXBa hindX in
/-- Each Borel row is a subprobability. The signed source determinant
is nonnegative on every legal row of the terminal chamber. -/
theorem absorbingLeftEqualAmbientBlockKernel_subprobability [P.IsComplete]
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
    {t : ℝ≥0} (ht : 0 < t) (w : ι → ℝ) :
    K t w univ ≤ 1 ∧ (w ∈ Live → ∀ z ∈ O, 0 ≤ q t w z) := by
  classical
  have hEnd : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
    scalarFellerUpperN a b I c k q₀.val = ⊤ := Or.inl hSigma
  by_cases hw : w ∈ Live
  · obtain ⟨C,_,hLaw⟩ := exists_absorbingLeft_equal_sder_with_sourceBlock X Y G R R' D D' hd hNull
      hc hk L hbd hρ hNoise q₀ u v huv
      (hYB := hYB) (hYBa := hYBa) (hindY := hindY) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
      (x := fun i => w (.inl i)) (y := fun j => w (.inr j))
      hSigma Lb hb hNull' hPaths hcross hjoint hInd (fun i => hw.2.2 (.inl i))
      (fun j => hw.2.2 (.inr j)) hw.2.1 hw.1
    have hw' : Sum.elim (fun i : Fin (n+1) => w (.inl i)) (fun j => w (.inr j)) = w := by
      funext i
      cases i <;> rfl
    have h := hLaw t ht
    rw [hw'] at h
    refine ⟨?_,fun _ => h.1⟩
    rw [absorbingLeftEqualAmbientBlockKernel_apply X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
      q₀ u v huv ht hEnd hw,← h.2,StageSequence.killedLaw]
    rw [Measure.map_apply ((C.blockPath_adapted t).mono (ℱ'.le t)).measurable MeasurableSet.univ,
      preimage_univ]
    exact (Measure.restrict_le_self (μ := P) _).trans_eq (measure_univ : P univ = 1)
  · refine ⟨?_,fun hw' => (hw hw').elim⟩
    unfold absorbingLeftEqualAmbientBlockKernel
    rw [densityKernel_apply _ (measurable_absorbingLeftEqualAmbientDensity X Y G R R' D D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv t ht hEnd)]
    have hzero : p t w = 0 := by
      funext z
      exact indicator_of_notMem (fun hz => hw hz.1) _
    rw [hzero,withDensity_zero]
    exact zero_le_one


include D hd q₀ huv in
/-- Integrating a product supported inside a compact terminal box against
a legal Borel row recovers the actual signed block test. -/
theorem absorbingLeftEqualAmbientBlockKernel_integral_product
    {t : ℝ≥0} (ht : 0 < t)
    (hEnd : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
      scalarFellerUpperN a b I c k q₀.val = ⊤) {w : ι → ℝ} (hw : w ∈ Live)
    (hn : ∀ z ∈ O, 0 ≤ q t w z)
    {l r : ℝ} {lo hi : ι → ℝ} (hBox : Icc lo hi ⊆ O)
    (hBox' : Icc lo hi ⊆ univ.pi (fun _ : ι => Icc l r))
    (g : (ι → ℝ) → ℝ) (hg : ∀ z ∉ Icc lo hi, g z = 0) :
    (∫ z, g z ∂K t w) =
      absorbingLeftProductBlockTest X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
        (Measure.pi (fun _ : ι => volume.restrict (Icc l r)))
        (fun i j => flowRankShift equalFlowRank (.inl i) (.inr j)) g t w := by
  have heq := absorbingLeftEqualAmbientBlockKernel_apply X Y G R R' D D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv ht hEnd hw
  let B := Icc lo hi
  have hB : MeasurableSet B := measurableSet_Icc
  have hRestrict : (volume.restrict O).restrict B = (volume : Measure (ι → ℝ)).restrict B := by
    rw [Measure.restrict_restrict hB,inter_eq_left.mpr hBox]
  have hc := (absorbingLeftEqualBlockDensity_continuousOn_terminal X Y G R R' D D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd (NNReal.coe_pos.mpr ht) w hw.2.2).mono
      (fun z hz => mem_univ_pi.mpr (rankedInteriorTerminal_mem_coordinates _ (hBox hz)))
  have hm : AEMeasurable (fun z => ENNReal.ofReal (q t w z)) ((volume.restrict O).restrict B) := by
    rw [hRestrict]
    exact (hc.aemeasurable hB).ennreal_ofReal
  calc
    _ = ∫ z in B, g z ∂K t w := (setIntegral_eq_integral_of_forall_compl_eq_zero hg).symm
    _ = ∫ z in B, (ENNReal.ofReal (q t w z)).toReal • g z ∂volume.restrict O := by
      rw [heq]
      exact setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hm
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g hB
    _ = ∫ z in B, g z * q t w z := by
      change (∫ z, (ENNReal.ofReal (q t w z)).toReal • g z ∂(volume.restrict O).restrict B) = _
      rw [hRestrict]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hB] with z hz
      rw [ENNReal.toReal_ofReal (hn z (hBox hz)),smul_eq_mul,mul_comm]
    _ = _ := by
      unfold absorbingLeftProductBlockTest closedProductBlockTest
      change (∫ z in B, g z * q t w z) =
        ∫ z, g z * q t w z ∂Measure.pi (fun _ : ι => volume.restrict (Icc l r))
      rw [← Measure.restrict_pi_pi,← volume_pi]
      symm
      calc
        _ = ∫ z in B, g z * q t w z ∂volume.restrict (univ.pi fun _ : ι => Icc l r) :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => mul_eq_zero_of_left (hg z hz) _)).symm
        _ = _ := by rw [Measure.restrict_restrict hB,inter_eq_left.mpr hBox']

end InterlacingDiffusions.Stochastic.ScalarStartLaw
