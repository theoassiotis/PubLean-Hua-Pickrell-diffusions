module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedSourceLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedWeightedProjectionMeasure
public import InterlacingDiffusions.Kernel.DensityComposition

/-! The finite mixed source determinant as an ambient Borel kernel. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 2400000

open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualFiniteMixedStage
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage.CompactStage
  (stageBrownian stageBrownian_isBrownian stageBrownian_adapted stageBrownian_increment)

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw

/-- The physical mixed carrier permits moving-wall contact while the lower
coordinates are distinct. -/
def finiteMixedEqualLiveCarrier (n : ℕ) (l u : ℝ) :
    Set ((Fin n ⊕ Fin n) → ℝ) :=
  {w | equalInterlaces (fun i => w (.inl i)) (fun j => w (.inr j)) ∧
    StrictMono (fun j => w (.inr j)) ∧ ∀ i, w i ∈ Sum.elim (fun _ : Fin n => Icc l u) (fun _ : Fin n => Ico l u) i}

theorem measurableSet_finiteMixedEqualLiveCarrier (n : ℕ) (l u : ℝ) :
    MeasurableSet (finiteMixedEqualLiveCarrier n l u) := by
  let X (w : (Fin n ⊕ Fin n) → ℝ) (i : Fin n) := w (.inl i)
  let Y (w : (Fin n ⊕ Fin n) → ℝ) (i : Fin n) := w (.inr i)
  have hX : Continuous X := continuous_pi (fun i => continuous_apply (Sum.inl i : Fin n ⊕ Fin n))
  have hY : Continuous Y := continuous_pi (fun i => continuous_apply (Sum.inr i : Fin n ⊕ Fin n))
  have hInter := (isClosed_equalInterlacing n).measurableSet.preimage (hX.prodMk hY).measurable
  have hStrict := (isOpen_strictChamber n).measurableSet.preimage hY.measurable
  have hCoords : MeasurableSet (univ.pi (Sum.elim (fun _ : Fin n => Icc l u) (fun _ : Fin n => Ico l u))) :=
    MeasurableSet.univ_pi (fun i => by cases i <;> [exact measurableSet_Icc; exact measurableSet_Ico])
  have h := hInter.inter (hStrict.inter hCoords)
  convert h using 1
  ext w
  exact and_congr_right fun _ => and_congr_right fun _ => mem_univ_pi.symm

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

local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "q" => finiteMixedEqualBlockDensity (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "Live" => finiteMixedEqualLiveCarrier (n+1) l u
local notation "O" => rankedInteriorTerminal (equalFlowRankEquiv (n+1)) I

/-- Outside the source and terminal carriers the ambient density is zero. -/
def finiteMixedEqualAmbientDensity (t : ℝ≥0) (w z : ι → ℝ) : ℝ≥0∞ :=
  (Live ×ˢ O).indicator (fun p => ENNReal.ofReal (q t p.1 p.2)) (w,z)

local notation "p" => finiteMixedEqualAmbientDensity X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ (n := n)

theorem measurable_finiteMixedEqualAmbientDensity (t : ℝ≥0) (ht : 0 < t) :
    Measurable (Function.uncurry (p t)) := by
  let S := Live ×ˢ O
  have hS : MeasurableSet S := (measurableSet_finiteMixedEqualLiveCarrier (n+1) l u).prod
    (isOpen_rankedInteriorTerminal (equalFlowRankEquiv (n+1)) R.isOpen).measurableSet
  have hOn : ContinuousOn (fun z : (ι → ℝ) × (ι → ℝ) => q t z.1 z.2) S := by
    apply (finiteMixedEqualBlockDensity_continuousOn_start_terminal
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ (NNReal.coe_pos.mpr ht)).mono
    intro z hz
    refine ⟨mem_univ_pi.mpr ?_,mem_univ_pi.mpr (rankedInteriorTerminal_mem_coordinates _ hz.2)⟩
    intro i
    cases i with
    | inl i => exact hz.1.2.2 (.inl i)
    | inr i => exact Ico_subset_Icc_self (hz.1.2.2 (.inr i))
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
def finiteMixedEqualAmbientBlockKernel (t : ℝ≥0) : Kernel (ι → ℝ) (ι → ℝ) :=
  densityKernel (volume.restrict O) (p t)

local notation "K" => finiteMixedEqualAmbientBlockKernel X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀

/-- Every legal row of the Borel kernel is exactly the continued signed
determinant's positive density on the strict terminal chamber. -/
theorem finiteMixedEqualAmbientBlockKernel_apply {t : ℝ≥0} (ht : 0 < t) {w : ι → ℝ} (hw : w ∈ Live) :
    K t w = (volume.restrict O).withDensity (fun z => ENNReal.ofReal (q t w z)) := by
  unfold finiteMixedEqualAmbientBlockKernel
  rw [densityKernel_apply _ (measurable_finiteMixedEqualAmbientDensity X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ t ht)]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (isOpen_rankedInteriorTerminal
    (equalFlowRankEquiv (n+1)) R.isOpen).measurableSet] with z hz
  exact indicator_of_mem (s := Live ×ˢ O) ⟨hw,hz⟩
    (fun z : (ι → ℝ) × (ι → ℝ) => ENNReal.ofReal (q t z.1 z.2))


include F hYB hYBa hindY hXB hXBa hindX in
/-- Each Borel row is a subprobability. The signed source determinant
is nonnegative on every legal row of the terminal chamber. -/
theorem finiteMixedEqualAmbientBlockKernel_subprobability [P.IsComplete]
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
  by_cases hw : w ∈ Live
  · obtain ⟨C,_,_,_,hLaw⟩ := F.exists_finiteMixed_equal_sder_with_sourceBlock
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
      (hYB := hYB) (hYBa := hYBa) (hindY := hindY) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
      (x := fun i => w (.inl i)) (y := fun j => w (.inr j))
      hNull' hPaths hcross hjoint hInd (fun i => hw.2.2 (.inl i))
      (fun j => hw.2.2 (.inr j)) hw.2.1 hw.1
    have hw' : Sum.elim (fun i : Fin (n+1) => w (.inl i)) (fun j => w (.inr j)) = w := by
      funext i
      cases i <;> rfl
    have h := hLaw t ht
    rw [hw'] at h
    refine ⟨?_,fun _ => h.1⟩
    rw [finiteMixedEqualAmbientBlockKernel_apply X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ ht hw,← h.2,StageSequence.killedLaw]
    rw [Measure.map_apply ((C.blockPath_adapted t).mono (ℱ'.le t)).measurable MeasurableSet.univ,
      preimage_univ]
    exact (Measure.restrict_le_self (μ := P) _).trans_eq (measure_univ : P univ = 1)
  · refine ⟨?_,fun hw' => (hw hw').elim⟩
    unfold finiteMixedEqualAmbientBlockKernel
    rw [densityKernel_apply _ (measurable_finiteMixedEqualAmbientDensity X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ t ht)]
    have hzero : p t w = 0 := by
      funext z
      exact indicator_of_notMem (fun hz => hw hz.1) _
    rw [hzero,withDensity_zero]
    exact zero_le_one


/-- Integrating a product supported inside a compact terminal box against
a legal Borel row recovers the actual signed block test. -/
theorem finiteMixedEqualAmbientBlockKernel_integral_product
    {t : ℝ≥0} (ht : 0 < t) {w : ι → ℝ} (hw : w ∈ Live)
    (hn : ∀ z ∈ O, 0 ≤ q t w z)
    {r s : ℝ} {lo hi : ι → ℝ} (hBox : Icc lo hi ⊆ O)
    (hBox' : Icc lo hi ⊆ univ.pi (fun _ : ι => Icc r s))
    (g : (ι → ℝ) → ℝ) (hg : ∀ z ∉ Icc lo hi, g z = 0) :
    (∫ z, g z ∂K t w) =
      finiteMixedProductBlockTest X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
        (Measure.pi (fun _ : ι => volume.restrict (Icc r s)))
        (fun i j => flowRankShift equalFlowRank (.inl i) (.inr j)) g t w := by
  have heq := finiteMixedEqualAmbientBlockKernel_apply X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ ht hw
  let B := Icc lo hi
  have hB : MeasurableSet B := measurableSet_Icc
  have hRestrict : (volume.restrict O).restrict B = (volume : Measure (ι → ℝ)).restrict B := by
    rw [Measure.restrict_restrict hB,inter_eq_left.mpr hBox]
  have hStart : ∀ i, w i ∈ J := by
    intro i
    cases i with
    | inl i => exact hw.2.2 (.inl i)
    | inr i => exact Ico_subset_Icc_self (hw.2.2 (.inr i))
  have hc := (finiteMixedEqualBlockDensity_continuousOn_terminal
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ (NNReal.coe_pos.mpr ht) w hStart).mono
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
      unfold finiteMixedProductBlockTest
      change (∫ z in B, g z * q t w z) =
        ∫ z, g z * q t w z ∂Measure.pi (fun _ : ι => volume.restrict (Icc r s))
      rw [← Measure.restrict_pi_pi,← volume_pi]
      symm
      calc
        _ = ∫ z in B, g z * q t w z ∂volume.restrict (univ.pi fun _ : ι => Icc r s) :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => mul_eq_zero_of_left (hg z hz) _)).symm
        _ = _ := by rw [Measure.restrict_restrict hB,inter_eq_left.mpr hBox']

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
