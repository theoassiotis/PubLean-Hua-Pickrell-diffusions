module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftBorelKernel
public import InterlacingDiffusions.Kernel.ConditionalProductMeasure

/-! Conditional Borel transition law of the actual absorbing-left
equal-size SDER at its literal lower killing time. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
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
  (C : StageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ') (hYBa := hYBa)
    (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    (fun z => Real.sqrt (2*a z)) b d I wall c x y)


local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "S" => C.stages
local notation "κ" => (fun j => (S j).cutoff)
local notation "τ" => C.jointLifetime



local notation "q" => absorbingLeftEqualBlockDensity X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "K" => absorbingLeftEqualAmbientBlockKernel (n := n) X Y G R R' D' hNull hc hk
  L hbd hρ hNoise u v
local notation "O" => rankedInteriorTerminal (equalFlowRankEquiv (n+1)) I
local notation "Live" => absorbingLeftEqualLiveCarrier (n+1) I wall

include D hd q₀ huv in
/-- On every event of the original earlier filtration the surviving
two-level observation has the literal Borel block transition. -/
theorem absorbingLeft_equal_killedEventLaw_eq_bind [P.IsComplete]
    (Glued : StageSequence.Glued C)
    (U : LifetimeScalarKernelFamily a d E hB ℱ hBa hind)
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
    (s t : ℝ≥0) (hst : s < t) (A₀ : Set Ω) (hA₀ : MeasurableSet[ℱ' s] A₀) :
    let LiveAt (r : ℝ≥0) := {ω : Ω | (r : WithTop ℝ≥0) < τ ω}
    let μ (r : ℝ≥0) := (P.restrict (A₀ ∩ LiveAt r)).map (C.blockPath r)
    μ t = (μ s).bind (K (t-s)) := by
  classical
  let LiveAt (r : ℝ≥0) := {ω : Ω | (r : WithTop ℝ≥0) < τ ω}
  let μ (r : ℝ≥0) := (P.restrict (A₀ ∩ LiveAt r)).map (C.blockPath r)
  let Δ := t-s
  have hΔ : 0 < Δ := tsub_pos_of_lt hst
  have hΔ' : (Δ : ℝ) = (t:ℝ)-s := NNReal.coe_sub hst.le
  have hEnd : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
    scalarFellerUpperN a b I c k q₀.val = ⊤ := Or.inl hSigma
  have hT₀ : 0 < t := (show 0 ≤ s from bot_le).trans_lt hst
  have hO : IsOpen O := isOpen_rankedInteriorTerminal (equalFlowRankEquiv (n+1)) R.isOpen
  have hZ (r : ℝ≥0) : Measurable (C.blockPath r) :=
    ((C.blockPath_adapted r).mono (ℱ'.le r)).measurable
  have hLiveMeas (r : ℝ≥0) : MeasurableSet (LiveAt r) := by
    rw [show LiveAt r = {ω | τ ω ≤ (r:WithTop ℝ≥0)}ᶜ by ext ω; simp [LiveAt]]
    exact (ℱ'.le r _ (C.jointLifetime_isStoppingTime r)).compl
  have hStep (w : ι → ℝ) :=
    absorbingLeftEqualAmbientBlockKernel_subprobability X Y G R R' D D' hd hNull hc hk L hbd
      hρ hNoise q₀ u v huv (hYB := hYB) (hYBa := hYBa) (hindY := hindY)
      (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
      hSigma Lb hb hNull' hPaths hcross hjoint hInd hΔ w
  let _ : IsFiniteKernel (K Δ) := ⟨⟨1,ENNReal.one_lt_top,fun w => (hStep w).1⟩⟩
  have hSupp : ∀ᵐ ω ∂P.restrict (A₀ ∩ LiveAt t), C.blockPath t ω ∈ O := by
    have hA : MeasurableSet (A₀ ∩ LiveAt t) := (ℱ'.le s _ hA₀).inter (hLiveMeas t)
    apply (ae_restrict_iff' hA).mpr
    filter_upwards [Glued.fixedTime_blockPath_rank_interior (C := C) R D R' D' hInd hT₀] with ω hω h
    exact hω h.2
  have hRow (w : ι → ℝ) : K Δ w Oᶜ = 0 := by
    unfold absorbingLeftEqualAmbientBlockKernel
    rw [densityKernel_apply _ (measurable_absorbingLeftEqualAmbientDensity X Y G R R' D D' hd
      hNull hc hk L hbd hρ hNoise q₀ u v huv (n := n) Δ hΔ hEnd),
      withDensity_apply _ hO.measurableSet.compl,Measure.restrict_restrict hO.measurableSet.compl,
      compl_inter_self,Measure.restrict_empty,lintegral_zero_measure]
  change μ t = (K Δ ∘ₖ Kernel.const Unit (μ s)) ()
  apply measure_map_restrict_eq_kernelComp_of_smooth_products P (C.blockPath s) (C.blockPath t)
    (hZ s) (hZ t) (A₀ ∩ LiveAt s) (A₀ ∩ LiveAt t) (μ s) rfl (K Δ) hO hSupp hRow
  intro lo hi hlt hBox f hf hfS
  obtain ⟨hOrd,l,r,hlr,hJ,hLr⟩ := rankedInteriorTerminal_box_geometry
    (equalFlowRankEquiv (n+1)) R.isOpen R.ordConnected (fun i => (hlt i).le) hBox
  let f' (i : ι) := deriv (f i)
  let g (z : ι → ℝ) := ∏ i, f i (z i)
  have hVan (i : ι) (z : ℝ) (hz : z ∉ Icc (lo i) (hi i)) : f i z = 0 ∧ f' i z = 0 := by
    constructor
    · by_contra h
      exact hz (hfS i (subset_tsupport _ h))
    · by_contra h
      exact hz (hfS i (tsupport_deriv_subset (subset_tsupport _ h)))
  have hzero (z : ι → ℝ) (hz : z ∉ Icc lo hi) : g z = 0 := by
    obtain ⟨i,hi'⟩ : ∃ i, z i ∉ Icc (lo i) (hi i) := by
      by_contra! h
      exact hz ⟨fun i => (h i).1,fun i => (h i).2⟩
    exact Finset.prod_eq_zero (f := fun j => f j (z j)) (Finset.mem_univ i) (hVan i _ hi').1
  have hBox' : Icc lo hi ⊆ univ.pi (fun _ : ι => Icc l r) := by
    intro z hz
    exact mem_univ_pi.mpr fun i => Ioo_subset_Icc_self (hLr i ⟨hz.1 i,hz.2 i⟩)
  have h := (absorbingLeft_equal_productBlock_conditional_terminal_eq X Y G R R' D D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv C Glued U hSigma hcross hjoint hlr hJ f f'
    (fun i => (hf i).continuous)
    (fun i z _ => ((hf i).differentiable (by norm_num) z).hasDerivAt)
    (fun i => (hf i).continuous_deriv (by norm_num)) lo hi hLr hOrd hVan s t hst A₀ hA₀).2.2
  let gK (w : ι → ℝ) := ∫ z, g z ∂K Δ w
  have hEq : ∀ᵐ ω ∂P, ω ∈ LiveAt s →
      gK (C.blockPath s ω) =
        absorbingLeftProductBlockTest X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
          (Measure.pi (fun _ : ι => volume.restrict (Icc l r)))
          (fun i j => flowRankShift equalFlowRank (.inl i) (.inr j)) g ((t:ℝ)-s) (C.blockPath s ω) := by
    filter_upwards [Glued.state_mem_halfClosed,C.interlaces_before_lifetime Glued.block_paths] with ω ha hb hs
    have hw : C.blockPath s ω ∈ Live :=
      ⟨hb s hs,(ha s hs).2,(ha s hs).1⟩
    rw [← hΔ']
    exact absorbingLeftEqualAmbientBlockKernel_integral_product X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hΔ hEnd hw ((hStep _).2 hw) hBox hBox' g hzero
  have hIndInt (r : ℝ≥0) (F : Ω → ℝ) :
      (∫ ω in A₀ ∩ LiveAt r, F ω ∂P) =
        ∫ ω in A₀, (if (r : WithTop ℝ≥0) < τ ω then F ω else 0) ∂P := by
    have hpoint (ω : Ω) : (LiveAt r).indicator F ω =
        if (r : WithTop ℝ≥0) < τ ω then F ω else 0 := by
      simp only [Set.indicator_apply,LiveAt,mem_ofPred_eq]
    simp_rw [← hpoint]
    rw [integral_indicator (hLiveMeas r),Measure.restrict_restrict (hLiveMeas r),inter_comm]
  change (∫ ω in A₀ ∩ LiveAt t, g (C.blockPath t ω) ∂P) =
    ∫ ω in A₀ ∩ LiveAt s, gK (C.blockPath s ω) ∂P
  rw [hIndInt t,hIndInt s]
  refine h.trans ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hEq] with ω hω
  by_cases hs : (s : WithTop ℝ≥0) < τ ω
  · simp only [ite_eq_left hs]
    exact (hω hs).symm
  · simp only [ite_eq_right hs]

/-- The all-time ambient kernel agrees with the original block for positive
times and assigns the unchanged observation at time zero. -/
def absorbingLeftEqualAmbientSemigroupKernel (t : ℝ≥0) : Kernel (ι → ℝ) (ι → ℝ) :=
  if t = 0 then Kernel.id else K t

local notation "Q" => absorbingLeftEqualAmbientSemigroupKernel (n := n) X Y G R R' D' hNull hc hk
  L hbd hρ hNoise u v

include D hd q₀ huv hYB hYBa hindY hXB hXBa hindX in
/-- Chapman–Kolmogorov follows by constructing the source SDER from each
legal half-closed start and applying its conditional block transition. -/
theorem absorbingLeftEqualAmbientSemigroupKernel_add [P.IsComplete]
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
    (s t : ℝ≥0) : Q (s+t) = Q t ∘ₖ Q s := by
  classical
  by_cases hs : s = 0
  · subst s
    simp [absorbingLeftEqualAmbientSemigroupKernel]
  by_cases ht : t = 0
  · subst t
    simp [absorbingLeftEqualAmbientSemigroupKernel]
  have hs' : 0 < s := pos_iff_ne_zero.mpr hs
  have ht' : 0 < t := pos_iff_ne_zero.mpr ht
  have hst' : 0 < s+t := add_pos hs' ht'
  have hEnd : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
    scalarFellerUpperN a b I c k q₀.val = ⊤ := Or.inl hSigma
  simp only [absorbingLeftEqualAmbientSemigroupKernel,ite_eq_right hs,ite_eq_right ht,
    ite_eq_right hst'.ne']
  ext1 w
  rw [Kernel.comp_apply]
  by_cases hw : w ∈ Live
  · obtain ⟨Bstage,Glued,hLaw⟩ := exists_absorbingLeft_equal_sder_with_sourceBlock
      X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv
      (hYB := hYB) (hYBa := hYBa) (hindY := hindY) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
      (x := fun i => w (.inl i)) (y := fun j => w (.inr j))
      hSigma Lb hb hNull' hPaths hcross hjoint hInd (fun i => hw.2.2 (.inl i))
      (fun j => hw.2.2 (.inr j)) hw.2.1 hw.1
    obtain ⟨U⟩ := exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind
      (fun N _ hN => hNull N hN) R' hc E
    have hw' : Sum.elim (fun i : Fin (n+1) => w (.inl i)) (fun j => w (.inr j)) = w := by
      funext i
      cases i <;> rfl
    have hRow (r : ℝ≥0) (hr : 0 < r) : Bstage.killedLaw r = K r w := by
      have h := (hLaw r hr).2
      rw [hw'] at h
      rw [absorbingLeftEqualAmbientBlockKernel_apply X Y G R R' D D' hd hNull hc hk L hbd hρ
        hNoise q₀ u v huv hr hEnd hw]
      exact h
    have h := absorbingLeft_equal_killedEventLaw_eq_bind X Y G R R' D D' hd hNull hc hk L hbd
      hρ hNoise q₀ u v huv Bstage Glued U hSigma Lb hb hNull' hPaths hcross hjoint hInd
      s (s+t) (lt_add_of_pos_right s ht') univ MeasurableSet.univ
    simp only [univ_inter,add_tsub_cancel_left] at h
    change Bstage.killedLaw (s+t) = (Bstage.killedLaw s).bind (K t) at h
    rwa [hRow (s+t) hst',hRow s hs'] at h
  · have hzero (r : ℝ≥0) (hr : 0 < r) : K r w = 0 := by
      unfold absorbingLeftEqualAmbientBlockKernel
      rw [densityKernel_apply _ (measurable_absorbingLeftEqualAmbientDensity X Y G R R' D D' hd
        hNull hc hk L hbd hρ hNoise q₀ u v huv r hr hEnd)]
      have h : absorbingLeftEqualAmbientDensity X Y G R R' D' hNull hc hk L hbd hρ hNoise
          u v r w = 0 := by
        funext z
        exact indicator_of_notMem (fun hz => hw hz.1) _
      rw [h,withDensity_zero]
    rw [hzero (s+t) hst',hzero s hs',Measure.bind_zero_left]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
