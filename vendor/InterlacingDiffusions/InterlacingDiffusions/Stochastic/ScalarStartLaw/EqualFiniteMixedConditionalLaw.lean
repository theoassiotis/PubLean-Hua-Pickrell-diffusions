module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedBorelKernel
public import InterlacingDiffusions.Kernel.ConditionalProductMeasure

/-! Conditional Borel transition of the finite mixed equal-size source SDER. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 2400000

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal
open InterlacingDiffusions.Analysis
open InterlacingDiffusions.Stochastic.EqualFiniteMixedStage
open InterlacingDiffusions.Stochastic.EqualRegularLeftStage.CompactStage
  (stageBrownian stageBrownian_isBrownian stageBrownian_adapted stageBrownian_increment)

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw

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
local notation "Q₀" => finiteMixedProductBlockTest X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀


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

variable {c : ℝ} {x y : Fin (n+1) → ℝ}
  (C : EqualFiniteMixedStage.StageSequence (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ')
    (hYBa := hYBa) (hindY := hindY) (XB := XB) (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
    (fun x => Real.sqrt (2*a x)) b A.dualDrift l u c x y)
  (G : StageSequence.LowerPhysicalFamily (P := P) (YB := YB) (hYB := hYB) (ℱ := ℱ')
    (hYBa := hYBa) (hindY := hindY) (y := y) (A.swap Dₗ Dᵤ hlu))

variable {c₀ : ℝ} {E : ScalarInteriorExhaustion (Ioo l u) c₀}
  (U : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (V₀ : LifetimeScalarKernelFamily a A.dualDrift E hB ℱ hBa hind)

local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "τ" => C.jointLifetime

local notation "O" => rankedInteriorTerminal (equalFlowRankEquiv (n+1)) I
local notation "Live" => finiteMixedEqualLiveCarrier (n+1) l u
local notation "p" => finiteMixedEqualAmbientDensity X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "K" => finiteMixedEqualAmbientBlockKernel X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀

private theorem finiteMixed_blockPath_mem_live (Glued : StageSequence.Glued C) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → C.blockPath t ω ∈ Live := by
  filter_upwards [Glued.block_paths] with ω hP t ht
  obtain ⟨j,hj⟩ := (C.lt_jointLifetime_iff ω t).mp ht
  rw [← hP j t hj.le]
  let S := C.stages j
  refine ⟨S.interlaces ω hj.le,?_ ,?_⟩
  · exact S.lower.raw_strictMono (C.delta j) (C.delta_positive j) (C.initial_gap j) ω hj.le
  · intro i
    cases i with
    | inl i => exact S.upper.domain i ω t
    | inr i => exact ⟨(S.lower.domain i ω t).1,(S.lower.domain i ω t).2.trans_lt S.cutoff_lt_upperWall⟩

include F G U V₀ in
/-- On every event of the original earlier filtration the surviving
two-level observation has the literal Borel block transition. -/
theorem finiteMixed_equal_killedEventLaw_eq_bind [P.IsComplete]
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
  let Glued := C.glued_of_bcPlus R hlu Dₗ Dᵤ L hb
  have hT₀ : 0 < t := (show 0 ≤ s from bot_le).trans_lt hst
  have hO : IsOpen O := isOpen_rankedInteriorTerminal (equalFlowRankEquiv (n+1)) R.isOpen
  have hZ (r : ℝ≥0) : Measurable (C.blockPath r) :=
    ((C.blockPath_adapted r).mono (ℱ'.le r)).measurable
  have hLiveMeas (r : ℝ≥0) : MeasurableSet (LiveAt r) := by
    rw [show LiveAt r = {ω | τ ω ≤ (r:WithTop ℝ≥0)}ᶜ by
      ext ω
      change (r : WithTop ℝ≥0) < τ ω ↔ ¬ τ ω ≤ (r : WithTop ℝ≥0)
      exact not_le.symm]
    exact (ℱ'.le r _ (C.jointLifetime_isStoppingTime r)).compl
  have hStep (w : ι → ℝ) :=
    F.finiteMixedEqualAmbientBlockKernel_subprobability
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ (hYB := hYB) (hYBa := hYBa) (hindY := hindY)
      (hXB := hXB) (hXBa := hXBa) (hindX := hindX)
      hNull' hPaths hcross hjoint hInd hΔ w
  let _ : IsFiniteKernel (K Δ) := ⟨⟨1,ENNReal.one_lt_top,fun w => (hStep w).1⟩⟩
  have hSupp : ∀ᵐ ω ∂P.restrict (A₀ ∩ LiveAt t), C.blockPath t ω ∈ O := by
    have hA : MeasurableSet (A₀ ∩ LiveAt t) := (ℱ'.le s _ hA₀).inter (hLiveMeas t)
    apply (ae_restrict_iff' hA).mpr
    filter_upwards [Glued.fixedTime_blockPath_rank_interior (C := C) R hlu Dₗ Dᵤ RY DY hInd hT₀] with ω hω h
    exact hω h.2
  have hRow (w : ι → ℝ) : K Δ w Oᶜ = 0 := by
    unfold finiteMixedEqualAmbientBlockKernel
    rw [densityKernel_apply _ (measurable_finiteMixedEqualAmbientDensity
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ (n := n) Δ hΔ),
      withDensity_apply _ hO.measurableSet.compl,Measure.restrict_restrict hO.measurableSet.compl,
      compl_inter_self,Measure.restrict_empty,lintegral_zero_measure]
  change μ t = (K Δ ∘ₖ Kernel.const Unit (μ s)) ()
  apply measure_map_restrict_eq_kernelComp_of_smooth_products P (C.blockPath s) (C.blockPath t)
    (hZ s) (hZ t) (A₀ ∩ LiveAt s) (A₀ ∩ LiveAt t) (μ s) rfl (K Δ) hO hSupp hRow
  intro lo hi hlt hBox f hf hfS
  obtain ⟨hOrd,r,z,hrz,hJ,hLr⟩ := rankedInteriorTerminal_box_geometry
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
  have hBox' : Icc lo hi ⊆ univ.pi (fun _ : ι => Icc r z) := by
    intro z hz
    exact mem_univ_pi.mpr fun i => Ioo_subset_Icc_self (hLr i ⟨hz.1 i,hz.2 i⟩)
  have h := (F.finiteMixed_equal_productBlock_conditional_terminal_eq
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ C G U V₀ hNull'
    hcross hjoint hrz hJ f f'
    (fun i => (hf i).continuous)
    (fun i z _ => ((hf i).differentiable (by norm_num) z).hasDerivAt)
    (fun i => (hf i).continuous_deriv (by norm_num)) lo hi hLr hOrd hVan s t hst A₀ hA₀).2.2
  let gK (w : ι → ℝ) := ∫ z, g z ∂K Δ w
  have hEq : ∀ᵐ ω ∂P, ω ∈ LiveAt s →
      gK (C.blockPath s ω) =
        finiteMixedProductBlockTest X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
          (Measure.pi (fun _ : ι => volume.restrict (Icc r z)))
          (fun i j => flowRankShift equalFlowRank (.inl i) (.inr j)) g ((t:ℝ)-s) (C.blockPath s ω) := by
    filter_upwards [finiteMixed_blockPath_mem_live C Glued] with ω ha hs
    have hw : C.blockPath s ω ∈ Live := ha s hs
    rw [← hΔ']
    exact finiteMixedEqualAmbientBlockKernel_integral_product
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ hΔ hw ((hStep _).2 hw) hBox hBox' g hzero
  have hIndInt (r : ℝ≥0) (F : Ω → ℝ) :
      (∫ ω in A₀ ∩ LiveAt r, F ω ∂P) =
        ∫ ω in A₀, (if (r : WithTop ℝ≥0) < τ ω then F ω else 0) ∂P := by
    have hpoint (ω : Ω) : (LiveAt r).indicator F ω =
        if (r : WithTop ℝ≥0) < τ ω then F ω else 0 := by
      simp only [Set.indicator_apply,LiveAt,mem_setOf_eq]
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

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
