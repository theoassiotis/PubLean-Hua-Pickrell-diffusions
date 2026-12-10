module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftWeightedProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftBlockJointContinuity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEqualWeightedIntertwiningMeasure
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftSourceLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartVector

/-! Positive-measure speed-weighted projection for the actual absorbing-left
equal-size block. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2500000

open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I true wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
    scalarFellerUpperN a b I c k q₀.val = ⊤)

local notation "mhat" => scalarScaleDensity a b c k
local notation "p" => actualLifetimeRegularDensity X R hNull hc hk
local notation "pd" => Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "C₀" => absorbingLeftBlockC Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "F₀" => absorbingLeftBlockCDF (wall := wall) X
local notation "P₀" => (fun (t x z : ℝ) => p t.toNNReal x z)
local notation "D₀" => (fun (t x z : ℝ) => pd t.toNNReal u v x z)

variable {n : ℕ}
local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "rank" => (fun i j : Fin (n+1) => if i.val < j.val then (1 : ℝ) else 0)
local notation "M" => closedProductBlockMatrix rank P₀ F₀ C₀ D₀ mhat

local notation "V" => (Fin (n+1) → ℝ)
local notation "Pair" => V × V
local notation "q" => absorbingLeftEqualBlockDensity X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

include D hd q₀ huv hEnd in
/-- Joint continuity in the varying lower start and interior terminal,
on the entire source initial fibre including its compact bound. -/
theorem absorbingLeft_weightedEqualDensity_continuousOn_initialFibre
    {t : ℝ≥0} (ht : 0 < t) (x : V) (hx : ∀ i, x i ∈ I)
    {S : Set (V × Pair)}
    (hS : ∀ yz ∈ S, yz.1 ∈ equalInitialFibre I x ∧
      ∀ i, Sum.elim yz.2.1 yz.2.2 i ∈ I) :
    ContinuousOn (fun yz : V × Pair =>
      (∏ i, mhat (yz.1 i)) * q (t:ℝ) (Sum.elim x yz.1) (Sum.elim yz.2.1 yz.2.2)) S := by
  let g (yz : V × Pair) : (ι → ℝ) × (ι → ℝ) :=
    (Sum.elim x yz.1,Sum.elim yz.2.1 yz.2.2)
  have hg : Continuous g := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      cases i with
      | inl i => exact continuous_const
      | inr i => exact (continuous_apply i).comp continuous_fst
    · apply continuous_pi
      intro i
      have hSnd : Continuous (Prod.snd : V × Pair → Pair) := continuous_snd
      cases i with
      | inl i =>
        exact (continuous_apply i).comp ((continuous_fst : Continuous (Prod.fst : Pair → V)).comp hSnd)
      | inr i =>
        exact (continuous_apply i).comp ((continuous_snd : Continuous (Prod.snd : Pair → V)).comp hSnd)
  have hMem : MapsTo g S
      ((univ.pi fun _ : ι => insert wall I) ×ˢ (univ.pi fun _ : ι => I)) := by
    intro yz hy
    refine ⟨mem_univ_pi.mpr ?_,mem_univ_pi.mpr (hS yz hy).2⟩
    intro i
    cases i with
    | inl i => exact mem_insert_of_mem wall (hx i)
    | inr i => exact mem_insert_of_mem wall ((hS yz hy).1.2 i)
  have hd := (absorbingLeftEqualBlockMatrix_det_continuousOn_halfClosed_terminal
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd
    (NNReal.coe_pos.mpr ht)).comp hg.continuousOn hMem
  have hw : ContinuousOn (fun yz : V × Pair => ∏ i, mhat (yz.1 i)) S := by
    apply continuousOn_finsetProd
    intro i _
    exact (R.scaleDensity_continuousOn hc _).comp
      (((continuous_apply i).comp (continuous_fst : Continuous (Prod.fst : V × Pair → V))).continuousOn)
      (fun yz hy => (hS yz hy).1.2 i)
  exact hw.mul hd

include D hd q₀ huv in
/-- Nonnegativity of the literal determinant at each legal strict lower
start, obtained from the constructed independent Brownian system. -/
theorem absorbingLeftEqualBlockDensity_nonneg_legalStarts
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    {t : ℝ≥0} (ht : 0 < t) (x y : V)
    (hx : ∀ i, x i ∈ insert wall I) (hy : ∀ i, y i ∈ insert wall I)
    (hyRank : StrictMono y) (hxy : equalInterlaces x y)
    (z : ι → ℝ) (hz : z ∈ rankedInteriorTerminal (equalFlowRankEquiv (n+1)) I) :
    0 ≤ q (t:ℝ) (Sum.elim x y) z := by
  let P' := constructedBrownianDriverMeasure ι
  let ℱ' := constructedBrownianDriverFiltration ι
  let Dv := constructedBrownianDriver ι
  let : IsProbabilityMeasure P' := constructedBrownianDriverMeasure_probability ι
  let : P'.IsComplete := constructedBrownianDriverMeasure_complete ι
  obtain ⟨hB,hBa,hind,hcross,hjoint,hNull'⟩ := constructedBrownianDrivers_contract ι
  have hPaths := constructedBrownianDrivers_iIndepFun_paths ι
  have hSum : Sum.elim (fun i => Dv (.inl i)) (fun j => Dv (.inr j)) = Dv := by
    funext i
    cases i <;> rfl
  have hInd (i j : Fin (n+1)) :
      IndepFun (fun ω t => Dv (.inl i) t ω) (fun ω t => Dv (.inr j) t ω) P' :=
    hPaths.indepFun (show (Sum.inl i : ι) ≠ Sum.inr j from Sum.inl_ne_inr)
  obtain ⟨_,_,hLaw⟩ := exists_absorbingLeft_equal_sder_with_sourceBlock
    (P := P') (ℱ' := ℱ') (YB := fun i => Dv (.inr i)) (hYB := fun i => hB (.inr i))
    (hYBa := fun i => hBa (.inr i)) (hindY := fun i => hind (.inr i))
    (XB := fun i => Dv (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i))
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hSigma Lb hb
    (fun N _ hn => hNull' N hn) (hPaths.precomp Sum.inr_injective)
    (by simpa only [hSum] using hcross) (by simpa only [hSum] using hjoint)
    hInd hx hy hyRank hxy
  exact (hLaw t ht).1 z hz

include D hd q₀ huv in
/-- Positive-measure equal-size weighted initial projection for the
literal absorbing-left block, with the source terminal speed product. -/
theorem map_snd_absorbingLeft_weightedEqualDensity_terminalInterlacing
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    {t : ℝ≥0} (ht : 0 < t) (x : V) (hx : ∀ i, x i ∈ I) (hOrder : Monotone x) :
    let ν := terminalInterlacingVolume {z : Pair | equalInterlaces z.1 z.2} I
    let μ : Measure V := volume.restrict (equalInitialFibre I x)
    let f := fun yz : V × Pair => (∏ i, mhat (yz.1 i)) *
      q (t:ℝ) (Sum.elim x yz.1) (Sum.elim yz.2.1 yz.2.2)
    Measure.map Prod.snd ((μ.prod ν).withDensity (fun yz => ENNReal.ofReal (f yz))) =
      ν.withDensity (fun z => ENNReal.ofReal ((∏ i, mhat (z.2 i)) * determinantKernel (p t) x z.1)) := by
  intro ν μ f
  let e := equalFlowRankEquiv (n+1)
  let O := rankedInteriorTerminal e I
  let g (z : Pair) : ι → ℝ := Sum.elim z.1 z.2
  let Wₜ : Set Pair := g ⁻¹' O
  have hRef : volume.restrict Wₜ = ν :=
    volume_restrict_strictRanked_eq_terminalInterlacing e I
      {z | equalInterlaces z.1 z.2} mem_weakChamber_iff_rankedTerminalEqual
      (fun _ hz => monotone_equalInterlaces_Y hz)
  let S := (equalInitialFibre I x) ×ˢ Wₜ
  have hY : MeasurableSet (equalInitialFibre I x) := measurableSet_equalInitialFibre R.isOpen.measurableSet x
  have hg : Continuous g := by
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact (continuous_apply i).comp continuous_fst
    | inr i => exact (continuous_apply i).comp continuous_snd
  have hW := (isOpen_rankedInteriorTerminal e R.isOpen).measurableSet.preimage hg.measurable
  have hS : MeasurableSet S := hY.prod hW
  have hTerm (z : Pair) (hz : z ∈ Wₜ) : ∀ i, g z i ∈ I :=
    rankedInteriorTerminal_mem_coordinates e hz
  have hCont : ContinuousOn f S :=
    absorbingLeft_weightedEqualDensity_continuousOn_initialFibre
      X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv (Or.inl hSigma)
      ht x hx (fun yz hyz => ⟨hyz.1,hTerm _ hyz.2⟩)
  have hF : Measurable (S.indicator f) := by
    classical
    convert hCont.measurable_piecewise continuous_zero.continuousOn hS using 1
    funext z
    by_cases hz : z ∈ S <;> simp [hz]
  have hNonneg (z : Pair) (hz : z ∈ Wₜ) : ∀ᵐ y ∂μ, 0 ≤ f (y,z) := by
    filter_upwards [ae_mem_equalInitialFibre_interiorStrictChamber R.isOpen.measurableSet x,
      ae_restrict_mem hY] with y hy hFibre
    have h := absorbingLeftEqualBlockDensity_nonneg_legalStarts
      X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hSigma Lb hb ht x y
      (fun i => mem_insert_of_mem wall (hx i)) (fun i => mem_insert_of_mem wall (hFibre.2 i))
      hy.1 hFibre.1 (g z) hz
    exact mul_nonneg (Finset.prod_nonneg fun i _ => (scalarScaleDensity_pos a b c hk (y i)).le) h
  rw [← hRef]
  change Measure.map Prod.snd (((volume.restrict (equalInitialFibre I x)).prod (volume.restrict Wₜ)).withDensity _) = _
  rw [Measure.prod_restrict]
  apply map_snd_withDensity_restrict_of_terminal_fibres volume volume S Wₜ (fun _ => equalInitialFibre I x)
    hS hW (fun _ _ => hY) (fun _ _ => Iff.rfl) f _ hF hNonneg
  intro z hz
  simpa only [f,absorbingLeftEqualBlockDensity,equalFlowRankShift_upperRight] using
    integral_absorbingLeft_weighted_equalBlockDensity
      X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv (Or.inl hSigma) ht x z.1 z.2 hx
      (fun i => hTerm z hz (.inl i)) (fun i => hTerm z hz (.inr i)) hOrder

end InterlacingDiffusions.Stochastic.ScalarStartLaw
