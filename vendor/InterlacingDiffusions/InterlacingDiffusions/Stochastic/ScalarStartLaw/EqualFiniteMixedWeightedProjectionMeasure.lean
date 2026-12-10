module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedWeightedProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedSourceLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartVector
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualEqualWeightedIntertwiningMeasure

/-! The actual finite mixed speed-weighted fibre projection as an identity of measures. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 2200000

open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory Interval
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {A : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P) (hB := hB) (ℱ := ℱ) (hBa := hBa)
    (hind := hind) A)
  {E₁ : ScalarOneWallExhaustion (Ioo l u) false u} {E₂ : ScalarOneWallExhaustion (Ioo l u) true l}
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
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

variable (X₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)

local notation "mid" => (l+u)/2
local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "Pos" => Ioi (0 : ℝ)
local notation "pX" => X.actualFiniteMixedDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "pY" => Y.actualFiniteMixedDensity Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "C" => X.actualFiniteMixedCEntry X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "Q" => finiteMixedBlockCDF X Dᵤ hNull R L hb hρ hNoise
local notation "κ" => X.realTimeKernel hNull R Dᵤ L hb hρ hNoise
local notation "ss" => scalarScaleDensity a b mid 1

variable {n : ℕ}
local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "V" => (Fin (n+1) → ℝ)
local notation "Pair" => V × V
local notation "rank" => (fun i j : Fin (n+1) => flowRankShift equalFlowRank (.inl i) (.inr j))
local notation "M" => finiteMixedBlockMatrix X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ rank
local notation "q" => finiteMixedEqualBlockDensity (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀

/-- The actual mixed determinant is jointly continuous for all closed
physical starts and interior terminal coordinates at positive time. -/
theorem finiteMixedEqualBlockDensity_continuousOn_start_terminal
    {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun w : (ι → ℝ) × (ι → ℝ) => q t w.1 w.2)
      ((univ.pi fun _ : ι => J) ×ˢ (univ.pi fun _ : ι => I)) := by
  let S := (univ.pi fun _ : ι => J) ×ˢ (univ.pi fun _ : ι => I)
  let U := Pos ×ˢ (J ×ˢ J)
  have hA := X.actualFiniteMixedDensity_continuousOn_time_start_terminal X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
  have hD := Y.actualFiniteMixedDensity_continuousOn_time_start_terminal Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
  have hC := (X.actualFiniteMixedCEntry_value_space_continuousOn X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise).1
  have hB := (X.actualFiniteMixedFullCDF_value_time_continuousOn X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise).1
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hz (j : ι) : Continuous (fun w : S => w.val.2 j) :=
    (continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)
  have hx (i : ι) : Continuous (fun w : S => w.val.1 i) :=
    (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)
  let zz (w : S) (j : ι) : I := ⟨w.val.2 j,(mem_univ_pi.mp w.property.2) j⟩
  have hz' (j : ι) : Continuous (fun w : S => zz w j) := (hz j).subtype_mk _
  let e (i j : ι) (w : S) : ℝ × ℝ × ℝ := (t,w.val.1 i,w.val.2 j)
  have he (i j : ι) : Continuous (e i j) := continuous_const.prodMk ((hx i).prodMk (hz j))
  have heM (i j : ι) : MapsTo (e i j) univ U :=
    fun w _ => ⟨ht,(mem_univ_pi.mp w.property.1) i,Ioo_subset_Icc_self (zz w j).property⟩
  let e' (i j : ι) (w : S) : (ℝ × ℝ) × I := ((t,w.val.1 i),zz w j)
  have he' (i j : ι) : Continuous (e' i j) :=
    (continuous_const.prodMk (hx i)).prodMk (hz' j)
  have heM' (i j : ι) : MapsTo (e' i j) univ ((Pos ×ˢ J) ×ˢ (univ : Set I)) :=
    fun w _ => ⟨⟨ht,(mem_univ_pi.mp w.property.1) i⟩,mem_univ _⟩
  have hc : mid ∈ I := ⟨by linarith,by linarith⟩
  have hScale (j : ι) : Continuous (fun w : S => ss (w.val.2 j)) :=
    (R.scaleDensity_continuousOn hc 1).comp_continuous (hz j) (fun w => (zz w j).property)
  have hMat : Continuous (fun w : S => M t w.val.1 w.val.2) := by
    apply continuous_matrix
    intro i j
    rw [← continuousOn_univ]
    cases i with
    | inl i =>
      cases j with
      | inl j => exact (hA.comp (he (.inl i) (.inl j)).continuousOn (heM _ _)).congr (fun _ _ => rfl)
      | inr j =>
        refine ((hScale (.inr j)).continuousOn.mul
          ((hB.comp (he' (.inl i) (.inr j)).continuousOn (heM' _ _)).sub
            (continuousOn_const (c := rank i j)))).congr ?_
        intro w _
        change ss (w.val.2 (.inr j)) * (Q t (w.val.1 (.inl i)) (w.val.2 (.inr j))-rank i j) =
          ss (w.val.2 (.inr j)) *
            (X.actualFiniteMixedFullCDF hNull R Dᵤ L hb hρ hNoise t.toNNReal
              (w.val.1 (.inl i)) (zz w (.inr j))-rank i j)
        rw [finiteMixedBlockCDF,dite_eq_left (zz w (.inr j)).property]
    | inr i =>
      cases j with
      | inl j => exact (hC.comp (he (.inr i) (.inl j)).continuousOn (heM _ _)).congr (fun _ _ => rfl)
      | inr j => exact (hD.comp (he (.inr i) (.inr j)).continuousOn (heM _ _)).congr (fun _ _ => rfl)
  exact continuous_id.matrix_det.comp hMat

/-- Joint continuity in the varying lower start and interior terminal,
on the entire source initial fibre including its compact bound. -/
theorem finiteMixed_weightedEqualDensity_continuousOn_initialFibre
    {t : ℝ≥0} (ht : 0 < t) (x : V) (hx : ∀ i, x i ∈ I)
    {S : Set (V × Pair)}
    (hS : ∀ yz ∈ S, yz.1 ∈ equalInitialFibre I x ∧
      ∀ i, Sum.elim yz.2.1 yz.2.2 i ∈ I) :
    ContinuousOn (fun yz : V × Pair =>
      (∏ i, ss (yz.1 i)) * q (t:ℝ) (Sum.elim x yz.1) (Sum.elim yz.2.1 yz.2.2)) S := by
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
      ((univ.pi fun _ : ι => Icc l u) ×ˢ (univ.pi fun _ : ι => I)) := by
    intro yz hy
    refine ⟨mem_univ_pi.mpr ?_,mem_univ_pi.mpr (hS yz hy).2⟩
    intro i
    cases i with
    | inl i => exact Ioo_subset_Icc_self (hx i)
    | inr i => exact Ioo_subset_Icc_self ((hS yz hy).1.2 i)
  have hd := (finiteMixedEqualBlockDensity_continuousOn_start_terminal
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ (NNReal.coe_pos.mpr ht)).comp
    hg.continuousOn hMem
  have hw : ContinuousOn (fun yz : V × Pair => ∏ i, ss (yz.1 i)) S := by
    apply continuousOn_finsetProd
    intro i _
    exact (R.scaleDensity_continuousOn (show mid ∈ I from ⟨by linarith,by linarith⟩) 1).comp
      (((continuous_apply i).comp (continuous_fst : Continuous (Prod.fst : V × Pair → V))).continuousOn)
      (fun yz hy => (hS yz hy).1.2 i)
  exact hw.mul hd

include F in
/-- Nonnegativity of the literal determinant at each legal strict lower
start, obtained from the constructed independent Brownian system. -/
theorem finiteMixedEqualBlockDensity_nonneg_legalStarts
    {t : ℝ≥0} (ht : 0 < t) (x y : V)
    (hx : ∀ i, x i ∈ J) (hy : ∀ i, y i ∈ Ico l u)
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
  obtain ⟨_,_,_,_,hLaw⟩ := F.exists_finiteMixed_equal_sder_with_sourceBlock
    (P := P') (ℱ' := ℱ') (YB := fun i => Dv (.inr i)) (hYB := fun i => hB (.inr i))
    (hYBa := fun i => hBa (.inr i)) (hindY := fun i => hind (.inr i))
    (XB := fun i => Dv (.inl i)) (hXB := fun i => hB (.inl i))
    (hXBa := fun i => hBa (.inl i)) (hindX := fun i => hind (.inl i))
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
    (fun N _ hn => hNull' N hn) (hPaths.precomp Sum.inr_injective)
    (by simpa only [hSum] using hcross) (by simpa only [hSum] using hjoint)
    hInd hx hy hyRank hxy
  exact (hLaw t ht).1 z hz

include F in
/-- Positive-measure equal-size weighted initial projection for the
literal finite mixed block, with the source terminal speed product. -/
theorem map_snd_finiteMixed_weightedEqualDensity_terminalInterlacing
    {t : ℝ≥0} (ht : 0 < t) (x : V) (hx : ∀ i, x i ∈ I) (hOrder : Monotone x) :
    let ν := terminalInterlacingVolume {z : Pair | equalInterlaces z.1 z.2} I
    let μ : Measure V := volume.restrict (equalInitialFibre I x)
    let f := fun yz : V × Pair => (∏ i, ss (yz.1 i)) *
      q (t:ℝ) (Sum.elim x yz.1) (Sum.elim yz.2.1 yz.2.2)
    Measure.map Prod.snd ((μ.prod ν).withDensity (fun yz => ENNReal.ofReal (f yz))) =
      ν.withDensity (fun z => ENNReal.ofReal ((∏ i, ss (z.2 i)) * determinantKernel (pX t) x z.1)) := by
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
    finiteMixed_weightedEqualDensity_continuousOn_initialFibre
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
      ht x hx (fun yz hyz => ⟨hyz.1,hTerm _ hyz.2⟩)
  have hF : Measurable (S.indicator f) := by
    classical
    convert hCont.measurable_piecewise continuous_zero.continuousOn hS using 1
    funext z
    by_cases hz : z ∈ S <;> simp [hz]
  have hNonneg (z : Pair) (hz : z ∈ Wₜ) : ∀ᵐ y ∂μ, 0 ≤ f (y,z) := by
    filter_upwards [ae_mem_equalInitialFibre_interiorStrictChamber R.isOpen.measurableSet x,
      ae_restrict_mem hY] with y hy hFibre
    have h := finiteMixedEqualBlockDensity_nonneg_legalStarts
      F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ ht x y
      (fun i => Ioo_subset_Icc_self (hx i)) (fun i => Ioo_subset_Ico_self (hFibre.2 i))
      hy.1 hFibre.1 (g z) hz
    exact mul_nonneg (Finset.prod_nonneg fun i _ => (scalarScaleDensity_pos a b mid one_pos (y i)).le) h
  rw [← hRef]
  change Measure.map Prod.snd (((volume.restrict (equalInitialFibre I x)).prod (volume.restrict Wₜ)).withDensity _) = _
  rw [Measure.prod_restrict]
  apply map_snd_withDensity_restrict_of_terminal_fibres volume volume S Wₜ (fun _ => equalInitialFibre I x)
    hS hW (fun _ _ => hY) (fun _ _ => Iff.rfl) f _ hF hNonneg
  intro z hz
  simpa only [f,finiteMixedEqualBlockDensity,equalFlowRankShift_upperRight] using
    integral_finiteMixed_weighted_equalBlockDensity
      F X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ ht x z.1 z.2 hx
      (fun i => hTerm z hz (.inl i)) (fun i => hTerm z hz (.inr i)) hOrder

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
