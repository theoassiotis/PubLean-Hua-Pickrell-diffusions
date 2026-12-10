module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularWeightedLink
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularBorelBlockKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerUnequalKernelIntertwining

/-! Equation (25) on the actual closed physical greater-Y pair carrier.
Only the independently supplied source determinant sign is used to pass
from signed finite fibre integrals to positive kernel composition. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1800000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u) {k : ℝ} (hk : 0 < k)

local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "m" => scalarSpeedDensity E.diffusion E.drift ((l+u)/2) 1
local notation "speed" => reverseAbsorbedPhysicalDualSpeed E
local notation "p" => closedActualDualDensity G hNull hc hk
local notation "raw" => F.reverseAbsorbedBlockDensity hlu hNull Lb hb R G hc hk

variable {n : ℕ}
local notation "X" => Fin (n+1) → ℝ
local notation "Y" => Fin (n+2) → ℝ
local notation "Pair" => X × Y
local notation "relation" => {z : Pair | greaterYInterlaces z.1 z.2}
local notation "hw" => isClosed_greaterYInterlacing (n+1)
local notation "Live" => interlacingLiveSet relation J J
local notation "Upper" => interiorStrictChamber I (n+1)
local notation "ν" => terminalInterlacingVolume relation I
local notation "rank" => greaterYRankStep (n+1)
local notation "ranks" => greaterYFlowRankEquiv (n+1)
local notation "Γ" => actualReverseAbsorbedWeightedFibre (n := n+1) E
local notation "Q" => F.actualReverseAbsorbedBlockKernel hlu hNull Lb hb R G hc hk relation hw rank
local notation "K" => actualFellerKMKernel (n := n+1) G (dualInteriorRegular (E := E)) hNull hc hk

/-- Positive-measure version of the checked signed physical-fibre identity.
The measurable extension is used only off the actual closed live carrier. -/
theorem map_snd_reverseAbsorbed_weighted_terminal_of_nonneg
    (t : ScalarPositiveTime) (qbar : Pair → Pair → ℝ) (hqbar : Measurable (uncurry qbar))
    (hAgree : ∀ w : Live, ∀ z : Pair, qbar w.val z = raw rank (t.val : ℝ)
      (Sum.elim w.val.1 w.val.2) (Sum.elim z.1 z.2))
    (hNonneg : ∀ w : Live, ∀ z : Pair,
      Sum.elim z.1 z.2 ∘ ranks ∈ interiorStrictChamber I (2*(n+1)+1) →
      0 ≤ raw rank (t.val : ℝ) (Sum.elim w.val.1 w.val.2) (Sum.elim z.1 z.2))
    (x : Upper) :
    let μ := (volume : Measure Y).restrict (greaterYInitialFibre J x.val)
    Measure.map Prod.snd ((μ.prod ν).withDensity
      (fun yz => ENNReal.ofReal ((∏ i, m (yz.1 i))*qbar (x.val,yz.1) yz.2))) =
      (ν).withDensity (fun z => ENNReal.ofReal ((∏ i, m (z.2 i))*determinantKernel (p t.val) x.val z.1)) := by
  intro μ
  let W : Set Pair := {z | Sum.elim z.1 z.2 ∘ ranks ∈ interiorStrictChamber I (2*(n+1)+1)}
  let Jx := greaterYInitialFibre J x.val
  let S := Jx ×ˢ W
  have hJ : MeasurableSet Jx := measurableSet_greaterYInitialFibre measurableSet_Icc x.val
  have hRank : Continuous (fun z : Pair => Sum.elim z.1 z.2 ∘ ranks) := by
    apply continuous_pi
    intro i
    cases h : ranks i with
    | inl j => simpa only [Function.comp_apply,Function.comp_def,h,Sum.elim_inl] using
        (continuous_apply j).comp (continuous_fst : Continuous (Prod.fst : Pair → X))
    | inr j => simpa only [Function.comp_apply,Function.comp_def,h,Sum.elim_inr] using
        (continuous_apply j).comp (continuous_snd : Continuous (Prod.snd : Pair → Y))
  have hW : MeasurableSet W := (isOpen_interiorStrictChamber isOpen_Ioo (2*(n+1)+1)).measurableSet.preimage hRank.measurable
  have hS : MeasurableSet S := hJ.prod hW
  let q (yz : Y × Pair) := (∏ i, m (yz.1 i))*qbar (x.val,yz.1) yz.2
  have hm : Continuous m := continuousOn_univ.mp
    (E.regular.speedDensity_continuousOn (mem_univ ((l+u)/2)) one_pos)
  have hq : Measurable q :=
    (Finset.measurable_fun_prod _ (fun i _ => hm.measurable.comp ((measurable_pi_apply i).comp measurable_fst))).mul
      (hqbar.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  have hProd : Measurable (S.indicator q) := hq.indicator hS
  have hTerm (z : Pair) (hz : z ∈ W) : (∀ i, z.1 i ∈ I) ∧ ∀ j, z.2 j ∈ I := by
    constructor
    · intro i
      simpa only [Function.comp_apply,Equiv.apply_symm_apply,Sum.elim_inl]
        using hz.2 ((ranks).symm (.inl i))
    · intro j
      simpa only [Function.comp_apply,Equiv.apply_symm_apply,Sum.elim_inr]
        using hz.2 ((ranks).symm (.inr j))
  have hSource : ∀ᵐ y ∂μ, (x.val,y) ∈ Live := by
    filter_upwards [ae_restrict_mem hJ,ae_strictInterior_greaterYInitialFibre x.val] with y hy hi
    exact ⟨hy.1,hi.1,fun i => Ioo_subset_Icc_self (x.property.2 i),hy.2⟩
  have hNN (z : Pair) (hz : z ∈ W) : ∀ᵐ y ∂μ, 0 ≤ q (y,z) := by
    filter_upwards [hSource] with y hy
    have hh := hNonneg ⟨(x.val,y),hy⟩ z hz
    change 0 ≤ (∏ i, m (y i))*qbar (x.val,y) z
    rw [hAgree ⟨(x.val,y),hy⟩ z]
    exact mul_nonneg (Finset.prod_nonneg fun i _ =>
      (E.regular.speedDensity_pos (c := ((l+u)/2)) one_pos (mem_univ (y i))).le) hh
  have hRef : volume.restrict W = ν := volume_restrict_strictRanked_eq_terminalInterlacing ranks I relation
    mem_weakChamber_iff_rankedTerminalGreaterY (fun _ hz => monotone_greaterYInterlaces_Y hz)
  rw [← hRef]
  change Measure.map Prod.snd (((volume.restrict Jx).prod (volume.restrict W)).withDensity _) = _
  rw [Measure.prod_restrict]
  apply map_snd_withDensity_restrict_of_terminal_fibres volume volume S W (fun _ => Jx)
    hS hW (fun _ _ => hJ) (fun _ _ => Iff.rfl) q _ hProd hNN
  intro z hz
  obtain ⟨hi,hv⟩ := F.integral_reverseAbsorbedBlockDensity_weighted_greaterY hlu hNull Lb hb R G hc hk
    (NNReal.coe_pos.mpr t.property) x.val z.1 z.2 (fun i => Ioo_subset_Icc_self (x.property.2 i))
    (hTerm z hz).1 (hTerm z hz).2 x.property.1.monotone
  have heq : (fun y => q (y,z)) =ᵐ[μ] (fun y => (∏ i, m (y i))*raw rank (t.val : ℝ)
      (Sum.elim x.val y) (Sum.elim z.1 z.2)) := by
    filter_upwards [hSource] with y hy
    exact congrArg (fun r => (∏ i, m (y i))*r) (hAgree ⟨(x.val,y),hy⟩ z)
  exact ⟨hi.congr heq.symm,(integral_congr_ae heq).trans hv⟩

/-- The actual killed upper kernel and literal closed physical pair
kernel satisfy the source speed-weighted intertwining (25). -/
theorem actualReverseAbsorbedWeightedKernel_intertwining_of_nonneg
    (t : ScalarPositiveTime)
    (hNonneg : ∀ w : Live, ∀ z : Pair,
      Sum.elim z.1 z.2 ∘ ranks ∈ interiorStrictChamber I (2*(n+1)+1) →
      0 ≤ raw rank (t.val : ℝ) (Sum.elim w.val.1 w.val.2) (Sum.elim z.1 z.2)) :
    Γ ∘ₖ K t.val = Q t ∘ₖ Γ := by
  have hLive : MeasurableSet Live :=
    interlacingLiveSet_measurableSet hw isClosed_Icc.isLocallyClosed isClosed_Icc.isLocallyClosed
  let e : MeasurableEmbedding (Subtype.val : Live → Pair) := MeasurableEmbedding.subtype_coe hLive
  have hmRaw : Measurable (fun q : Live × Pair => raw rank (t.val : ℝ)
      (Sum.elim q.1.val.1 q.1.val.2) (Sum.elim q.2.1 q.2.2)) :=
    (F.measurable_reverseAbsorbedBlockDensity_joint hlu hNull Lb hb R G hc hk relation rank).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  obtain ⟨qbar,hbar,hAgree⟩ := (e.prodMap MeasurableEmbedding.id).exists_measurable_extend hmRaw (fun _ => ⟨0⟩)
  let d (z z' : Pair) : ℝ := qbar (z,z')
  have hd : Measurable (uncurry d) := hbar
  have hq (z : Live) (z' : Pair) : d z.val z' = raw rank (t.val : ℝ)
      (Sum.elim z.val.1 z.val.2) (Sum.elim z'.1 z'.2) := congrFun hAgree (z,z')
  have hRows (z : Live) : Measure.map Subtype.val (Q t z) = (ν).withDensity (fun z' => ENNReal.ofReal (d z.val z')) := by
    rw [F.map_actualReverseAbsorbedBlockKernel_apply hlu hNull Lb hb R G hc hk relation hw rank t z]
    congr 1
    funext z'
    rw [hq]
  apply Kernel.ext
  intro x
  apply e.map_injective
  have hmSpeed := measurable_reverseAbsorbedPhysicalDualSpeed E
  have hSpeedFin := reverseAbsorbedPhysicalDualSpeed_ne_top E
  have hMono (z : Pair) (hz : z ∈ relation) : Monotone z.1 :=
    Fin.monotone_iff_le_succ.mpr (fun i => (hz i.castSucc).2.trans (hz i.succ).1)
  have hP := actualFellerKMKernel_map_physicalDensity G (dualInteriorRegular (E := E)) hNull hc hk t.property x
  rw [show Γ = liftedWeightedFibreKernel isOpen_Ioo hw Ioo_subset_Icc_self speed from rfl,
    map_liftedWeightedFibre_comp_of_upperDensity isOpen_Ioo hw Ioo_subset_Icc_self hmSpeed hSpeedFin
      (K t.val) x _ hP.1 hP.2 hMono,
    map_comp_liftedWeightedFibre_of_blockDensity isOpen_Ioo hw Ioo_subset_Icc_self hmSpeed hSpeedFin
      (Q t) (fun z z' => ENNReal.ofReal (d z z')) (ENNReal.measurable_ofReal.comp hd) hRows x]
  have hDens : (fun yz : Y × Pair => (∏ i, speed (yz.1 i))*ENNReal.ofReal (d (x.val,yz.1) yz.2)) =
      (fun yz => ENNReal.ofReal ((∏ i, m (yz.1 i))*d (x.val,yz.1) yz.2)) := by
    funext yz
    rw [prod_reverseAbsorbedPhysicalDualSpeed,ENNReal.ofReal_mul]
    exact Finset.prod_nonneg fun i _ =>
      (E.regular.speedDensity_pos (c := ((l+u)/2)) one_pos (mem_univ _)).le
  rw [hDens,restrict_physicalLiveYFibre_greaterY_eq,restrict_greaterYInitialFibre_Ioo_eq_Icc,
    F.map_snd_reverseAbsorbed_weighted_terminal_of_nonneg hlu hNull Lb hb R G hc hk t d hd hq hNonneg x]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (interlacingLiveSet_measurableSet hw isOpen_Ioo.isLocallyClosed isOpen_Ioo.isLocallyClosed)] with z hz
  rw [prod_reverseAbsorbedPhysicalDualSpeed,ENNReal.ofReal_mul]
  · congr 2
    unfold determinantKernel
    congr 1
    ext i j
    simpa only [actualLifetimeRegularDensityReal,Real.toNNReal_coe,Matrix.of_apply] using
      (closedActualDualDensity_eq_of_start_mem G hNull hc hk (x.property.2 i) (t.val : ℝ) (z.1 j)).symm
  · exact Finset.prod_nonneg fun i _ =>
      (E.regular.speedDensity_pos (c := ((l+u)/2)) one_pos (mem_univ _)).le

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
