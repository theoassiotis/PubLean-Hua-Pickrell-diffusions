module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularBorelBlockKernel
public import InterlacingDiffusions.Kernel.OrderedTerminalBoxes
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYSourceRanks
public import InterlacingDiffusions.Analysis.GreaterYBlockProjection

/-! Ambient sum-coordinate version of the opposite unequal regular
determinant, using the strict interior terminal chamber. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Matrix Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Legal closed physical starts include moving contacts and physical
lower reflectors. The autonomous lower row is strictly ordered. -/
def greaterYTwoRegularLiveState (n : ℕ) (l u : ℝ) : Set ((Fin n ⊕ Fin (n+1)) → ℝ) :=
  {w | greaterYInterlaces (fun i => w (.inl i)) (fun j => w (.inr j)) ∧
    StrictMono (fun j => w (.inr j)) ∧ ∀ i, w i ∈ Icc l u}

theorem measurableSet_greaterYTwoRegularLiveState (n : ℕ) (l u : ℝ) :
    MeasurableSet (greaterYTwoRegularLiveState n l u) := by
  let X (w : (Fin n ⊕ Fin (n+1)) → ℝ) (i : Fin n) := w (.inl i)
  let Y (w : (Fin n ⊕ Fin (n+1)) → ℝ) (j : Fin (n+1)) := w (.inr j)
  have hX : Continuous X := continuous_pi (fun i => continuous_apply (Sum.inl i : Fin n ⊕ Fin (n+1)))
  have hY : Continuous Y := continuous_pi (fun i => continuous_apply (Sum.inr i : Fin n ⊕ Fin (n+1)))
  have hInter := (isClosed_greaterYInterlacing n).measurableSet.preimage (hX.prodMk hY).measurable
  have hStrict := (isOpen_strictChamber (n+1)).measurableSet.preimage hY.measurable
  have hCoords : MeasurableSet (univ.pi (fun _ : Fin n ⊕ Fin (n+1) => Icc l u)) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  convert hInter.inter (hStrict.inter hCoords) using 1
  ext w
  exact and_congr_right fun _ => and_congr_right fun _ => mem_univ_pi.symm

end InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E)
  (hlu : l < u) (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c k : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u) (hk : 0 < k)

variable {n : ℕ}
local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "Live" => greaterYTwoRegularLiveState n l u
local notation "O" => rankedInteriorTerminal (greaterYFlowRankEquiv n) I
local notation "d" => F.reverseAbsorbedBlockDensity hlu hNull L hb R G hc hk (greaterYRankStep n)

def actualGreaterYTwoRegularAmbientBlockWeight (t : ScalarPositiveTime) (w z : Idx → ℝ) : ℝ≥0∞ :=
  (Live ×ˢ O).indicator (fun p => ENNReal.ofReal (d t.val p.1 p.2)) (w,z)

local notation "weight" => F.actualGreaterYTwoRegularAmbientBlockWeight (n := n) hlu hNull L hb R G hc hk

theorem measurable_actualGreaterYTwoRegularAmbientBlockWeight (t : ScalarPositiveTime) :
    Measurable (uncurry (weight t)) := by
  let S := Live ×ˢ O
  have hS : MeasurableSet S := (measurableSet_greaterYTwoRegularLiveState n l u).prod
    (isOpen_rankedInteriorTerminal (greaterYFlowRankEquiv n) isOpen_Ioo).measurableSet
  let w (p : S) := p.val.1
  let z (p : S) (i : Idx) : I :=
    ⟨p.val.2 i,rankedInteriorTerminal_mem_coordinates (greaterYFlowRankEquiv n) p.property.2 i⟩
  have hw : Continuous w := continuous_fst.comp continuous_subtype_val
  have hz : Continuous z := continuous_pi fun i =>
    (((continuous_apply i).comp continuous_snd).comp continuous_subtype_val).subtype_mk _
  have hD := F.continuous_reverseAbsorbedBlockMatrix_comp hlu hNull L hb R G hc hk
    (greaterYRankStep n) (fun _ : S => (t.val : ℝ)) w z continuous_const hw hz
    (fun _ => NNReal.coe_pos.mpr t.property) (fun p => p.property.1.2.2)
  apply measurable_of_restrict_of_restrict_compl hS
  · have hEq : S.domRestrict (uncurry (weight t)) =
        fun p : S => ENNReal.ofReal
          (F.reverseAbsorbedBlockMatrix hlu hNull L hb R G hc hk (greaterYRankStep n) t.val (w p) (z p)).det := by
      funext p
      have hh (i : Idx) : p.val.2 i ∈ I := (z p i).property
      change weight t p.val.1 p.val.2 = _
      rw [actualGreaterYTwoRegularAmbientBlockWeight,indicator_of_mem p.property,
        reverseAbsorbedBlockDensity,dite_eq_left hh]
    rw [hEq]
    exact hD.measurable.ennreal_ofReal
  · have hEq : Sᶜ.domRestrict (uncurry (weight t)) = fun _ => (0 : ℝ≥0∞) := by
      funext p
      change weight t p.val.1 p.val.2 = 0
      rw [actualGreaterYTwoRegularAmbientBlockWeight,indicator_of_notMem (show p.val ∉ S from p.property)]
    rw [hEq]
    exact measurable_const

/-- The literal positive-time density on the strict physical terminal
chamber, extended by zero on illegal starts, with identity at time zero. -/
def actualGreaterYTwoRegularAmbientBlockKernel (t : ℝ≥0) : Kernel (Idx → ℝ) (Idx → ℝ) :=
  if ht : 0 < t then densityKernel (volume.restrict O) (weight ⟨t,ht⟩) else Kernel.id

local notation "K" => F.actualGreaterYTwoRegularAmbientBlockKernel (n := n) hlu hNull L hb R G hc hk

@[simp] theorem actualGreaterYTwoRegularAmbientBlockKernel_zero : K 0 = Kernel.id :=
  dite_eq_right (lt_irrefl _)

theorem actualGreaterYTwoRegularAmbientBlockKernel_apply {t : ℝ≥0} (ht : 0 < t)
    {w : Idx → ℝ} (hw : w ∈ Live) :
    K t w = (volume.restrict O).withDensity (fun z => ENNReal.ofReal (d t w z)) := by
  rw [actualGreaterYTwoRegularAmbientBlockKernel,dite_eq_left ht,
    densityKernel_apply _ (F.measurable_actualGreaterYTwoRegularAmbientBlockWeight (n := n) hlu hNull L hb R G hc hk ⟨t,ht⟩)]
  apply withDensity_congr_ae
  have hO : IsOpen O := isOpen_rankedInteriorTerminal (greaterYFlowRankEquiv n) isOpen_Ioo
  filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
  exact indicator_of_mem (s := Live ×ˢ O) (show (w,z) ∈ Live ×ˢ O from ⟨hw,hz⟩) _

theorem actualGreaterYTwoRegularAmbientBlockKernel_apply_of_notMem {t : ℝ≥0} (ht : 0 < t)
    {w : Idx → ℝ} (hw : w ∉ Live) :
    K t w = 0 := by
  rw [actualGreaterYTwoRegularAmbientBlockKernel,dite_eq_left ht,
    densityKernel_apply _ (F.measurable_actualGreaterYTwoRegularAmbientBlockWeight (n := n) hlu hNull L hb R G hc hk ⟨t,ht⟩)]
  have he (z : Idx → ℝ) : weight ⟨t,ht⟩ w z = 0 :=
    indicator_of_notMem (fun h => hw h.1) _
  have hzero : weight ⟨t,ht⟩ w = 0 := funext he
  rw [hzero,withDensity_zero]

theorem actualGreaterYTwoRegularAmbientBlockKernel_apply_terminalCompl {t : ℝ≥0} (ht : 0 < t)
    (w : Idx → ℝ) : K t w Oᶜ = 0 := by
  by_cases hw : w ∈ Live
  · rw [F.actualGreaterYTwoRegularAmbientBlockKernel_apply hlu hNull L hb R G hc hk ht hw]
    have hO : IsOpen O := isOpen_rankedInteriorTerminal (greaterYFlowRankEquiv n) isOpen_Ioo
    rw [withDensity_apply _ hO.measurableSet.compl,Measure.restrict_restrict hO.measurableSet.compl,compl_inter_self,
      Measure.restrict_empty,lintegral_zero_measure]
  · rw [F.actualGreaterYTwoRegularAmbientBlockKernel_apply_of_notMem hlu hNull L hb R G hc hk ht hw]
    rfl

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
