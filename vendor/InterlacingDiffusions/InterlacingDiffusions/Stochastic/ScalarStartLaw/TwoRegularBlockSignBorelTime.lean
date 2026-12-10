module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBorelBlockKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularBlockSignClosedTerminal

/-! The positive-time block transition is jointly Borel in elapsed time
and the physical starting state. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option quotPrecheck false
set_option Elab.async false
open Set Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  {c : ℝ} {D : ScalarInteriorExhaustion (Ioo l u) c}
  (G : LifetimeScalarKernelFamily E.diffusion E.dualDrift D hB ℱ hBa hind)
  (hc : c ∈ Ioo l u)

local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "p" => F.reflectedLebesgueDensity hlu hNull Lb hb R
local notation "Q" => F.reflectedClosedRealCDF hlu
local notation "Rd" => (dualInteriorRegular (E := E))
local notation "hkhat" => one_div_pos.mpr (mul_pos (E.regular.positive c (mem_univ c)) one_pos)
local notation "phat" => actualLifetimeRegularDensity G Rd hNull hc hkhat
local notation "mhat" => scalarScaleDensity a b c 1

variable {nx ny : ℕ}
local notation "Pair" => (Fin nx → ℝ) × (Fin ny → ℝ)
variable (weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ)))
local notation "Live" => interlacingLiveSet weak J I
local notation "Terminal" => interlacingLiveSet weak I I
local notation "q" => fun (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ℝ≥0) (x z : Pair) =>
  diffusionBlockDensity rank (p t) (Q t) (phat t) mhat x.1 z.1 x.2 z.2

/-- The literal terminal density with its interior indicator is jointly
Borel in elapsed time, start, and terminal location. -/
theorem measurable_actualTwoRegularBlockTerminalDensity_joint (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) :
    Measurable (fun w : (ScalarPositiveTime × Live) × Pair =>
      F.actualTwoRegularBlockTerminalDensity hlu hNull Lb hb R G hc weak rank w.1.1 w.1.2 w.2) := by
  let f (tx : ScalarPositiveTime × Live) (z : Pair) : ℝ :=
    Set.indicator Terminal (q rank tx.1.val tx.2.val) z
  have hm : Measurable (Function.uncurry f) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro z
      by_cases hz : z ∈ Terminal
      · let e (tx : ScalarPositiveTime × Live) : ℝ × Pair × Pair :=
          ((tx.1.val : ℝ),tx.2.val,z)
        have he : Continuous e :=
          (NNReal.continuous_coe.comp (continuous_subtype_val.comp continuous_fst)).prodMk
            ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const)
        have hC := (F.actualTwoRegularBlockDensity_continuousOn_positive hlu hNull Lb hb R G hc rank).comp_continuous
          he (fun tx => ⟨NNReal.coe_pos.mpr tx.1.property,
            ⟨mem_univ_pi.mpr tx.2.property.2.2.1,mem_univ_pi.mpr tx.2.property.2.2.2⟩,
            ⟨mem_univ_pi.mpr hz.2.2.1,mem_univ_pi.mpr hz.2.2.2⟩⟩)
        simpa only [f,e,indicator_of_mem hz,Function.comp_def,Real.toNNReal_coe] using hC
      · simpa only [f,indicator_of_notMem hz] using
          (continuous_const : Continuous (fun _ : ScalarPositiveTime × Live => (0 : ℝ)))
    · intro tx
      exact F.measurable_actualTwoRegularBlockDensity_terminal_indicator hlu hNull Lb hb R G hc
        weak hw rank tx.1.property tx.2.val.1 tx.2.val.2 tx.2.property.2.2.2
  exact hm.ennreal_ofReal

/-- Joint positive-time realization of the block on the same live carrier. -/
def actualTwoRegularTimeBlockKernel (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) : Kernel (ScalarPositiveTime × Live) Live := by
  let : SigmaFinite (terminalInterlacingVolume weak I) := by
    unfold terminalInterlacingVolume
    infer_instance
  exact (densityKernel (terminalInterlacingVolume weak I) (fun tx : ScalarPositiveTime × Live =>
    F.actualTwoRegularBlockTerminalDensity hlu hNull Lb hb R G hc weak rank tx.1 tx.2)).comapRight
      (MeasurableEmbedding.subtype_coe (measurableSet_twoRegularBlockLiveCarrier (l := l) (u := u) weak hw))

/-- Fixing an elapsed time in the joint realization gives the checked
fixed-time transition exactly. -/
theorem actualTwoRegularTimeBlockKernel_apply (hw : IsClosed weak)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (t : ScalarPositiveTime) (x : Live) :
    F.actualTwoRegularTimeBlockKernel hlu hNull Lb hb R G hc weak hw rank (t,x) =
      F.actualTwoRegularBlockKernel hlu hNull Lb hb R G hc weak hw rank t x := by
  let : SigmaFinite (terminalInterlacingVolume weak I) := by
    unfold terminalInterlacingVolume
    infer_instance
  rw [actualTwoRegularTimeBlockKernel, actualTwoRegularBlockKernel]
  rw [Kernel.comapRight_apply, Kernel.comapRight_apply, actualTwoRegularAmbientBlockKernel]
  rw [densityKernel_apply _ (F.measurable_actualTwoRegularBlockTerminalDensity_joint hlu hNull Lb hb R G hc weak hw rank),
    densityKernel_apply _ (F.measurable_actualTwoRegularBlockTerminalDensity hlu hNull Lb hb R G hc weak hw rank t)]

/-- Joint measurability applies directly to the exact unequal-size
transition used for the source-law identification. -/
theorem measurable_actualTwoRegularUnequalBlockKernel {n : ℕ} :
    Measurable (fun w : ScalarPositiveTime × twoRegularUnequalBlockLiveSet l u n =>
      F.actualTwoRegularUnequalBlockKernel hlu hNull Lb hb R G hc w.1 w.2) := by
  let s : Set ((Fin (n+1) → ℝ) × (Fin n → ℝ)) := {z | unequalInterlaces z.1 z.2}
  let rank : Matrix (Fin (n+1)) (Fin n) ℝ := fun i j => if i.val ≤ j.val then 1 else 0
  let κ := F.actualTwoRegularTimeBlockKernel hlu hNull Lb hb R G hc s (isClosed_unequalInterlacing n) rank
  have hEq (w : ScalarPositiveTime × twoRegularUnequalBlockLiveSet l u n) :
      κ w = F.actualTwoRegularUnequalBlockKernel hlu hNull Lb hb R G hc w.1 w.2 :=
    F.actualTwoRegularTimeBlockKernel_apply hlu hNull Lb hb R G hc s
      (isClosed_unequalInterlacing n) rank w.1 w.2
  have hFun : (fun w : ScalarPositiveTime × twoRegularUnequalBlockLiveSet l u n =>
      F.actualTwoRegularUnequalBlockKernel hlu hNull Lb hb R G hc w.1 w.2) = ⇑κ :=
    funext (fun w => (hEq w).symm)
  rw [hFun]
  exact Kernel.measurable _

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
