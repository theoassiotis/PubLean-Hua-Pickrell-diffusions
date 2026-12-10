module

public import InterlacingDiffusions.Analysis.ScalarAffineBackwardJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularARowJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularBlockFormula
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularCRowJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReverseAbsorbedClosedCDF

/-! Actual determinant rows for opposite unequal sizes with two regular
absorbing primal endpoints. The autonomous lower row reflects at both
walls. The upper reflection uses the true derivative at its moving
contact, including when the contact lies at a physical endpoint. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1100000

open Set Matrix Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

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

local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "T" => Ioi (0 : ℝ)
local notation "O" => Ioo ((4*l-u)/3) ((4*u-l)/3)
local notation "Even" => Ioo (2*l-u) (2*u-l)
local notation "mid" => ((l+u)/2)
local notation "m" => scalarSpeedDensity E.diffusion E.drift mid 1
local notation "mhat" => scalarSpeedDensity a b mid 1
local notation "aRow" => closedActualDualDensity G hNull hc hk
local notation "bRow" => (fun (y : I) (t x : ℝ) => F.reverseAbsorbedRealCDF t.toNNReal (projIcc l u hlu.le x) y)
local notation "cRow" => F.reverseAbsorbedCEntry hlu hNull L hb R
local notation "dRow" => F.reflectedLebesgueDensity hlu hNull L hb R

include hlu in
private theorem reverseAbsorbed_speed_eq {x : ℝ} (hx : x ∈ J) : m x = mhat x := by
  have hm : mid ∈ J := ⟨by linarith,by linarith⟩
  rw [scalarSpeedDensity,scalarSpeedDensity,E.diffusion_eq hx,E.scaleDensity_eq hm hx]

private theorem reverseAbsorbed_blockSlope_mul_eq (y : I) (t : ℝ) (x : ℝ) :
    m y.val * F.reverseAbsorbedCDFStartSlope hlu hNull L hb R y t x =
      -m x * dRow t.toNNReal x y.val := by
  rw [reflectedLebesgueDensity,reverseAbsorbedCDFStartSlope,reverseAbsorbed_speed_eq hlu
    (Ioo_subset_Icc_self y.property)]
  ring

variable {nx ny : ℕ}
local notation "ι" => Fin nx ⊕ Fin ny

local notation "M" => F.reverseAbsorbedBlockMatrix hlu hNull L hb R G hc hk

include G hc hk in
/-- Combine the four row continuations on the same open chart. The
boundary hypotheses concern the actual normalized C row and are read
from its scalar backward family before this construction is used. -/
private theorem exists_reverseAbsorbedBlock_joint_row_jets_of_C
    (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (C : I → ℝ → ℝ → ℝ) (QC : C12JointFamilyOn (T ×ˢ Even) C)
    (hC : ∀ z t, 0 < t → EqOn (C z t) (fun x => cRow t x z.val) J)
    (hCP : ∀ z t, 0 < t → ∀ x ∈ J, (QC.jets z).time t x =
      a x * (QC.jets z).hessian t x 1 1 + b x * (QC.jets z).space t x 1)
    (hCW : ∀ z t, 0 < t → (QC.jets z).space t l 1 = 0 ∧ (QC.jets z).space t u 1 = 0) :
    ∃ K : (ι → I) → ι → ℝ → ℝ → ι → ℝ,
      (∀ z i j t w, 0 < t → (∀ r, w r ∈ J) →
        K z i t (w i) j = M rank t w z i j) ∧
      ∃ jets : ∀ i j, C12JointFamilyOn (T ×ˢ O) (fun z t x => K z i t x j),
        (∀ z i j t x, 0 < t → x ∈ J → ((jets i j).jets z).time t x =
          E.diffusion x * ((jets i j).jets z).hessian t x 1 1 +
          Sum.elim (fun _ : Fin nx => E.dualDrift) (fun _ : Fin ny => E.drift) i x *
            ((jets i j).jets z).space t x 1) ∧
        (∀ z (i : Fin nx) (j : Fin ny) k t x, 0 < t → x ∈ J →
          ((jets (.inl i) k).jets z).space t x 1 = -m x * K z (.inr j) t x k) ∧
        (∀ z (i : Fin ny) j t, 0 < t →
          ((jets (.inr i) j).jets z).space t l 1 = 0 ∧ ((jets (.inr i) j).jets z).space t u 1 = 0) := by
  have hCint (z : I) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ I) : C z t x =
      diffusionTerminalC (actualLifetimeRegularDensity G (dualInteriorRegular (E := E)) hNull hc hk t.toNNReal)
        mhat x z.val :=
    (hC z t ht (Ioo_subset_Icc_self hx)).trans
      (F.reverseAbsorbedCEntry_eq_diffusionTerminalC hlu hNull L hb R G hc hk ht ⟨x,hx⟩ z)
  obtain ⟨A,hA,QA,hAP,hAX,_⟩ := exists_reverseAbsorbedA_closed_backward_jets_of_C G hlu hNull hc hk C QC hCint
  obtain ⟨QB,hBP⟩ := F.exists_reverseAbsorbedRealCDF_closed_joint_backward_jets hlu hNull L hb R G hc hk
  obtain ⟨QD,hDW,hDP⟩ := F.exists_reverseAbsorbedD_even_jointC12 hlu hNull L hb R
  let B₀ (z : I) (t x : ℝ) := twoWallScalarC12Continuation l u (bRow z t) x
  let D₀ (z : I) (t x : ℝ) := twoWallNeumannEven l u (fun r w => dRow r.toNNReal w z.val) t x
  have hD (z : I) (t : ℝ) {x : ℝ} (hx : x ∈ J) : D₀ z t x = dRow t.toNNReal x z.val :=
    twoWallNeumannEven_eq_of_mem _ hx
  have hB (z : I) (t : ℝ) {x : ℝ} (hx : x ∈ J) : B₀ z t x = bRow z t x :=
    twoWallScalarC12Continuation_eq_of_mem _ hx
  have hSub : T ×ˢ O ⊆ T ×ˢ Even := by
    intro z hz
    exact ⟨hz.1,by constructor <;> linarith [hz.2.1,hz.2.2]⟩
  have hm : ContinuousOn (fun v : (ℝ × ℝ) × I => m v.2.val) ((T ×ˢ O) ×ˢ univ) :=
    (E.regular.speedDensity_continuousOn (mem_univ mid) one_pos).comp
      (continuous_subtype_val.comp continuous_snd).continuousOn (fun _ _ => mem_univ _)
  let BJ (k : ℝ) : C12JointFamilyOn (T ×ˢ O) (fun z t x => m z.val * (B₀ z t x - k)) :=
    ⟨fun z => (QB.jets z).scalarAffine (m z.val) k,hm.mul (QB.value.sub continuousOn_const),
      hm.mul QB.time,hm.smul QB.space,hm.smul QB.hessian⟩
  let K (z : ι → I) (i : ι) (t x : ℝ) (j : ι) : ℝ :=
    match i,j with
    | .inl i,.inl j => A (z (.inl j)) t x
    | .inl i,.inr j => m (z (.inr j)).val * (B₀ (z (.inr j)) t x - rank i j)
    | .inr i,.inl j => C (z (.inl j)) t x
    | .inr i,.inr j => D₀ (z (.inr j)) t x
  have hK (z : ι → I) (i j : ι) (t : ℝ) (w : ι → ℝ) (ht : 0 < t) (hw : ∀ r, w r ∈ J) :
      K z i t (w i) j = M rank t w z i j := by
    cases i <;> cases j
    · exact hA _ t ht (hw _)
    · dsimp [K,reverseAbsorbedBlockMatrix]
      rw [hB _ t (hw _)]
    · exact hC _ t ht (hw _)
    · exact hD _ t (hw _)
  let jets (i j : ι) : C12JointFamilyOn (T ×ˢ O) (fun z t x => K z i t x j) := by
    cases i with
    | inl i =>
      cases j with
      | inl j => exact QA.comp_terminal (fun z : ι → I => z (.inl j)) (continuous_apply _)
      | inr j => exact (BJ (rank i j)).comp_terminal (fun z : ι → I => z (.inr j)) (continuous_apply _)
    | inr i =>
      cases j with
      | inl j => exact (QC.mono hSub).comp_terminal (fun z : ι → I => z (.inl j)) (continuous_apply _)
      | inr j => exact (QD.mono hSub).comp_terminal (fun z : ι → I => z (.inr j)) (continuous_apply _)
  refine ⟨K,hK,jets,?_,?_,?_⟩
  · intro z i j t x ht hx
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hAP (z (.inl j)) t ht x hx
      | inr j =>
        let q := QB.jets (z (.inr j))
        change m (z (.inr j)).val * q.time t x =
          E.diffusion x * (m (z (.inr j)).val * q.hessian t x 1 1) +
            E.dualDrift x * (m (z (.inr j)).val * q.space t x 1)
        rw [show q.time t x = E.diffusion x * q.hessian t x 1 1 + E.dualDrift x * q.space t x 1 from
          (hBP (z (.inr j)) t ht x hx).1]
        ring
    | inr i =>
      rw [E.diffusion_eq hx]
      cases j with
      | inl j =>
        change (QC.jets (z (.inl j))).time t x = _
        simpa only [jets,C12JointFamilyOn.comp_terminal,C12JointFamilyOn.mono,C12JetsOn.mono,
          Sum.elim_inr,E.drift_eq hx] using hCP (z (.inl j)) t ht x hx
      | inr j =>
        change (QD.jets (z (.inr j))).time t x = _
        simpa only [jets,C12JointFamilyOn.comp_terminal,C12JointFamilyOn.mono,C12JetsOn.mono,
          Sum.elim_inr,E.drift_eq hx] using hDP (z (.inr j)) t ht x hx
  · intro z i j col t x ht hx
    cases col with
    | inl col =>
      change (QA.jets (z (.inl col))).space t x 1 = -m x * C (z (.inl col)) t x
      rw [hAX (z (.inl col)) t ht x hx,neg_mul]
    | inr col =>
      change m (z (.inr col)).val * (QB.jets (z (.inr col))).space t x 1 =
        -m x * D₀ (z (.inr col)) t x
      rw [(hBP (z (.inr col)) t ht x hx).2,hD _ t hx]
      exact F.reverseAbsorbed_blockSlope_mul_eq hlu hNull L hb R (z (.inr col)) t x
  · intro z i j t ht
    cases j with
    | inl j => exact hCW (z (.inl j)) t ht
    | inr j => exact hDW (z (.inr j)) t ht

include G hc hk in
/-- All entries of the literal regular block have genuine joint backward
jets up to the endpoint, with the two types of reflection cancellation. -/
theorem exists_reverseAbsorbedBlock_joint_row_jets
    (rank : Matrix (Fin nx) (Fin ny) ℝ) :
    ∃ K : (ι → I) → ι → ℝ → ℝ → ι → ℝ,
      (∀ z i j t w, 0 < t → (∀ r, w r ∈ J) →
        K z i t (w i) j = M rank t w z i j) ∧
      ∃ jets : ∀ i j, C12JointFamilyOn (T ×ˢ O) (fun z t x => K z i t x j),
        (∀ z i j t x, 0 < t → x ∈ J → ((jets i j).jets z).time t x =
          E.diffusion x * ((jets i j).jets z).hessian t x 1 1 +
          Sum.elim (fun _ : Fin nx => E.dualDrift) (fun _ : Fin ny => E.drift) i x *
            ((jets i j).jets z).space t x 1) ∧
        (∀ z (i : Fin nx) (j : Fin ny) k t x, 0 < t → x ∈ J →
          ((jets (.inl i) k).jets z).space t x 1 = -m x * K z (.inr j) t x k) ∧
        (∀ z (i : Fin ny) j t, 0 < t →
          ((jets (.inr i) j).jets z).space t l 1 = 0 ∧ ((jets (.inr i) j).jets z).space t u 1 = 0) := by
  obtain ⟨QC,hCW,hCP⟩ := F.exists_reverseAbsorbedC_even_jointC12 hlu hNull L hb R
  apply F.exists_reverseAbsorbedBlock_joint_row_jets_of_C hlu hNull L hb R G hc hk rank _ QC
      (fun z t _ x hx => twoWallNeumannEven_eq_of_mem _ hx) hCP hCW

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
