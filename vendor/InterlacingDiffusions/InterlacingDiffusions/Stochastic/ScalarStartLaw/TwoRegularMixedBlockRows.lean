module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedAEntryClosedJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedBEntryClosedJets
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularJointClosedBlock

/-! The actual four scalar blocks on the finite mixed chart for
Proposition 5.7. The primal reflects at the right and the dual at the
left. The compact stopped setup keeps the dual absorbing endpoint
outside the open test chart until the cutoff is removed. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal ProbabilityTheory Topology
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
local notation "Pdual" => Ico l u
local notation "Pos" => Ioi (0 : ℝ)
local notation "s'" => scalarScaleDensity a b mid 1
local notation "pX" => X.actualFiniteMixedDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "pY" => Y.actualFiniteMixedDensity Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "dY" => Y.actualFiniteMixedRelativeDensity Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "Q" => X.actualFiniteMixedFullCDF hNull R Dᵤ L hb hρ hNoise
local notation "C" => X.actualFiniteMixedCEntry X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "mY" => scalarSpeedDensity a A.dualDrift mid 1

/-- Evaluate the full stopped cumulative at an interior threshold.
The fallback merely supplies a real-coordinate ambient integrand. -/
def finiteMixedBlockCDF (t x z : ℝ) : ℝ :=
  if hz : z ∈ I then Q t.toNNReal x ⟨z,hz⟩ else 0

variable {nx ny : ℕ}
local notation "ι" => Fin nx ⊕ Fin ny
local notation "A₀" => fun (t x z : ℝ) => pX t.toNNReal x z
local notation "D₀" => fun (t x z : ℝ) => pY t.toNNReal x z
local notation "B₀" => finiteMixedBlockCDF X Dᵤ hNull R L hb hρ hNoise

/-- The literal four blocks on real starts and terminal coordinates. -/
def finiteMixedBlockMatrix (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (t : ℝ) (w z : ι → ℝ) : Matrix ι ι ℝ :=
  closedProductBlockMatrix rank A₀ B₀ C D₀ s' t w z

/-- The same physical blocks evaluated a row at a time. -/
def finiteMixedBlockRows (rank : Matrix (Fin nx) (Fin ny) ℝ) (z : ι → I)
    (i : ι) (t x : ℝ) (j : ι) : ℝ :=
  finiteMixedBlockMatrix X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
    rank t (fun _ => x) (fun k => (z k).val) i j

/-- The signed determinant integrated against its actual terminal test. -/
def finiteMixedProductBlockTest (μ : Measure (ι → ℝ)) (rank : Matrix (Fin nx) (Fin ny) ℝ)
    (f : (ι → ℝ) → ℝ) (t : ℝ) (w : ι → ℝ) : ℝ :=
  ∫ z, f z * (finiteMixedBlockMatrix X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
    rank t w z).det ∂μ

local notation "actualRows" => finiteMixedBlockRows X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "physical" => Sum.elim (fun _ : Fin nx => J) (fun _ : Fin ny => Pdual)

include F in
/-- The actual stopped finite-mixed determinant has genuine joint row
jets. At a moving X/Y contact its X derivative is the Y row times
negative primal scale, including at a simultaneous left-wall contact. -/
theorem exists_finiteMixedBlock_joint_row_jets (rank : Matrix (Fin nx) (Fin ny) ℝ) :
    ∃ O : ι → Set ℝ, (∀ i, IsOpen (O i)) ∧ (∀ i, physical i ⊆ O i) ∧
      ∃ K : (ι → I) → ι → ℝ → ℝ → ι → ℝ,
        (∀ z i j t x, 0 < t → x ∈ physical i → K z i t x j = actualRows rank z i t x j) ∧
        ∃ Jets : ∀ i j, C12JointFamilyOn (Pos ×ˢ O i) (fun z t x => K z i t x j),
          (∀ z i j t x, 0 < t → x ∈ physical i →
            ((Jets i j).jets z).time t x =
              a x * ((Jets i j).jets z).hessian t x 1 1 +
              (Sum.elim (fun _ : Fin nx => b) (fun _ : Fin ny => A.dualDrift) i) x *
                ((Jets i j).jets z).space t x 1) ∧
          (∀ z (i : Fin nx) (j : Fin ny) k t x, 0 < t → x ∈ Pdual →
            ((Jets (.inl i) k).jets z).space t x 1 = -(s' x) * K z (.inr j) t x k) ∧
          (∀ z (i : Fin nx) k t, 0 < t → ((Jets (.inl i) k).jets z).space t u 1 = 0) ∧
          (∀ z (j : Fin ny) k t, 0 < t → ((Jets (.inr j) k).jets z).space t l 1 = 0) := by
  let OX := Ioo (2*l-u) (2*u-l)
  let OY := mixedNeumannStartInterval true l u
  let O : ι → Set ℝ := Sum.elim (fun _ => OX) (fun _ => OY)
  have hOX : IsOpen OX := isOpen_Ioo
  have hOY : IsOpen OY := mixedNeumannStartInterval_isOpen true l u
  have hJX : J ⊆ OX := fun _ hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hJY : Pdual ⊆ OY := fun _ hx => ⟨by linarith [hx.1],hx.2⟩
  have hYP (x : ℝ) (hx : x ∈ Pdual) : x ∈ J := ⟨hx.1,hx.2.le⟩
  obtain ⟨Af,hA,JA,hAP,_,hAR⟩ := X.exists_actualFiniteMixedAEntry_closed_backward_jets
    X₀ hlu hNull R Dᵤ L hb hρ hNoise
  obtain ⟨U,hU,JU,hUP,_,hUR⟩ := F.exists_actualFiniteMixedFullCDF_closed_backward_jets
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
  have hc : mid ∈ I := ⟨by linarith,by linarith⟩
  have hmc : Continuous (fun z : I => s' z.val) :=
    (R.scaleDensity_continuousOn hc 1).comp_continuous continuous_subtype_val (fun z => z.property)
  let Bf (shift : ℝ) (z : I) (t x : ℝ) := s' z.val * (U z t x-shift)
  let JB (shift : ℝ) : C12JointFamilyOn (Pos ×ˢ OX) (Bf shift) := JU.scalarAffine_terminal _ hmc shift
  have hBP (shift : ℝ) (z : I) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ J) :
      ((JB shift).jets z).time t x = a x * ((JB shift).jets z).hessian t x 1 1 +
        b x * ((JB shift).jets z).space t x 1 := by
    simp only [JB,C12JointFamilyOn.scalarAffine_terminal,C12JetsOn.scalarAffine,
      _root_.smul_apply,smul_eq_mul]
    rw [hUP z t ht x hx]
    ring
  have hBR (shift : ℝ) (z : I) (t : ℝ) (ht : 0 < t) : ((JB shift).jets z).space t u 1 = 0 := by
    simp only [JB,C12JointFamilyOn.scalarAffine_terminal,C12JetsOn.scalarAffine,
      _root_.smul_apply,smul_eq_mul,hUR z t ht,mul_zero]
  let fold := mixedNeumannStartArgument true l u
  let Cf (z : J) (t x : ℝ) := C t (fold x) z.val
  let JC : C12JointFamilyOn (Pos ×ˢ OY) Cf :=
    X.actualFiniteMixedCEntry_even_jets X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
  have hCP (z : J) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ Pdual) :
      (JC.jets z).time t x =
        a x * (JC.jets z).hessian t x 1 1 + A.dualDrift x * (JC.jets z).space t x 1 :=
    X.actualFiniteMixedCEntry_even_jets_dual_backward X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
      z ht (hYP x hx) (hJY hx)
  have hCL (z : J) (t : ℝ) (ht : 0 < t) : (JC.jets z).space t l 1 = 0 :=
    X.actualFiniteMixedCEntry_even_jets_neumann X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise z ht
  let Drel (z : J) (t x : ℝ) := dY t.toNNReal (fold x) z.val
  let JDrel : C12JointFamilyOn (Pos ×ˢ OY) Drel :=
    Y.actualFiniteMixedRelativeDensity_even_jets Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
  let A' := A.swap Dₗ Dᵤ hlu
  have hcJ : mid ∈ J := Ioo_subset_Icc_self hc
  have hmY : ContinuousOn mY J := by
    refine ((A'.regular.speedDensity_continuousOn (mem_univ mid) one_pos).mono (subset_univ J)).congr ?_
    intro z hz
    simp only [scalarSpeedDensity,A'.diffusion_eq hz,A'.scaleDensity_eq hcJ hz]
  let Df (z : J) (t x : ℝ) := mY z.val * (Drel z t x-0)
  let JD : C12JointFamilyOn (Pos ×ˢ OY) Df :=
    JDrel.scalarAffine_terminal (fun z : J => mY z.val)
      (hmY.comp_continuous continuous_subtype_val (fun z => z.property)) 0
  have hDjets := Y.actualFiniteMixedRelativeDensity_value_timeJets_continuousOn
    Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
  have hDP (z : J) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ Pdual) :
      (JD.jets z).time t x =
        a x * (JD.jets z).hessian t x 1 1 + A.dualDrift x * (JD.jets z).space t x 1 := by
    have hP := Y.actualFiniteMixedRelativeDensity_even_joint_jets_backward
      Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise hDjets.1 hDjets.2.1 z ht (hYP x hx) (hJY hx)
    change (JDrel.jets z).time t x =
      a x * (JDrel.jets z).hessian t x 1 1 + A.dualDrift x * (JDrel.jets z).space t x 1 at hP
    simp only [JD,C12JointFamilyOn.scalarAffine_terminal,C12JetsOn.scalarAffine,
      _root_.smul_apply,smul_eq_mul]
    rw [hP]
    ring
  have hDL (z : J) (t : ℝ) (ht : 0 < t) : (JD.jets z).space t l 1 = 0 := by
    have hL := Y.actualFiniteMixedRelativeDensity_even_joint_jets_neumann
      Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise hDjets.1 hDjets.2.1 z ht
    change (JDrel.jets z).space t l 1 = 0 at hL
    simp only [JD,C12JointFamilyOn.scalarAffine_terminal,C12JetsOn.scalarAffine,
      _root_.smul_apply,smul_eq_mul,hL,mul_zero]
  let Cparam (z : I) : J := ⟨z.val,Ioo_subset_Icc_self z.property⟩
  have hPar : Continuous Cparam := continuous_subtype_val.subtype_mk _
  let K : (ι → I) → ι → ℝ → ℝ → ι → ℝ
    | z,.inl _,t,x,.inl j => Af (Cparam (z (.inl j))) t x
    | z,.inl i,t,x,.inr j => Bf (rank i j) (z (.inr j)) t x
    | z,.inr _,t,x,.inl j => Cf (Cparam (z (.inl j))) t x
    | z,.inr _,t,x,.inr j => Df (Cparam (z (.inr j))) t x
  let Jets (i j : ι) : C12JointFamilyOn (Pos ×ˢ O i) (fun z t x => K z i t x j) :=
    match i,j with
    | .inl _,.inl j => JA.comp_terminal (fun (z : ι → I) => Cparam (z (.inl j))) (hPar.comp (continuous_apply _))
    | .inl i,.inr j => (JB (rank i j)).comp_terminal (fun (z : ι → I) => z (.inr j)) (continuous_apply _)
    | .inr _,.inl j => JC.comp_terminal (fun (z : ι → I) => Cparam (z (.inl j))) (hPar.comp (continuous_apply _))
    | .inr _,.inr j => JD.comp_terminal (fun (z : ι → I) => Cparam (z (.inr j))) (hPar.comp (continuous_apply _))
  have hV (z : ι → I) (i j : ι) (t x : ℝ) (ht : 0 < t) (hx : x ∈ physical i) :
      K z i t x j = actualRows rank z i t x j := by
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hA _ t ht hx
      | inr j =>
        change s' _ * (U _ t x-rank i j) = s' _ * (B₀ t x _-rank i j)
        rw [hU _ t ht hx,finiteMixedBlockCDF,dite_eq_left (z (.inr j)).property]
    | inr i =>
      cases j with
      | inl j =>
        change C t (fold x) _ = C t x _
        rw [show fold x = x from mixedNeumannStartArgument_eq_of_mem (hYP x hx)]
      | inr j =>
        change mY _ * (dY t.toNNReal (fold x) _ - 0) = pY t.toNNReal x _
        rw [show fold x = x from mixedNeumannStartArgument_eq_of_mem (hYP x hx),sub_zero]
        rfl
  refine ⟨O,?_,?_,K,hV,Jets,?_,?_,?_,?_⟩
  · intro i
    cases i
    · exact hOX
    · exact hOY
  · intro i
    cases i
    · exact hJX
    · exact hJY
  · intro z i j t x ht hx
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hAP _ t ht x hx
      | inr j => exact hBP (rank i j) _ t ht x hx
    | inr i =>
      cases j with
      | inl j => exact hCP _ t ht x hx
      | inr j => exact hDP _ t ht x hx
  · intro z i j k t x ht hx
    rw [hV z (.inr j) k t x ht hx]
    have hxJ := hYP x hx
    have htX : (t,x) ∈ Pos ×ˢ OX := ⟨ht,hJX hxJ⟩
    have hUD := uniqueDiffOn_Icc hlu x hxJ
    cases k with
    | inl k =>
      let y := Cparam (z (.inl k))
      have hL := ((JA.jets y).scalar_hasDerivAt_space htX).hasDerivWithinAt (s := J)
      have hR := X.actualFiniteMixedAEntry_hasDerivWithinAt_of_C
        X₀ hlu hNull R Dᵤ L hb hρ hNoise (y := y.val) ht hxJ
      have hE := hL.congr_of_mem (hA y t ht).symm hxJ
      exact (hE.derivWithin hUD).symm.trans (hR.derivWithin hUD)
    | inr k =>
      let y := z (.inr k)
      let shift := rank i k
      have hL := (((JB shift).jets y).scalar_hasDerivAt_space htX).hasDerivWithinAt (s := J)
      have hR := ((F.actualMixedFullCDF_start_hasDerivWithinAt_closed X Y hlu Dₗ Dᵤ Y₀
        hNull R RY DY L hb LY hbY hρ hNoise X₀ (Real.toNNReal_pos.mpr ht) hxJ y).sub_const shift).const_mul (s' y.val)
      have hVf : EqOn (Bf shift y t) (fun v => s' y.val * (Q t.toNNReal v y-shift)) J := by
        intro v hv
        unfold Bf
        rw [hU y t ht hv]
      have hE := hL.congr_of_mem hVf.symm hxJ
      have hS := actualMixedDualDensity_sourceScale_symmetry Y hlu Dₗ Dᵤ Y₀ hNull RY DY LY hbY hρ hNoise
        t.toNNReal hxJ (Ioo_subset_Icc_self y.property)
      have hCoef : s' y.val * (-pY t.toNNReal y.val x) = -(s' x) * pY t.toNNReal x y.val := by
        rw [mul_neg,hS,neg_mul]
      exact (hE.derivWithin hUD).symm.trans ((hR.derivWithin hUD).trans hCoef)
  · intro z i k t ht
    cases k with
    | inl k => exact hAR _ t ht
    | inr k => exact hBR (rank i k) _ t ht
  · intro z j k t ht
    cases k with
    | inl k => exact hCL _ t ht
    | inr k => exact hDL _ t ht

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
