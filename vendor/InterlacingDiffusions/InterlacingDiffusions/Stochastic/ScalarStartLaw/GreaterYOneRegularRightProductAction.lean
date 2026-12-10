module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightKernelProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightKernelIdentification
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightProductTests

/-! Compactly supported tests of the literal block are continuous on the
physical start carrier and uniformly bounded by the terminal test. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall) (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerLowerN a b I c k q₀.val = ⊤)

variable {n : ℕ}
local notation "Idx" => (Fin n ⊕ Fin (n+1))
local notation "Live" => greaterYOneRegularRightLiveState n I wall
local notation "O" => rankedInteriorTerminal (greaterYFlowRankEquiv n) I
local notation "Q₀" => absorbingRightProductBlockTest X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "raw" => absorbingRightBlockDensity X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "κ" => actualGreaterYOneRegularRightAmbientBlockKernel (n := n)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "boxMeasure" => fun (l r : ℝ) => Measure.pi (fun _ : Idx => volume.restrict (Icc l r))

include D hd q₀ huv hEnd in
/-- A compact terminal test is jointly continuous in positive remaining
time and physical starts, including the moving and fixed boundary faces. -/
theorem absorbingRightProductBlockTest_continuousOn
    {H : Set (Idx → ℝ)} (hH : IsCompact H) (hHI : ∀ z ∈ H, ∀ i, z i ∈ I)
    (μ : Measure (Idx → ℝ)) (hμ : μ ≤ volume.restrict H)
    (rank : Matrix (Fin n) (Fin (n+1)) ℝ) (f : (Idx → ℝ) → ℝ) (hf : Continuous f) :
    ContinuousOn (uncurry (Q₀ μ rank f))
      (Ioi (0 : ℝ) ×ˢ univ.pi (fun _ : Idx => insert wall I)) := by
  let S := Ioi (0 : ℝ) ×ˢ univ.pi (fun _ : Idx => insert wall I)
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH
  let _ : IsFiniteMeasure μ := ⟨(hμ univ).trans_lt
    (by simpa only [Measure.restrict_apply_univ] using hH.measure_lt_top (μ := volume))⟩
  let μH : Measure H := μ.comap Subtype.val
  let _ : IsFiniteMeasure μH := isFiniteMeasure_compactSubtype μ hH
  have hRestr : μ.restrict H = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_mono hμ (ae_restrict_mem hH.measurableSet))
  let z (p : (S ×ˢ (univ : Set H) : Set ((ℝ × (Idx → ℝ)) × H))) (i : Idx) : I :=
    ⟨p.val.2.val i,hHI _ p.val.2.property i⟩
  have hz : Continuous z := continuous_pi fun i =>
    (((continuous_apply i).comp continuous_subtype_val).comp
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  let F (q : ℝ × (Idx → ℝ)) (w : H) := f w.val * raw rank q.1 q.2 w.val
  have hF : ContinuousOn (uncurry F) (S ×ˢ univ) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hRaw := continuous_absorbingRightBlockDensity_comp X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd rank
      (fun p : (S ×ˢ (univ : Set H) : Set ((ℝ × (Idx → ℝ)) × H)) => p.val.1.1)
      (fun p => p.val.1.2) z (continuous_fst.fst.comp continuous_subtype_val)
      (continuous_fst.snd.comp continuous_subtype_val) hz (fun p => p.property.1.1)
      (fun p => mem_univ_pi.mp p.property.1.2)
    exact (hf.comp (continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val))).mul hRaw
  refine (CompactParametricIntegral.continuousOn_integral μH hF).congr ?_
  intro p _
  let g (z : Idx → ℝ) := f z * raw rank p.1 p.2 z
  change (∫ z, g z ∂μ) = ∫ z : H, g z.val ∂μ.comap Subtype.val
  rw [integral_subtype_comap hH.measurableSet (f := g),hRestr]

/-- Lower collision duplicates two true determinant rows, independently
of the terminal measure or the value of the upper coordinates. -/
theorem absorbingRightProductBlockTest_eq_zero_of_lower_collision
    (μ : Measure (Idx → ℝ)) (rank : Matrix (Fin n) (Fin (n+1)) ℝ)
    (f : (Idx → ℝ) → ℝ) (t : ℝ) (w : Idx → ℝ)
    (h : ¬ Injective (fun i : Fin (n+1) => w (.inr i))) : Q₀ μ rank f t w = 0 := by
  classical
  unfold Injective at h
  push Not at h
  obtain ⟨i,j,he,hij⟩ := h
  have hz (z : Idx → ℝ) : raw rank t w z = 0 := by
    unfold absorbingRightBlockDensity
    apply Matrix.det_zero_of_row_eq (i := Sum.inr i) (j := Sum.inr j) (fun h => hij (Sum.inr.inj h))
    funext k
    cases k <;> simp [closedProductBlockMatrix,he]
  change (∫ z, f z * raw rank t w z ∂μ) = 0
  simp only [hz,mul_zero,integral_zero]

/-- Restricting the product test to its actual support leaves the
ordinary signed determinant integral unchanged. -/
theorem absorbingRightProductBlockTest_eq_box
    {l r : ℝ} {lo hi : Idx → ℝ} (hBox : ∀ i, Icc (lo i) (hi i) ⊆ Icc l r)
    (f : (Idx → ℝ) → ℝ) (hf : ∀ z ∉ Icc lo hi, f z = 0) (t : ℝ) (w : Idx → ℝ) :
    Q₀ (boxMeasure l r) (greaterYRankStep n) f t w =
      ∫ z in Icc lo hi, f z * raw (greaterYRankStep n) t w z := by
  change (∫ z, f z * raw (greaterYRankStep n) t w z ∂boxMeasure l r) = _
  dsimp only
  rw [← Measure.restrict_pi_pi,← volume_pi]
  have hsub : Icc lo hi ⊆ univ.pi (fun _ : Idx => Icc l r) :=
    fun z hz => mem_univ_pi.mpr fun i => hBox i ⟨hz.1 i,hz.2 i⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc lo hi)
    (fun z hz => mul_eq_zero_of_left (hf z hz) _),
    Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr hsub]

include D hd q₀ huv hEnd in
/-- The terminal projection gives one bound for every positive remaining
time and every live start on the entire half-open physical interval. -/
theorem exists_absorbingRightProductBlockTest_uniform_bound
    {l r : ℝ} {lo hi : Idx → ℝ} (hBox : ∀ i, Icc (lo i) (hi i) ⊆ Icc l r)
    (hRank : Icc lo hi ⊆ O) (f : (Idx → ℝ) → ℝ) (hf : Continuous f)
    (hSupp : ∀ z ∉ Icc lo hi, f z = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t > (0 : ℝ), ∀ w ∈ Live,
      ‖Q₀ (boxMeasure l r) (greaterYRankStep n) f t w‖ ≤ M := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc lo hi))
  refine ⟨max M 0,le_max_right _ _,fun t ht w hw => ?_⟩
  let s := t.toNNReal
  have ht' : (s : ℝ) = t := Real.coe_toNNReal _ ht.le
  have hs : 0 < s := Real.toNNReal_pos.mpr ht
  rw [absorbingRightProductBlockTest_eq_box X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
    hBox f hSupp,← ht',← absorbingRight_ambientBlock_integral_box X Y G R R' D D' hd hNull hc hk
    L hbd hρ hNoise q₀ u v huv hEnd hs hw hRank f hSupp]
  have hMass := actualGreaterYOneRegularRightAmbientBlockKernel_mass_le_one X Y G R R' D D' hd
    hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd hs hw
  let _ : IsFiniteMeasure (κ s w) := ⟨hMass.trans_lt ENNReal.one_lt_top⟩
  have hBound : ∀ᵐ z ∂κ s w, ‖f z‖ ≤ max M 0 := Eventually.of_forall fun z => by
    by_cases hz : z ∈ Icc lo hi
    · exact (hM z hz).trans (le_max_left _ _)
    · rw [hSupp z hz,norm_zero]
      exact le_max_right _ _
  refine (norm_integral_le_of_norm_le_const hBound).trans ?_
  have hm : (κ s w).real univ ≤ 1 := by
    simpa only [measureReal_def,ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hMass
  exact mul_le_of_le_one_right (le_max_right _ _) hm

end InterlacingDiffusions.Stochastic.ScalarStartLaw
