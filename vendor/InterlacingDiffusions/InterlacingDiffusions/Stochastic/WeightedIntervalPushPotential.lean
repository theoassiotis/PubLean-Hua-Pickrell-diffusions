module

public import InterlacingDiffusions.Stochastic.UnitDiffusionProductRule
public import InterlacingDiffusions.Reflection.IntervalPushPotential
public import InterlacingDiffusions.Analysis.ScalarDiffusionC2Extension

/-! The exact interval-push potential on a separated compact prefix. The
test observes an embedded triple in the full Brownian index set. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter
open scoped NNReal Topology BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic

/-- The interval potential uses the selected lower wall, constrained
coordinate, and upper wall, in this order. -/
def selectedIntervalPotential {I : Type*} (e : Fin 3 ↪ I)
    (v : (Unit ⊕ I) → ℝ) : ℝ :=
  intervalPushPotential (v (.inr (e 0))) (v (.inr (e 1))) (v (.inr (e 2)))

/-- A globally smooth extension can agree with the interval potential on
a neighborhood of every stopped state whose gap belongs to the fixed compact
positive gap range. -/
theorem exists_selectedIntervalPotential_extension {I : Type*} [Fintype I]
    (e : Fin 3 ↪ I) {δ D : ℝ} (hδ : 0 < δ) (hδD : δ ≤ D) :
    ∃ F : ((Unit ⊕ I) → ℝ) → ℝ, ContDiff ℝ 2 F ∧
      ∀ v, v (.inr (e 2)) - v (.inr (e 0)) ∈ Icc δ D →
        F =ᶠ[𝓝 v] selectedIntervalPotential e := by
  have hi : ContDiffOn ℝ 2 (fun x : ℝ => x⁻¹) (Ioi 0) :=
    contDiffOn_id.inv (fun _ hz => (mem_Ioi.mp hz).ne')
  obtain ⟨g,hg,_,_,hgEq⟩ := exists_scalar_C2_segment_extension isOpen_Ioi hi hδD
    (fun _ h => hδ.trans_le h.1)
  let G (v : (Unit ⊕ I) → ℝ) := v (.inr (e 2)) - v (.inr (e 0))
  have hE (j : Fin 3) : ContDiff ℝ 2 (fun v : (Unit ⊕ I) → ℝ => v (.inr (e j))) :=
    contDiff_apply ℝ (fun _ => ℝ) (Sum.inr (e j))
  have hG : ContDiff ℝ 2 G := (hE 2).sub (hE 0)
  let F (v : (Unit ⊕ I) → ℝ) :=
    (v (.inr (e 1)) - v (.inr (e 0))) * (v (.inr (e 2)) - v (.inr (e 1))) * g (G v)
  have hF : ContDiff ℝ 2 F := (((hE 1).sub (hE 0)).mul ((hE 2).sub (hE 1))).mul (hg.comp hG)
  refine ⟨F,hF,?_⟩
  intro v hv
  filter_upwards [hG.continuous.continuousAt.eventually (hgEq (G v) hv)] with w hw
  simp only [F,selectedIntervalPotential,intervalPushPotential,div_eq_mul_inv,hw,G]

private theorem selectedIntervalPotential_update_lower {I : Type*} [DecidableEq I]
    (e : Fin 3 ↪ I) (v : (Unit ⊕ I) → ℝ) (u : ℝ) :
    selectedIntervalPotential e (Function.update v (.inr (e 0)) u) =
      intervalPushPotential u (v (.inr (e 1))) (v (.inr (e 2))) := by
  have h10 : e (1 : Fin 3) ≠ e 0 := fun h => (by decide : (1 : Fin 3) ≠ 0) (e.injective h)
  have h20 : e (2 : Fin 3) ≠ e 0 := fun h => (by decide : (2 : Fin 3) ≠ 0) (e.injective h)
  simp [selectedIntervalPotential,h10,h20]

private theorem selectedIntervalPotential_update_middle {I : Type*} [DecidableEq I]
    (e : Fin 3 ↪ I) (v : (Unit ⊕ I) → ℝ) (u : ℝ) :
    selectedIntervalPotential e (Function.update v (.inr (e 1)) u) =
      intervalPushPotential (v (.inr (e 0))) u (v (.inr (e 2))) := by
  have h01 : e (0 : Fin 3) ≠ e 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (e.injective h)
  have h21 : e (2 : Fin 3) ≠ e 1 := fun h => (by decide : (2 : Fin 3) ≠ 1) (e.injective h)
  simp [selectedIntervalPotential,h01,h21]

private theorem selectedIntervalPotential_update_upper {I : Type*} [DecidableEq I]
    (e : Fin 3 ↪ I) (v : (Unit ⊕ I) → ℝ) (u : ℝ) :
    selectedIntervalPotential e (Function.update v (.inr (e 2)) u) =
      intervalPushPotential (v (.inr (e 0))) (v (.inr (e 1))) u := by
  have h02 : e (0 : Fin 3) ≠ e 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (e.injective h)
  have h12 : e (1 : Fin 3) ≠ e 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (e.injective h)
  simp [selectedIntervalPotential,h02,h12]

private theorem selectedIntervalPotential_update_outside {I : Type*} [DecidableEq I]
    (e : Fin 3 ↪ I) (v : (Unit ⊕ I) → ℝ) (i : Unit ⊕ I)
    (hi : ∀ j, Sum.inr (e j) ≠ i) (u : ℝ) :
    selectedIntervalPotential e (Function.update v i u) = selectedIntervalPotential e v := by
  simp [selectedIntervalPotential,hi]

private theorem first_second_selectedIntervalPotential_eq {I : Type*} [Fintype I]
    [DecidableEq I] (e : Fin 3 ↪ I) {F : ((Unit ⊕ I) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {v : (Unit ⊕ I) → ℝ} (hV : F =ᶠ[𝓝 v] selectedIntervalPotential e)
    (i : Unit ⊕ I) (p : ℝ → ℝ)
    (hp : ∀ u, selectedIntervalPotential e (Function.update v i u) = p u) :
    vectorPartial F i v = deriv p (v i) ∧
      vectorSecondPartial F i i v = deriv (deriv p) (v i) := by
  have hc : ContinuousAt (Function.update v i) (v i) :=
    (contDiff_update 2 v i : ContDiff ℝ 2 (Function.update v i)).continuous.continuousAt
  have hc' : Tendsto (Function.update v i) (𝓝 (v i)) (𝓝 v) := by
    simpa only [ContinuousAt,Function.update_eq_self] using hc
  have he := hc'.eventually hV
  have hq : (fun u => F (Function.update v i u)) =ᶠ[𝓝 (v i)] p := by
    filter_upwards [he] with u hu
    exact hu.trans (hp u)
  exact ⟨(vectorPartial_eq_deriv_update F (hF.differentiable (by norm_num)) v i).trans
    hq.deriv_eq, (vectorSecondPartial_diag_eq_deriv_deriv_update F hF v i).trans
    hq.deriv.deriv_eq⟩

/-- A local extension counts the two genuine contacts with coefficients
`+1` and `-1`, respectively. -/
theorem selectedIntervalPotential_middle_contact {I : Type*} [Fintype I] [DecidableEq I]
    (e : Fin 3 ↪ I) {F : ((Unit ⊕ I) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {v : (Unit ⊕ I) → ℝ} (hV : F =ᶠ[𝓝 v] selectedIntervalPotential e)
    (hg : v (.inr (e 0)) < v (.inr (e 2))) :
    (v (.inr (e 1)) = v (.inr (e 0)) → vectorPartial F (.inr (e 1)) v = 1) ∧
      (v (.inr (e 1)) = v (.inr (e 2)) → vectorPartial F (.inr (e 1)) v = -1) := by
  rw [(first_second_selectedIntervalPotential_eq e hF hV (.inr (e 1)) _
    (selectedIntervalPotential_update_middle e v)).1]
  have he := deriv_intervalPushPotential_wall_contacts hg
  exact ⟨fun h => h.symm ▸ he.1,fun h => h.symm ▸ he.2⟩

private theorem selectedIntervalPotential_derivs_outside {I : Type*} [Fintype I] [DecidableEq I]
    (e : Fin 3 ↪ I) {F : ((Unit ⊕ I) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {v : (Unit ⊕ I) → ℝ} (hV : F =ᶠ[𝓝 v] selectedIntervalPotential e)
    (i : Unit ⊕ I) (hi : ∀ j, Sum.inr (e j) ≠ i) :
    vectorPartial F i v = 0 ∧ vectorSecondPartial F i i v = 0 := by
  have h := first_second_selectedIntervalPotential_eq e hF hV i
    (fun _ => selectedIntervalPotential e v) (selectedIntervalPotential_update_outside e v i hi)
  have hconst : deriv (fun _ : ℝ => selectedIntervalPotential e v) = (fun _ => 0) :=
    funext fun u => deriv_const u _
  simpa only [deriv_const,hconst] using h

/-- A derivative in any unobserved spatial coordinate vanishes locally. -/
theorem selectedIntervalPotential_partial_outside {I : Type*} [Fintype I] [DecidableEq I]
    (e : Fin 3 ↪ I) {F : ((Unit ⊕ I) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {v : (Unit ⊕ I) → ℝ} (hV : F =ᶠ[𝓝 v] selectedIntervalPotential e)
    (i : I) (hi : i ∉ Set.range e) : vectorPartial F (.inr i) v = 0 :=
  (selectedIntervalPotential_derivs_outside e hF hV (.inr i) (fun j hj =>
    hi ⟨j,Sum.inr.inj hj⟩)).1

/-- The exact potential contributes at most three inverse gaps and one
absolute drift for each of the three observed coordinates. -/
theorem selectedIntervalPotential_unitItoGenerator_lower {I : Type*} [Fintype I] [DecidableEq I]
    (e : Fin 3 ↪ I) {F : ((Unit ⊕ I) → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {v : (Unit ⊕ I) → ℝ} (hV : F =ᶠ[𝓝 v] selectedIntervalPotential e) (b : I → ℝ)
    (hl : v (.inr (e 0)) ≤ v (.inr (e 1))) (hr : v (.inr (e 1)) ≤ v (.inr (e 2)))
    (hg : v (.inr (e 0)) < v (.inr (e 2))) :
    -3 / (v (.inr (e 2))-v (.inr (e 0))) - ∑ j : Fin 3, |b (e j)| ≤
      unitItoGenerator b F v := by
  let l := v (.inr (e 0))
  let x := v (.inr (e 1))
  let r := v (.inr (e 2))
  have hdl := first_second_selectedIntervalPotential_eq e hF hV (.inr (e 0)) _
    (selectedIntervalPotential_update_lower e v)
  have hdx := first_second_selectedIntervalPotential_eq e hF hV (.inr (e 1)) _
    (selectedIntervalPotential_update_middle e v)
  have hdr := first_second_selectedIntervalPotential_eq e hF hV (.inr (e 2)) _
    (selectedIntervalPotential_update_upper e v)
  have hno (i : I) (hi : i ∉ Set.range e) :
      vectorPartial F (.inr i) v = 0 ∧ vectorSecondPartial F (.inr i) (.inr i) v = 0 := by
    apply selectedIntervalPotential_derivs_outside e hF hV
    intro j hj
    exact hi ⟨j,Sum.inr.inj hj⟩
  have ht := (selectedIntervalPotential_derivs_outside e hF hV (.inl ()) (by simp)).1
  let f (i : I) : ℝ :=
    b i * vectorPartial F (.inr i) v + (1 / 2 : ℝ) * vectorSecondPartial F (.inr i) (.inr i) v
  have hsum : (∑ i, f i) = ∑ j : Fin 3, f (e j) := by
    rw [← Finset.sum_map Finset.univ e f]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hnr : i ∉ Set.range e := by
      rintro ⟨j,rfl⟩
      exact hi (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    simp only [f,(hno i hnr).1,(hno i hnr).2,mul_zero,zero_add]
  have hAbs := deriv_intervalPushPotential_abs_le_one hl hr hg
  have hLap := intervalPushPotential_laplacian_lower hl hr hg
  have hm (b d : ℝ) (hd : |d| ≤ 1) : -|b| ≤ b*d := by
    calc
      -|b| = -(|b| * 1) := by ring
      _ ≤ -(|b| * |d|) := neg_le_neg (mul_le_mul_of_nonneg_left hd (abs_nonneg _))
      _ = -|b*d| := by rw [abs_mul]
      _ ≤ b*d := neg_abs_le _
  rw [unitItoGenerator,ht,zero_add]
  change _ ≤ ∑ i, f i
  rw [hsum,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [f,hdl.1,hdl.2,hdx.1,hdx.2,hdr.1,hdr.2]
  have hL := hm (b (e 0)) _ hAbs.2.1
  have hM := hm (b (e 1)) _ hAbs.1
  have hR := hm (b (e 2)) _ hAbs.2.2
  linarith only [hLap,hL,hM,hR]

end InterlacingDiffusions.Stochastic
