module

public import InterlacingDiffusions.Analysis.AnchoredClusterDeterminantBound
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerUnequalKernelIntertwining
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! An integrable detached-row terminal weight for the mixed coincidence entrance. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem lt_top_lintegral_weight_div_speed {f : ℝ → ℝ}
    (hf : Integrable f) (hfM : Measurable f) (hf₀ : 0 ≤ f)
    (m : ℝ → ℝ≥0∞) (hm : Measurable m) {S : Set ℝ} (hS : MeasurableSet S)
    (hm₀ : ∀ x ∈ S, m x ≠ 0) (hmT : ∀ x ∈ S, m x ≠ ∞) :
    (∫⁻ x, S.indicator (fun z => ENNReal.ofReal (f z) / m z) x
      ∂(volume.withDensity m)) < ∞ := by
  have hM : Measurable (S.indicator (fun z => ENNReal.ofReal (f z) / m z)) :=
    (hfM.ennreal_ofReal.div hm).indicator hS
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hM]
  refine (lintegral_mono fun x => ?_).trans_lt (lt_top_iff_ne_top.mpr
    ((lintegral_ofReal_ne_top_iff_integrable hfM.aestronglyMeasurable
      (Eventually.of_forall hf₀)).2 hf))
  change m x * S.indicator (fun z => ENNReal.ofReal (f z) / m z) x ≤ ENNReal.ofReal (f x)
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, div_eq_mul_inv, mul_left_comm, ENNReal.mul_inv_cancel (hm₀ x hx) (hmT x hx),
      mul_one]
  · rw [indicator_of_notMem hx, mul_zero]
    exact bot_le

/-- Detached terminal weight for a compact surviving tail. The integrable
derivative representative is used only on the initial lower band. Its
speed denominator cancels exactly in the scalar speed integral. -/
theorem exists_finiteMixedEqualTerminalWeight_of_density
    {a b : ℝ → ℝ} {l u c x₀ : ℝ} {n : ℕ}
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hx₀ : x₀ ∈ Ioo l c) (hcu : c < u)
    (g f : Fin (n+2) → ℝ → ℝ)
    (hg : ∀ j, ContDiffAt ℝ (n+1 : ℕ) (g j) x₀)
    (hf : ∀ j, Measurable (f j) ∧ Integrable (f j))
    (hfDer : ∀ᵐ z : ℝ, z ∈ Ioo l c → ∀ j, HasDerivAt (g j) (f j z) z)
    (hbar : (Fin (n+2) → ℝ) → ℝ≥0∞)
    (hFin : ∀ y ∈ interiorStrictChamber (Ioo l c) (n+2), hbar y ≠ ∞) :
    let m := actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1
    (∀ᵐ y ∂(volume : Measure (Fin (n+2) → ℝ)), y ∈ interiorStrictChamber (Ioo l c) (n+2) →
      ((∏ i, m (y i))*hbar y).toReal = evaluationDeterminant (fun j => deriv (g j)) y) →
    ∃ w : ℝ → ℝ≥0∞, Measurable w ∧ (∫⁻ z, w z ∂(volume.withDensity m)) < ∞ ∧
      ∃ (C : ℝ≥0) (ε : ℝ), 0 < ε ∧ Icc (x₀-ε) (x₀+ε) ⊆ Ioo l c ∧
        ∀ᵐ y ∂(volume : Measure (Fin (n+2) → ℝ)),
          y ∈ interiorStrictChamber (Ioo l c) (n+2) →
          (∀ i : Fin (n+1), |y i.succ-x₀| ≤ ε) →
          hbar y ≤ (C : ℝ≥0∞) * w (y 0) * ENNReal.ofReal (vandermonde (Fin.tail y)) := by
  intro m hDensity
  have hlu := hx₀.1.trans (hx₀.2.trans hcu)
  have hAnchor : (l+u)/2 ∈ Ioo l u := ⟨by linarith,by linarith⟩
  have hBand : Ioo l c ⊆ Ioo l u := Ioo_subset_Ioo_right hcu.le
  have hm : Measurable m := measurable_actualPhysicalDualSpeed R hAnchor 1
  have hm₀ (z : ℝ) (hz : z ∈ Ioo l c) : m z ≠ 0 := by
    change (Ioo l u).indicator (fun z => ENNReal.ofReal (scalarScaleDensity a b ((l+u)/2) 1 z)) z ≠ 0
    rw [indicator_of_mem (hBand hz)]
    exact (ENNReal.ofReal_pos.mpr (scalarScaleDensity_pos a b ((l+u)/2) one_pos z)).ne'
  have hmT (z : ℝ) : m z ≠ ∞ := actualPhysicalDualSpeed_ne_top z
  let G (z : ℝ) := ∑ j, |f j z|
  have hG₀ : 0 ≤ G := fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hGM : Measurable G := Finset.measurable_fun_sum _ fun j _ => continuous_abs.measurable.comp (hf j).1
  have hGI : Integrable G := integrable_finsetSum _ fun j _ => (hf j).2.abs
  let w : ℝ → ℝ≥0∞ := (Ioo l c).indicator (fun z => ENNReal.ofReal (G z) / m z)
  refine ⟨w,(hGM.ennreal_ofReal.div hm).indicator measurableSet_Ioo,
    lt_top_lintegral_weight_div_speed hGI hGM hG₀ m hm measurableSet_Ioo hm₀ (fun z _ => hmT z),?_⟩
  have hgd (j : Fin (n+2)) : ContDiffAt ℝ (n+1-1 : ℕ) (deriv (g j)) x₀ :=
    (hg j).derivWithin (by simp)
  obtain ⟨K,hK,δ,hδ,hDet⟩ := exists_evaluationDeterminant_le_firstRow_mul_clusterVandermonde hgd
  let ε := min δ (min ((x₀-l)/2) ((c-x₀)/2))
  have hε : 0 < ε := lt_min hδ (lt_min (by linarith [hx₀.1]) (by linarith [hx₀.2]))
  have hεd : ε ≤ δ := min_le_left _ _
  have hεl : ε ≤ (x₀-l)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεu : ε ≤ (c-x₀)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hεB : Icc (x₀-ε) (x₀+ε) ⊆ Ioo l c := by
    intro z hz
    exact ⟨by linarith [hz.1,hx₀.1],by linarith [hz.2,hx₀.2]⟩
  let speed := scalarScaleDensity a b ((l+u)/2) 1
  have hSeg : Icc (x₀-ε) (x₀+ε) ⊆ Ioo l u := hεB.trans hBand
  obtain ⟨p,hp,hMin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show x₀-ε ≤ x₀+ε by linarith))
    ((R.scaleDensity_continuousOn hAnchor 1).mono hSeg)
  let d := ENNReal.ofReal (speed p)
  have hd₀ : d ≠ 0 := (ENNReal.ofReal_pos.mpr (scalarScaleDensity_pos a b _ one_pos _)).ne'
  have hdT : d ≠ ∞ := ENNReal.ofReal_ne_top
  let c₀ := d ^ (n+1)
  have hc₀₀ : c₀ ≠ 0 := pow_ne_zero _ hd₀
  have hc₀T : c₀ ≠ ∞ := ENNReal.pow_ne_top hdT
  let C := (ENNReal.ofReal K * c₀⁻¹).toNNReal
  have hCF : ENNReal.ofReal K * c₀⁻¹ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hc₀₀)
  have hC : (C : ℝ≥0∞) = ENNReal.ofReal K * c₀⁻¹ := ENNReal.coe_toNNReal hCF
  refine ⟨C,ε,hε,hεB,?_⟩
  have hFirst : ∀ᵐ y ∂(volume : Measure (Fin (n+2) → ℝ)),
      y 0 ∈ Ioo l c → ∀ j, HasDerivAt (g j) (f j (y 0)) (y 0) := by
    have h := (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin (n+2) => (volume : Measure ℝ))
      (i := 0)).eventually hfDer
    simpa only [← volume_pi,Function.eval_apply] using h
  filter_upwards [hDensity,hFirst] with y hyDet hyFirst hy hNear
  have hyTail : StrictMono (Fin.tail y) := hy.1.comp Fin.strictMono_succ
  have hProduct (i : Fin (n+1)) : d ≤ m (y i.succ) := by
    have hI (i : Fin (n+1)) : y i.succ ∈ Icc (x₀-ε) (x₀+ε) := by
      have h := abs_le.mp (hNear i)
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    change d ≤ (Ioo l u).indicator (fun z => ENNReal.ofReal (speed z)) (y i.succ)
    rw [indicator_of_mem (hSeg (hI i))]
    exact ENNReal.ofReal_le_ofReal (hMin (hI i))
  have hTail : c₀ ≤ ∏ i : Fin (n+1), m (y i.succ) := by
    calc
      c₀ = ∏ _ : Fin (n+1), d := by simp [c₀]
      _ ≤ _ := Finset.prod_le_prod fun i _ => hProduct i
  have hB := hDet y hyTail (fun i => (hNear i).trans hεd)
  have hChange : (∑ j, |deriv (g j) (y 0)|) = G (y 0) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [(hyFirst (hy.2 0) j).deriv]
  rw [hChange] at hB
  let z := ENNReal.ofReal (vandermonde (Fin.tail y))
  have hhT : (∏ i, m (y i)) * hbar y ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.prod_ne_top fun i _ => hmT (y i)) (hFin y hy)
  have hWeighted : (∏ i, m (y i))*hbar y ≤ ENNReal.ofReal K * ENNReal.ofReal (G (y 0)) * z := by
    have hDetBound : ((∏ i, m (y i))*hbar y).toReal ≤ K*G (y 0)*vandermonde (Fin.tail y) :=
      (hyDet hy).le.trans ((le_abs_self _).trans hB)
    simpa only [ENNReal.ofReal_toReal hhT,ENNReal.ofReal_mul (mul_nonneg hK.le (hG₀ _)),
      ENNReal.ofReal_mul hK.le,z] using ENNReal.ofReal_le_ofReal hDetBound
  let a₀ := m (y 0)*c₀
  have ha₀₀ : a₀ ≠ 0 := mul_ne_zero (hm₀ _ (hy.2 0)) hc₀₀
  have ha₀T : a₀ ≠ ∞ := ENNReal.mul_ne_top (hmT _) hc₀T
  have hSmall : a₀*hbar y ≤ ENNReal.ofReal K * ENNReal.ofReal (G (y 0))*z := by
    apply le_trans _ hWeighted
    rw [Fin.prod_univ_succ]
    change (m (y 0)*c₀)*hbar y ≤ _
    gcongr
  have hInv : a₀⁻¹ = (m (y 0))⁻¹*c₀⁻¹ := ENNReal.mul_inv
    (Or.inl (hm₀ _ (hy.2 0))) (Or.inr hc₀₀)
  calc
    hbar y = a₀⁻¹*(a₀*hbar y) := by rw [← mul_assoc,ENNReal.inv_mul_cancel ha₀₀ ha₀T,one_mul]
    _ ≤ a₀⁻¹*(ENNReal.ofReal K * ENNReal.ofReal (G (y 0))*z) := by gcongr
    _ = _ := by
      rw [hC,hInv,show w (y 0) = ENNReal.ofReal (G (y 0)) / m (y 0) from indicator_of_mem (hy.2 0) _,
        div_eq_mul_inv]
      change (m (y 0))⁻¹ * c₀⁻¹ * (ENNReal.ofReal K * ENNReal.ofReal (G (y 0))*z) =
        (ENNReal.ofReal K * c₀⁻¹) * (ENNReal.ofReal (G (y 0)) * (m (y 0))⁻¹) * z
      ac_rfl

end InterlacingDiffusions.Stochastic.ScalarStartLaw
