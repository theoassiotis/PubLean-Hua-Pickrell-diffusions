module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FiniteMixedEqualTerminalWeight
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedFibreAnchorBand
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedFibreDensity

/-! The detached first-coordinate terminal majorant follows from the
literal source normalizer, its determinant, and its specified scalar jets. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped NNReal ENNReal Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- All inputs to the detached terminal bound are discharged from the
actual weighted normalizer. The first weight is integrable against the
literal dual speed used by the mixed scalar oscillation estimate. -/
theorem exists_actualFiniteMixedEqualLowerTerminalWeight
    {a b : ℝ → ℝ} {l c u x₀ : ℝ} {n : ℕ}
    (R : ScalarDiffusionRegularOn a b (Ioo l u)) (hx₀ : x₀∈Ioo l c) (hcu : c<u)
    (h : interiorStrictChamber (Ioo l u) (n+2) → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0<h y ∧ h y<∞)
    (hH : ∀ x : interiorStrictChamber (Ioo l u) (n+2),
      0<ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x ∧
      ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x<∞)
    (g : Fin (n+2) → ℝ → ℝ)
    (hDet : ∀ x : interiorStrictChamber (Ioo l u) (n+2), ENNReal.ofReal (evaluationDeterminant g x.val)=
      ScalarTwoRegularMixedSiegmundFamily.actualFiniteMixedEqualNormalizer R h x)
    (hg : ∀ j, ContDiffAt ℝ (n+1 : ℕ) (g j) x₀) :
    let m := actualPhysicalDualSpeed (Ioo l u) a b ((l+u)/2) 1
    ∃ hbar : (Fin (n+2) → ℝ) → ℝ≥0∞, Measurable hbar ∧ (∀ y, hbar y.val=h y) ∧
      ∃ w : ℝ → ℝ≥0∞, Measurable w ∧ (∫⁻ z, w z ∂(volume.withDensity m))<∞ ∧
        ∃ (C : ℝ≥0) (δ : ℝ), 0<δ ∧ Icc (x₀-δ) (x₀+δ) ⊆ Ioo l c ∧
          ∀ᵐ y ∂(volume : Measure (Fin (n+2) → ℝ)),
            y∈interiorStrictChamber (Ioo l u) (n+2) →
            Fin.tail y∈interiorStrictChamber (Ioo (x₀-δ) (x₀+δ)) (n+1) →
            hbar y≤(C : ℝ≥0∞)*w (y 0)*ENNReal.ofReal (vandermonde (Fin.tail y)) := by
  intro m
  have hlu : l<u := hx₀.1.trans (hx₀.2.trans hcu)
  obtain ⟨f,hf,hPrimitive,hfDer⟩ := exists_actualFiniteMixedEqual_primitive_on_lowerBand
    R (hx₀.1.trans hx₀.2) hcu h hh (fun y => (hPos y).1) hH g hDet
  have hDiff (j : Fin (n+2)) : ∀ᵐ z ∂(volume : Measure ℝ).restrict (Ioo l c), DifferentiableAt ℝ (g j) z := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    exact hfDer.mono fun z hz hzc => (hz hzc j).differentiableAt
  obtain ⟨hbar,hbarM,hAgree,hw,hWeightPos,hDensity⟩ := exists_equalFiniteMixed_literal_band_density
    R hlu h hh (fun y => (hPos y).1) hH g hDet ⟨hx₀.1.trans hx₀.2,hcu⟩ hDiff
  have hFin (y : Fin (n+2) → ℝ) (hy : y∈interiorStrictChamber (Ioo l c) (n+2)) : hbar y≠∞ := by
    have hyI : y∈interiorStrictChamber (Ioo l u) (n+2) :=
      ⟨hy.1,fun i => ⟨(hy.2 i).1,(hy.2 i).2.trans hcu⟩⟩
    rw [hAgree ⟨y,hyI⟩]
    exact (hPos ⟨y,hyI⟩).2.ne
  have hDensity' : ∀ᵐ y ∂(volume : Measure (Fin (n+2) → ℝ)),
      y∈interiorStrictChamber (Ioo l c) (n+2) →
        ((∏ i, m (y i))*hbar y).toReal=evaluationDeterminant (fun j => deriv (g j)) y := by
    have hd := (ae_restrict_iff' ((measurableSet_strictChamber (n+2)).inter
      (measurableSet_scalarInteriorProduct measurableSet_Ioo (n+2)))).mp hDensity
    filter_upwards [hd] with y hy hY
    exact (hy hY).trans (by rw [← Matrix.det_transpose]; rfl)
  obtain ⟨w,hw,hInt,C,δ,hδ,hSeg,hBound⟩ := exists_finiteMixedEqualTerminalWeight_of_density
    R hx₀ hcu g f hg hf hfDer hbar hFin hDensity'
  refine ⟨hbar,hbarM,hAgree,w,hw,hInt,C,δ,hδ,hSeg,?_⟩
  filter_upwards [hBound] with y hyBound hyI hyTail
  have hEnd : x₀+δ∈Ioo l c := hSeg ⟨by linarith,le_rfl⟩
  have hyBand : y∈interiorStrictChamber (Ioo l c) (n+2) := by
    refine ⟨hyI.1,?_⟩
    refine Fin.cases ?_ (fun j => ?_)
    · refine ⟨(hyI.2 0).1,?_⟩
      exact (hyI.1 (by change (0 : ℕ)<1; omega : (0 : Fin (n+2)) < (0 : Fin (n+1)).succ)).trans ((hyTail.2 0).2.trans hEnd.2)
    · exact ⟨(hyI.2 j.succ).1,(hyTail.2 j).2.trans hEnd.2⟩
  apply hyBound hyBand
  intro j
  have hlo : x₀-δ<y j.succ := (hyTail.2 j).1
  have hhi : y j.succ<x₀+δ := (hyTail.2 j).2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
