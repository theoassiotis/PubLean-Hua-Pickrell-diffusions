module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.WeightedEigenfunctionRecursionLaw

/-! Endpoint-independent algebra used by the actual regular and
nonregular source wrappers of Proposition 3.40. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open InterlacingDiffusions.Analysis
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

theorem doobKernelLaw_rows_of_scalarDensity {I : Set ℝ} (hI : IsOpen I) {n : ℕ}
    (P Q : ℝ≥0 → Kernel (interiorStrictChamber I n) (interiorStrictChamber I n))
    (hFin : ∀ t, IsFiniteKernel (P t)) (hP0 : P 0=Kernel.id) (hQ0 : Q 0=Kernel.id)
    (p ph : ℝ≥0 → ℝ → ℝ → ℝ)
    (hd : ∀ t, 0<t → ∀ x : interiorStrictChamber I n,
      Measurable (fun y => ENNReal.ofReal (determinantKernel (p t) x.val y)))
    (hP : ∀ t, 0<t → ∀ x : interiorStrictChamber I n, (P t x).map Subtype.val=
      (volume.restrict (interiorStrictChamber I n)).withDensity
        (fun y => ENNReal.ofReal (determinantKernel (p t) x.val y)))
    (hQ : ∀ t, 0<t → ∀ x : interiorStrictChamber I n, (Q t x).map Subtype.val=
      (volume.restrict (interiorStrictChamber I n)).withDensity
        (fun y => ENNReal.ofReal (determinantKernel (ph t) x.val y)))
    (h : ℝ → ℝ) (hh : ContinuousOn h I) (hpos : ∀ x∈I, 0<h x)
    (η : ℝ≥0 → ℝ) (law : ScalarDoobDensityLaw I p ph η h) (t : ℝ≥0) :
    letI := hFin t
    DoobKernelLaw (P t) (Q t) ((ENNReal.ofReal (η t))^n) (scalarChamberFactor h) := by
  letI := hFin t
  have hmH := measurable_scalarChamberFactor (n := n) h hh
  by_cases ht : t=0
  · subst t
    refine ⟨?_⟩
    simpa only [hP0,hQ0,law.eigenvalue_zero,ENNReal.ofReal_one,one_pow] using
      (hTransform_id hmH (scalarChamberFactor_positive_finite h hpos)).symm
  have ht' := pos_iff_ne_zero.mpr ht
  apply doobKernelLaw_of_subtype_density (isOpen_interiorStrictChamber hI n).measurableSet
    (volume.restrict (interiorStrictChamber I n))
    (ae_restrict_mem (isOpen_interiorStrictChamber hI n).measurableSet) _ _ _ _ hmH
    (fun x y => ENNReal.ofReal (determinantKernel (p t) x.val y))
    (fun x y => ENNReal.ofReal (determinantKernel (ph t) x.val y)) (hd t ht') (hP t ht') (hQ t ht')
  intro x y
  have he : Matrix.of (fun i j => ph t (x.val i) (y.val j))=
      Matrix.of (fun i j => (η t)⁻¹*h (y.val j)/h (x.val i)*p t (x.val i) (y.val j)) := by
    ext i j
    exact law.density_eq t ht' _ (x.property.2 i) _ (y.property.2 j)
  change ENNReal.ofReal (Matrix.of (fun i j => ph t (x.val i) (y.val j))).det=_
  rw [he]
  exact ofReal_determinant_scalarDoob (p t) h (η t) (law.eigenvalue_positive t) x.val y.val
    (fun i => hpos _ (x.property.2 i)) (fun j => hpos _ (y.property.2 j))

/-- A positive scalar correction of an actual normalizer preserves the
restored eigenrelation. The correction accounts for fixed scale conventions. -/
theorem eigenfunctionRecursion_transfer {A : Type*} [MeasurableSpace A]
    (P Q : Kernel A A) [IsSFiniteKernel P] (η γ θ : ℝ≥0∞)
    (H N F : A → ℝ≥0∞) (hH : Measurable H) (hN : Measurable N)
    (hHpf : ∀ a, 0<H a ∧ H a<∞) (hNpf : ∀ a, 0<N a ∧ N a<∞)
    (hη : 0<η ∧ η<∞) (hθ : 0<θ ∧ θ<∞)
    (hR : ∀ a, F a=θ*(H a*N a)) (law : DoobKernelLaw P Q η H)
    (he : ∀ a, ∫⁻ b, N b ∂Q a=γ*N a) :
    (∀ a, ∫⁻ b, F b ∂P a=(η*γ)*F a) ∧ ∀ a, 0<F a ∧ F a<∞ := by
  have hE := eigen_mul_of_doobKernelLaw P Q η γ H N hH hN hHpf hη law he
  constructor
  · intro a
    calc
      _ = ∫⁻ b, θ*(H b*N b) ∂P a := lintegral_congr hR
      _ = θ*(∫⁻ b, H b*N b ∂P a) := lintegral_const_mul _ (show Measurable (fun b => H b*N b) from hH.mul hN)
      _ = θ*((η*γ)*(H a*N a)) := by rw [hE a]
      _ = _ := by rw [hR a]; ac_rfl
  · intro a
    rw [hR a]
    exact ⟨ENNReal.mul_pos hθ.1.ne' (ENNReal.mul_pos (hHpf a).1.ne' (hNpf a).1.ne').ne',
      ENNReal.mul_lt_top hθ.2 (ENNReal.mul_lt_top (hHpf a).2 (hNpf a).2)⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw
