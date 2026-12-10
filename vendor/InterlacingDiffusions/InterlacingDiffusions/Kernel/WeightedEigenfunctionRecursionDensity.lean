module

public import InterlacingDiffusions.Kernel.WeightedEigenfunctionRecursionDoob
public import InterlacingDiffusions.Kernel.IndependentTilt

/-! A literal scalar Doob density conjugacy supplies the actual row
Doob law, by determinant scaling and equality of subtype measures. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace InterlacingDiffusions

/-- A density conjugacy on an actual subtype is the Doob kernel law.
Only densities on the supported carrier are compared. -/
theorem doobKernelLaw_of_subtype_density {E : Type*} [MeasurableSpace E]
    {S : Set E} (hS : MeasurableSet S) (μ : Measure E) (hμ : ∀ᵐ y∂μ, y∈S)
    (P Q : Kernel S S) [IsSFiniteKernel P] (η : ℝ≥0∞) (H : S → ℝ≥0∞)
    (hH : Measurable H) (d dH : S → E → ℝ≥0∞) (hd : ∀ a, Measurable (d a))
    (hP : ∀ a, (P a).map Subtype.val=μ.withDensity (d a))
    (hQ : ∀ a, (Q a).map Subtype.val=μ.withDensity (dH a))
    (hD : ∀ a y : S, dH a y.val=(η⁻¹*H y/H a)*d a y.val) :
    DoobKernelLaw P Q η H := by
  let e : MeasurableEmbedding (Subtype.val : S → E) := MeasurableEmbedding.subtype_coe hS
  obtain ⟨g,hg,hge⟩ := e.exists_measurable_extend hH (fun _ => ⟨0⟩)
  refine ⟨?_⟩
  apply Kernel.ext
  intro a
  apply e.map_injective
  rw [hQ a]
  have hw : (fun y : S => η⁻¹*H y/H a)=(fun y => η⁻¹*g y/H a) ∘ Subtype.val := by
    funext y
    exact congrArg (fun z => η⁻¹*z/H a) (congrFun hge y).symm
  have hwM : Measurable (fun y : E => η⁻¹*g y/H a) := (measurable_const.mul hg).div_const _
  rw [hTransform,weightedKernel,Kernel.withDensity_apply _ (measurable_weight hH hH η⁻¹),hw]
  rw [map_withDensity_observable (P a) (Subtype.val : S → E)
    (fun y : E => η⁻¹*g y/H a) measurable_subtype_coe hwM,hP a]
  rw [← withDensity_mul _ (hd a) hwM]
  apply withDensity_congr_ae
  filter_upwards [hμ] with y hy
  have he : g y=H ⟨y,hy⟩ := congrFun hge ⟨y,hy⟩
  rw [hD a ⟨y,hy⟩]
  dsimp only [Pi.mul_apply]
  rw [he]
  ac_rfl

/-- ENNReal form of the literal scalar Doob determinant scaling. -/
theorem ofReal_determinant_scalarDoob {n : ℕ} (p : ℝ → ℝ → ℝ)
    (h : ℝ → ℝ) (η : ℝ) (hη : 0<η) (x y : Fin n → ℝ)
    (hx : ∀ i, 0<h (x i)) (hy : ∀ i, 0<h (y i)) :
    ENNReal.ofReal (Matrix.of (fun i j => η⁻¹*h (y j)/h (x i)*p (x i) (y j))).det=
      (((ENNReal.ofReal η)^n)⁻¹*(∏ j, ENNReal.ofReal (h (y j)))/(∏ i, ENNReal.ofReal (h (x i))))*
        ENNReal.ofReal (Matrix.of (fun i j => p (x i) (y j))).det := by
  have hxP : 0<∏ i, h (x i) := Finset.prod_pos fun i _ => hx i
  have hyP : 0<∏ i, h (y i) := Finset.prod_pos fun i _ => hy i
  have hc : 0≤(η⁻¹)^n*(∏ j, h (y j))/(∏ i, h (x i)) := by positivity
  rw [determinant_scalarDoob,ENNReal.ofReal_mul hc,ENNReal.ofReal_div_of_pos hxP,
    ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hη.le) n),
    ENNReal.ofReal_pow (inv_nonneg.mpr hη.le),ENNReal.ofReal_inv_of_pos hη,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (hy i).le),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (hx i).le),ENNReal.inv_pow]

end InterlacingDiffusions
