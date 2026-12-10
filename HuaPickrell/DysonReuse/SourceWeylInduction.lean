module

/- Inductive Weyl integration calculation.
This module concerns static finite-dimensional entry-volume and spectral identities. -/

public import HuaPickrell.DysonReuse.SourceWeylTonelli

/-! Ordered entry-volume Weyl induction for a strict diagonal source.
Only the scalar exponential interlacing-box identity is retained as an
explicit local theorem parameter. Border disintegration, class invariance,
all chamber supports and Tonelli interchanges are proved. -/

@[expose] public section
open Set Filter MeasureTheory Matrix CauchyMoments InterlacingDiffusions
open scoped ENNReal BigOperators
namespace HuaPickrell.DysonReuse
noncomputable section

theorem lintegral_denseSourceTilt_eq_ordered_spectral_of_box
    (hBox : denseWegnerExponentialBoxInput) (N : ℕ)
    (b : Fin N → ℝ) (hb : StrictMono b)
    (F : HermitianMatrix N → ℝ≥0∞) (hF : Measurable F) (hclass : HermitianClassFunction F) :
    (∫⁻ H, denseSourceTilt b H*F H ∂hermitianEntryMeasure N) =
      ENNReal.ofReal (denseSourceWeylConstant N)*
        ∫⁻ x : Fin N → ℝ in ascendingChamber N,
          denseSourceWeylWeight b x*F (hermitianDiagonal x) := by
  induction N with
  | zero =>
    simpa [denseSourceTilt,denseSourceWeylWeight,denseSourceWeylConstant,
      eigenvalueVandermonde,exponentialDet,cauchyOrderedAngularConstant_zero] using
      lintegral_hermitianEntryMeasure_zero F
  | succ n ih =>
    let tail := fun i : Fin n => b i.succ
    let β := b 0
    let q := denseSourceScalarTilt β
    let B := denseWeylWeightedBorderIntegral q F
    let D := fun x : Fin n → ℝ => ENNReal.ofReal (exponentialDet tail x/eigenvalueVandermonde tail)
    let W := fun x : Fin n → ℝ => denseSourceScalarTilt (-β) (∑ i,x i)*D x
    let G := fun lam : Fin (n+1) → ℝ => ENNReal.ofReal (eigenvalueVandermonde lam)*
      (denseSourceScalarTilt β (∑ j,lam j)*F (hermitianDiagonal lam))
    have htail : StrictMono tail := fun i j hij => hb (Fin.succ_lt_succ_iff.mpr hij)
    have hq : Measurable q := measurable_denseSourceScalarTilt β
    have hB : Measurable B := measurable_denseWeylWeightedBorderIntegral hq hF
    have hBclass : HermitianClassFunction B := denseWeylWeightedBorderIntegral_classFunction q hclass
    have hD : Measurable D := by unfold D exponentialDet; fun_prop
    have hW : Measurable W := by
      apply Measurable.mul _ hD
      exact (measurable_denseSourceScalarTilt (-β)).comp (by fun_prop)
    have hdiag : Measurable (fun lam : Fin (n+1) → ℝ => F (hermitianDiagonal lam)) :=
      hF.comp (measurable_hermitianDiagonal (n+1))
    have hG : Measurable G :=
      (continuous_eigenvalueVandermonde (n+1)).measurable.ennreal_ofReal.mul
        (((measurable_denseSourceScalarTilt β).comp (by fun_prop)).mul hdiag)
    have hStep (x : Fin n → ℝ) (hx : StrictMono x) :
        denseSourceWeylWeight tail x*B (hermitianDiagonal x) =
          (ENNReal.ofReal Real.pi)^n*
            ∫⁻ lam in {lam : Fin (n+1) → ℝ | x ∈ interlacingBox lam},W x*G lam := by
      rw [denseSourceWeylWeight_factor tail x hx]
      have hborder := reduced_denseWeylWeightedBorderIntegral_diagonal_eq_spectral
        q hq F hF hclass x hx
      calc
        _ = (ENNReal.ofReal (eigenvalueVandermonde x)*B (hermitianDiagonal x))*D x := by
          dsimp only [D]
          ac_rfl
        _ = ((ENNReal.ofReal Real.pi)^n*
            ∫⁻ lam in {lam : Fin (n+1) → ℝ | x ∈ interlacingBox lam},
              ENNReal.ofReal (eigenvalueVandermonde lam)*
                (q ((∑ j,lam j)-(∑ i,x i))*F (hermitianDiagonal lam)))*D x := by rw [hborder]
        _ = (ENNReal.ofReal Real.pi)^n*
            ∫⁻ lam in {lam : Fin (n+1) → ℝ | x ∈ interlacingBox lam},
              D x*(ENNReal.ofReal (eigenvalueVandermonde lam)*
                (q ((∑ j,lam j)-(∑ i,x i))*F (hermitianDiagonal lam))) := by
          rw [lintegral_const_mul' _ _ (show D x ≠ ⊤ from ENNReal.ofReal_ne_top)]
          ac_rfl
        _ = _ := by
          congr 1
          apply lintegral_congr
          intro lam
          dsimp only [q]
          rw [denseSourceScalarTilt_sub]
          dsimp only [W,G]
          ac_rfl
    have hLast (lam : Fin (n+1) → ℝ) (hlam : StrictMono lam) :
        (∫⁻ x : Fin n → ℝ in interlacingBox lam,W x)*G lam =
          denseSourceWeylWeight b lam*F (hermitianDiagonal lam) := by
      have hh := hBox n b hb lam hlam
      change (∫⁻ x : Fin n → ℝ in interlacingBox lam,
        denseSourceScalarTilt (-β) (∑ i,x i)*D x)=
          denseSourceScalarTilt (-β) (∑ j,lam j)*
            ENNReal.ofReal (exponentialDet b lam/eigenvalueVandermonde b) at hh
      rw [hh,denseSourceWeylWeight_factor b lam hlam]
      dsimp only [G]
      calc
        _ = (denseSourceScalarTilt β (∑ j,lam j)*denseSourceScalarTilt (-β) (∑ j,lam j))*
            (ENNReal.ofReal (eigenvalueVandermonde lam)*
              ENNReal.ofReal (exponentialDet b lam/eigenvalueVandermonde b)*F (hermitianDiagonal lam)) := by ac_rfl
        _ = _ := by rw [denseSourceScalarTilt_mul_neg,one_mul]
    calc
      _ = ∫⁻ H, denseSourceTilt tail H*B H ∂hermitianEntryMeasure n :=
        lintegral_denseSourceTilt_border b F hF
      _ = ENNReal.ofReal (denseSourceWeylConstant n)*
          ∫⁻ x : Fin n → ℝ in ascendingChamber n,denseSourceWeylWeight tail x*B (hermitianDiagonal x) :=
        ih tail htail B hB hBclass
      _ = ENNReal.ofReal (denseSourceWeylConstant n)*
          ∫⁻ x : Fin n → ℝ in ascendingChamber n,(ENNReal.ofReal Real.pi)^n*
            ∫⁻ lam in {lam : Fin (n+1) → ℝ | x ∈ interlacingBox lam},W x*G lam := by
        congr 1
        apply setLIntegral_congr_fun (measurableSet_ascendingChamber n)
        exact hStep
      _ = ENNReal.ofReal (denseSourceWeylConstant n)*((ENNReal.ofReal Real.pi)^n*
          ∫⁻ x : Fin n → ℝ in ascendingChamber n,
            ∫⁻ lam in {lam : Fin (n+1) → ℝ | x ∈ interlacingBox lam},W x*G lam) := by
        rw [lintegral_const_mul' _ _ (by finiteness)]
      _ = ENNReal.ofReal (denseSourceWeylConstant n)*((ENNReal.ofReal Real.pi)^n*
          ∫⁻ lam : Fin (n+1) → ℝ in ascendingChamber (n+1),
            (∫⁻ x : Fin n → ℝ in interlacingBox lam,W x)*G lam) := by
        rw [lintegral_ascending_interlacing_product n W G hW hG]
      _ = ENNReal.ofReal (denseSourceWeylConstant n)*((ENNReal.ofReal Real.pi)^n*
          ∫⁻ lam : Fin (n+1) → ℝ in ascendingChamber (n+1),
            denseSourceWeylWeight b lam*F (hermitianDiagonal lam)) := by
        congr 2
        apply setLIntegral_congr_fun (measurableSet_ascendingChamber (n+1))
        exact hLast
      _ = _ := by
        rw [denseSourceWeylConstant_succ,ENNReal.ofReal_mul (pow_nonneg Real.pi_pos.le n),
          ENNReal.ofReal_pow Real.pi_pos.le]
        ac_rfl

end
end HuaPickrell.DysonReuse
