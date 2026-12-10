module

public import InterlacingDiffusions.Analysis.HalfTimeSpectralSeries
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedReferenceApproximation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularReflectedDensity

/-! The scalar speed series in §3.9.1 for the actual diffusion with
both regular endpoints reflected. The basis belongs to the original
reflected speed L² semigroup. -/

@[expose] public section
noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory InnerProductSpace
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {E : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind E) (hlu : l < u)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b (Ioo l u))
  (R : ScalarDiffusionRegularOn a b (Ioo l u))

local notation "J" => Icc l u
local notation "ν" => scalarSpeedMeasure a b (Ioo l u) ((l+u)/2) 1
local notation "H" => Lp ℂ 2 ν
local notation "S" => F.reflectedL2Operator hlu hNull Lb hb
local notation "K" => F.ambientReflectedTimeKernel hlu hNull Lb hb
local notation "Q" => F.reflectedRieszRow hlu hNull Lb hb R
local notation "q" => F.reflectedRelativeDensity hlu hNull Lb hb R

theorem reflectedRelativeDensity_continuous_space {t : ℝ≥0} (ht : 0 < t) :
    Continuous (uncurry (q t)) := by
  have hQ := F.reflectedRieszRow_continuous hlu hNull Lb hb R (div_pos ht (by norm_num) : 0 < t/2)
  exact Complex.continuous_re.comp ((hQ.comp continuous_fst).inner (hQ.comp continuous_snd))

/-- A real continuous eigenfunction representative evaluates to the
semigroup eigenvalue times its value at every physical start. This
also gives the evaluation at the two reflecting walls. -/
theorem reflectedRieszRow_inner_of_eigen {t : ℝ≥0} (ht : 0 < t) (x : J)
    (f : H) (φ : ℝ → ℝ) (hφ : ContinuousOn φ J)
    (hRep : (fun y => f y) =ᵐ[ν] fun y => (φ y : ℂ)) (ρ : ℝ)
    (hEigen : S t f = (ρ : ℂ) • f) :
    inner ℂ (Q t x.val) f = ((ρ*φ x.val : ℝ) : ℂ) := by
  have hc : (l+u)/2 ∈ Ioo l u := ⟨by linarith,by linarith⟩
  have hAC : volume.restrict J ≪ ν := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact volume_restrict_absolutelyContinuous_scalarSpeedMeasure R hc (by norm_num)
  have hAct := kernelL2Operator_apply_ae ν (K t)
    (F.ambientReflectedTimeKernel_mass_le_one hlu hNull Lb hb t)
    (F.ambientReflectedTimeKernel_speed_swap hlu hNull Lb hb t) f
  change (S t f : ℝ → ℂ) =ᵐ[ν] fun x => ∫ y, f y ∂K t x at hAct
  rw [hEigen] at hAct
  have hEq : (fun y => inner ℂ (Q t y) f) =ᵐ[ν] fun y => ((ρ*φ y : ℝ) : ℂ) := by
    filter_upwards [hAct,Lp.coeFn_smul (ρ : ℂ) f,hRep] with y hy hy' hRep'
    rw [F.reflectedRieszRow_eval hlu hNull Lb hb R ht,← hy,hy',
      Pi.smul_apply,smul_eq_mul,hRep',Complex.ofReal_mul]
  have hCont : Continuous (fun y => inner ℂ (Q t y) f) :=
    (F.reflectedRieszRow_continuous hlu hNull Lb hb R ht).inner continuous_const
  have hClose : J ⊆ closure (interior J) := by
    rw [interior_Icc,closure_Ioo hlu.ne]
  exact Measure.eqOn_of_ae_eq (hEq.filter_mono hAC.ae_le) hCont.continuousOn
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hφ)) hClose x.property

/-- The exact pointwise series for the actual reflected speed density. -/
theorem reflectedRelativeDensity_spectral_hasSum
    (e : HilbertBasis ℕ ℂ H) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hφ : ∀ j, ContinuousOn (φ j) J)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[ν] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (t : ℝ≥0), 0 < t → S t (e j) = (Real.exp (-lam j*(t : ℝ)) : ℂ) • e j)
    {t : ℝ≥0} (ht : 0 < t) (x y : J) :
    HasSum (fun j => Real.exp (-lam j*(t : ℝ))*φ j x.val*φ j y.val) (q t x.val y.val) :=
  hasSum_halfTimeRiesz_spectral (fun t (x : J) => Q t x.val) e (fun j x => φ j x.val) lam
    (fun j r hr z => F.reflectedRieszRow_inner_of_eigen hlu hNull Lb hb R hr z
      (e j) (φ j) (hφ j) (hRep j) _ (hEigen j r hr)) ht x y

/-- The spectral series converges uniformly on a compact square of
physical locations, including their possible reflecting endpoints. -/
theorem reflectedRelativeDensity_spectral_tendstoUniformlyOn
    (e : HilbertBasis ℕ ℂ H) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hφ : ∀ j, ContinuousOn (φ j) J)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[ν] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (t : ℝ≥0), 0 < t → S t (e j) = (Real.exp (-lam j*(t : ℝ)) : ℂ) • e j)
    {t : ℝ≥0} (ht : 0 < t) {C : Set J} (hC : IsCompact C) :
    TendstoUniformlyOn
      (fun (N : ℕ) (z : J × J) => ∑ j ∈ Finset.range N, Real.exp (-lam j*(t : ℝ)) *
        φ j z.1.val * φ j z.2.val)
      (fun z : J × J => q t z.1.val z.2.val) atTop (C ×ˢ C) := by
  have hDiag : Continuous (fun x : J => q t x.val x.val) :=
    (F.reflectedRelativeDensity_continuous_space hlu hNull Lb hb R ht).comp
      (continuous_subtype_val.prodMk continuous_subtype_val)
  exact tendstoUniformlyOn_of_spectralGramSeries
    (fun j => Real.exp (-lam j*(t : ℝ))) (fun _ => (Real.exp_pos _).le)
    (fun (j : ℕ) (z : J) => φ j z.val) (fun j => (hφ j).domRestrict)
    (fun x y => q t x.val y.val) hDiag
    (fun x y => (F.reflectedRelativeDensity_spectral_hasSum hlu hNull Lb hb R
      e φ lam hφ hRep hEigen ht x y).tendsto_sum_nat) hC

end InterlacingDiffusions.Stochastic.ScalarTwoRegularSiegmundFamily
