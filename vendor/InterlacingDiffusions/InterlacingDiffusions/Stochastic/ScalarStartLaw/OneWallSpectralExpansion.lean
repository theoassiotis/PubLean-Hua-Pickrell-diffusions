module

public import InterlacingDiffusions.Analysis.HalfTimeSpectralSeries
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallKernelChartDomination
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallKernelEvaluation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallKernelRieszRepresentation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularBoundaryFirstJets

/-! The scalar speed series in §3.9.1 of arXiv:1607.07182v3 for the
actual law with one regular reflecting wall. The basis and its
eigenrelations refer to the original speed-L² semigroup. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory InnerProductSpace
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  {isLower : Bool} {wall : ℝ} {W : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : (if isLower then scalarFellerUpperSigma a b I c k q₀ = ⊤
      else scalarFellerLowerSigma a b I c k q₀ = ⊤) ∨
    (if isLower then scalarFellerUpperN a b I c k q₀ = ⊤ else
      scalarFellerLowerN a b I c k q₀ = ⊤))

local notation "State" => (insert wall I : Set ℝ)
local notation "ν" => scalarSpeedMeasure a b I c k
local notation "H" => Lp ℂ 2 ν
local notation "κ" => F.realTimeKernel hNull R D L hb hρ hNoise
local notation "S" => F.l2Operator hNull R D L hb hρ hNoise hc hk

include G hc hk q₀ huv hEnd in
/-- The continuous Riesz rows of the actual continued law, extended
by zero outside the physical half-closed interval. -/
def actualOneWallRieszRow (t : ℝ≥0) (x : ℝ) : H := by
  classical
  exact if x ∈ State then
    (F.exists_realTimeKernel_rieszRows G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd).choose t x
    else 0

local notation "Q" => F.actualOneWallRieszRow G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd

theorem actualOneWallRieszRow_eq_zero_of_notMem (t : ℝ≥0) {x : ℝ} (hx : x ∉ State) :
    Q t x = 0 := by
  rw [actualOneWallRieszRow, ite_eq_right hx]

theorem actualOneWallRieszRow_indicator {t : ℝ≥0} (ht : 0 < t) (x : ℝ) (hx : x ∈ State)
    (A : Set ℝ) (hA : MeasurableSet A) (hνA : ν A ≠ ∞) :
    inner ℂ (Q t x) (indicatorConstLp 2 hA hνA (1 : ℂ)) = ((κ t x).real A : ℂ) := by
  rw [actualOneWallRieszRow, ite_eq_left hx]
  exact (F.exists_realTimeKernel_rieszRows G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd).choose_spec.1 ht x hx A hA hνA

theorem actualOneWallRieszRow_continuousOn {t : ℝ≥0} (ht : 0 < t) :
    ContinuousOn (Q t) State := by
  exact ((F.exists_realTimeKernel_rieszRows G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd).choose_spec.2 ht).congr
    (fun x hx => by rw [actualOneWallRieszRow, ite_eq_left hx])

theorem actualOneWallRieszRow_integral {t : ℝ≥0} (ht : 0 < t) (x : ℝ) (hx : x ∈ State)
    (f : H) :
    Integrable (fun y => f y) (κ t x) ∧
      inner ℂ (Q t x) f = ∫ y, f y ∂κ t x :=
  rieszEvaluation_integral (F.realTimeKernel_absolutelyContinuous_speed_of_positive
    R D hNull L hb hρ hNoise hc hk ht x) (Q t x) f
    (F.actualOneWallRieszRow_indicator G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd ht x hx)

/-- The scalar kernel's continuous Gram density relative to speed.
The wall is a valid evaluation point in either argument. -/
def actualOneWallRelativeDensity (t : ℝ≥0) (x y : ℝ) : ℝ :=
  halfTimeRieszDensity ν (Q (t/2)) x y

local notation "q" => F.actualOneWallRelativeDensity G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd

theorem actualOneWallRelativeDensity_symm (t : ℝ≥0) (x y : ℝ) :
    q t x y = q t y x :=
  halfTimeRieszDensity_symm ν (Q (t/2)) x y

theorem actualOneWallRelativeDensity_eq_zero_of_notMem (t : ℝ≥0) {x y : ℝ}
    (h : x ∉ State ∨ y ∉ State) : q t x y = 0 := by
  rcases h with hx | hy
  · simp [actualOneWallRelativeDensity,halfTimeRieszDensity,
      F.actualOneWallRieszRow_eq_zero_of_notMem G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd _ hx]
  · simp [actualOneWallRelativeDensity,halfTimeRieszDensity,
      F.actualOneWallRieszRow_eq_zero_of_notMem G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd _ hy]

theorem actualOneWallRelativeDensity_nonneg {t : ℝ≥0} (ht : 0 < t) (x y : ℝ) :
    0 ≤ q t x y := by
  by_cases hx : x ∈ State
  · by_cases hy : y ∈ State
    · have hs : 0 < t/2 := div_pos ht (by norm_num)
      exact halfTimeRieszDensity_nonneg ν (κ (t/2))
        (F.realTimeKernel_absolutelyContinuous_speed_of_positive R D hNull L hb hρ hNoise hc hk hs)
        (Q (t/2)) (F.actualOneWallRieszRow_indicator G R D hNull hc hk L hb hρ hNoise
          q₀ u v huv hEnd hs) hx hy
    · rw [F.actualOneWallRelativeDensity_eq_zero_of_notMem G R D hNull hc hk L hb hρ hNoise
        q₀ u v huv hEnd t (Or.inr hy)]
  · rw [F.actualOneWallRelativeDensity_eq_zero_of_notMem G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd t (Or.inl hx)]

/-- The positive-time scalar row uses the actual speed density. -/
theorem realTimeKernel_eq_actualOneWallRelativeDensity {t : ℝ≥0} (ht : 0 < t)
    (x : ℝ) (hx : x ∈ State) :
    Integrable (q t x) ν ∧ κ t x = (ν).withDensity (fun y => ENNReal.ofReal (q t x y)) := by
  let s := t/2
  have hs : 0 < s := div_pos ht (by norm_num)
  have hSupport : ∀ᵐ z ∂ν, z ∈ State := by
    filter_upwards [show ∀ᵐ z ∂ν, z ∈ I from ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero R)] with z hz
    exact mem_insert_of_mem wall hz
  have hmass (z : ℝ) : κ s z univ ≤ 1 :=
    F.realStartKernel_mass_le_one hNull R D L hb hρ hNoise (z,s)
  have h := kernel_comp_eq_withDensity_halfTimeRieszDensity ν (κ s) hmass
    (F.speedPairMeasure_swap hNull R D L hb hρ hNoise hc hk s)
    hSupport (F.realTimeKernel_absolutelyContinuous_speed_of_positive R D hNull L hb hρ hNoise hc hk hs)
    (Q s) (F.actualOneWallRieszRow_indicator G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd hs)
    x hx
  rw [← F.realTimeKernel_add hNull R D L hb hρ hNoise s s, show s+s = t from add_halves t] at h
  exact h

theorem actualOneWallRelativeDensity_continuousOn_uncurry {t : ℝ≥0} (ht : 0 < t) :
    ContinuousOn (uncurry (q t)) (State ×ˢ State) := by
  have hQ := F.actualOneWallRieszRow_continuousOn G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd (div_pos ht (by norm_num) : 0 < t/2)
  exact Complex.continuous_re.comp_continuousOn
    ((hQ.comp continuous_fst.continuousOn (fun _ hz => hz.1)).inner
      (hQ.comp continuous_snd.continuousOn (fun _ hz => hz.2)))

theorem actualOneWallRelativeDensity_measurable_uncurry {t : ℝ≥0} (ht : 0 < t) :
    Measurable (uncurry (q t)) := by
  classical
  let PState := State ×ˢ State
  have hEq : PState.piecewise (uncurry (q t)) (fun _ => 0) = uncurry (q t) := by
    funext z
    by_cases hz : z ∈ PState
    · exact piecewise_eq_of_mem PState _ _ hz
    · rw [piecewise_eq_of_notMem PState _ _ hz]
      have hOff : z.1 ∉ State ∨ z.2 ∉ State := by
        by_contra! h
        exact hz h
      exact (F.actualOneWallRelativeDensity_eq_zero_of_notMem G R D hNull hc hk L hb hρ hNoise
        q₀ u v huv hEnd t hOff).symm
  rw [← hEq]
  have hM : MeasurableSet State := R.isOpen.measurableSet.insert wall
  exact (F.actualOneWallRelativeDensity_continuousOn_uncurry G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd ht).measurable_piecewise continuousOn_const (hM.prod hM)

/-- The scalar Lebesgue density used by the actual upper determinant
has exactly the terminal speed factor. -/
theorem averagedDensity_eq_speed_mul_actualOneWallRelativeDensity {t : ℝ≥0}
    (ht : 0 < t) {x y : ℝ} (hx : x ∈ State) (hy : y ∈ I) :
    F.averagedDensity G hNull R D L hb hρ hNoise hc hk t u v x y =
      scalarSpeedDensity a b c k y * q t x y :=
  F.averagedDensity_eq_halfTimeRiesz G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd
    Q
    (fun ht => F.actualOneWallRieszRow_indicator G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd ht)
    (fun ht => F.actualOneWallRieszRow_continuousOn G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd ht) ht hx hy

private theorem actualOneWallRieszRow_inner_ae_of_eigen {t : ℝ≥0} (ht : 0 < t) (f : H)
    (φ : ℝ → ℝ) (hRep : (fun y => f y) =ᵐ[ν] fun y => (φ y : ℂ)) (r : ℝ)
    (hEigen : S t f = (r : ℂ) • f) :
    (fun z => inner ℂ (Q t z) f) =ᵐ[ν] fun z => ((r*φ z : ℝ) : ℂ) := by
  have hAct := F.l2Operator_apply_ae hNull R D L hb hρ hNoise hc hk t f
  rw [hEigen] at hAct
  have hSupport : ∀ᵐ z ∂ν, z ∈ I := ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero R)
  filter_upwards [hSupport,hAct,Lp.coeFn_smul (r : ℂ) f,hRep] with z hz hA hSmul hZ
  rw [(F.actualOneWallRieszRow_integral G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd
    ht z (mem_insert_of_mem wall hz) f).2, ← hA,hSmul,Pi.smul_apply,smul_eq_mul,hZ,
    Complex.ofReal_mul]

include G q₀ huv hEnd in
/-- A real interior representative extends continuously up to the
reflecting wall by evaluating its own positive-time eigenrelation. -/
theorem exists_actualOneWallPhysicalEigenfunctionRepresentative {t : ℝ≥0} (ht : 0 < t)
    (f : H) (φ : ℝ → ℝ) (hφ : ContinuousOn φ I)
    (hRep : (fun y => f y) =ᵐ[ν] fun y => (φ y : ℂ)) (r : ℝ) (hr : r ≠ 0)
    (hEigen : S t f = (r : ℂ) • f) :
    ∃ ψ : ℝ → ℝ, ContinuousOn ψ State ∧ EqOn ψ φ I ∧
      (fun y => f y) =ᵐ[ν] fun y => (ψ y : ℂ) := by
  let ψ (z : ℝ) := (inner ℂ (Q t z) f).re / r
  have hQ := F.actualOneWallRieszRow_continuousOn G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd ht
  have hCont : ContinuousOn ψ State :=
    (Complex.continuous_re.comp_continuousOn (hQ.inner continuousOn_const)).div_const r
  have hEq : ψ =ᵐ[ν] φ := by
    filter_upwards [F.actualOneWallRieszRow_inner_ae_of_eigen G R D hNull hc hk
      L hb hρ hNoise q₀ u v huv hEnd ht f φ hRep r hEigen] with z hz
    rw [show ψ z = (inner ℂ (Q t z) f).re / r from rfl, hz, Complex.ofReal_re,
      mul_div_cancel_left₀ _ hr]
  have hAC := volume_restrict_absolutelyContinuous_scalarSpeedMeasure R hc hk
  exact ⟨ψ,hCont,Measure.eqOn_open_of_ae_eq (hEq.filter_mono hAC.ae_le) R.isOpen
    (hCont.mono (subset_insert wall I)) hφ,
    hRep.trans (hEq.symm.mono fun _ h => congrArg Complex.ofReal h)⟩

/-- A real continuous representative of an eigenvector evaluates to
the eigenvalue times its physical value, also at the reflecting wall. -/
theorem actualOneWallRieszRow_inner_of_eigen {t : ℝ≥0} (ht : 0 < t) (x : State)
    (f : H) (φ : ℝ → ℝ) (hφ : ContinuousOn φ State)
    (hRep : (fun y => f y) =ᵐ[ν] fun y => (φ y : ℂ)) (r : ℝ)
    (hEigen : S t f = (r : ℂ) • f) :
    inner ℂ (Q t x.val) f = ((r*φ x.val : ℝ) : ℂ) := by
  have hAC : volume.restrict State ≪ ν := by
    rw [Measure.restrict_congr_set (insert_ae_eq_self (μ := volume) wall I)]
    exact volume_restrict_absolutelyContinuous_scalarSpeedMeasure R hc hk
  have hEval := F.actualOneWallRieszRow_inner_ae_of_eigen G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd ht f φ hRep r hEigen
  have hCont : ContinuousOn (fun z => inner ℂ (Q t z) f) State :=
    (F.actualOneWallRieszRow_continuousOn G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd ht).inner continuousOn_const
  have hClose : State ⊆ closure (interior State) := by
    have hState : State ⊆ closure I :=
      insert_subset (physicalWall_mem_closure (W := W)) subset_closure
    exact hState.trans (closure_mono (R.isOpen.subset_interior_iff.mpr (subset_insert wall I)))
  exact Measure.eqOn_of_ae_eq (hEval.filter_mono hAC.ae_le) hCont
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hφ)) hClose x.property

include G q₀ huv hEnd in
/-- The interior representatives of the actual spectral basis admit
continuous physical representatives with the same interior values. -/
theorem exists_actualOneWallPhysicalEigenbasisRepresentatives
    (e : HilbertBasis ℕ ℂ H) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hφ : ∀ j, ContinuousOn (φ j) I)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[ν] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (t : ℝ≥0), 0 < t → S t (e j) = (Real.exp (-lam j*(t : ℝ)) : ℂ) • e j) :
    ∃ ψ : ℕ → ℝ → ℝ, (∀ j, ContinuousOn (ψ j) State) ∧ (∀ j, EqOn (ψ j) (φ j) I) ∧
      ∀ j, (fun y => e j y) =ᵐ[ν] fun y => (ψ j y : ℂ) := by
  have h (j : ℕ) := F.exists_actualOneWallPhysicalEigenfunctionRepresentative G R D hNull
    hc hk L hb hρ hNoise q₀ u v huv hEnd (t := 1) zero_lt_one (e j) (φ j) (hφ j) (hRep j)
    _ (Real.exp_pos _).ne' (hEigen j 1 zero_lt_one)
  choose ψ hCont hEq hRep' using h
  exact ⟨ψ,hCont,hEq,hRep'⟩

/-- The actual one-wall scalar speed density has the pointwise
spectral expansion from the actual eigenbasis, including wall starts. -/
theorem actualOneWallRelativeDensity_spectral_hasSum
    (e : HilbertBasis ℕ ℂ H) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hφ : ∀ j, ContinuousOn (φ j) State)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[ν] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (t : ℝ≥0), 0 < t → S t (e j) = (Real.exp (-lam j*(t : ℝ)) : ℂ) • e j)
    {t : ℝ≥0} (ht : 0 < t) (x y : State) :
    HasSum (fun j => Real.exp (-lam j*(t : ℝ))*φ j x.val*φ j y.val) (q t x.val y.val) :=
  hasSum_halfTimeRiesz_spectral (fun t (z : State) => Q t z.val) e (fun j z => φ j z.val) lam
    (fun j r hr z => F.actualOneWallRieszRow_inner_of_eigen G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd hr z (e j) (φ j) (hφ j) (hRep j) _ (hEigen j r hr)) ht x y

/-- Compact-uniform convergence of the actual speed series, on
physical compact squares that can contain the regular reflecting wall. -/
theorem actualOneWallRelativeDensity_spectral_tendstoUniformlyOn
    (e : HilbertBasis ℕ ℂ H) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hφ : ∀ j, ContinuousOn (φ j) State)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[ν] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (t : ℝ≥0), 0 < t → S t (e j) = (Real.exp (-lam j*(t : ℝ)) : ℂ) • e j)
    {t : ℝ≥0} (ht : 0 < t) {C : Set State} (hC : IsCompact C) :
    TendstoUniformlyOn
      (fun (N : ℕ) (z : State × State) => ∑ j ∈ Finset.range N, Real.exp (-lam j*(t : ℝ)) *
        φ j z.1.val * φ j z.2.val)
      (fun z : State × State => q t z.1.val z.2.val) atTop (C ×ˢ C) := by
  have hDiag : Continuous (fun x : State => q t x.val x.val) :=
    (F.actualOneWallRelativeDensity_continuousOn_uncurry G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd ht).domRestrict.comp
      ((continuous_subtype_val.prodMk continuous_subtype_val).codRestrict (s := State ×ˢ State)
        (fun x : State => ⟨x.property,x.property⟩))
  exact tendstoUniformlyOn_of_spectralGramSeries
    (fun j => Real.exp (-lam j*(t : ℝ))) (fun _ => (Real.exp_pos _).le)
    (fun (j : ℕ) (z : State) => φ j z.val) (fun j => (hφ j).domRestrict)
    (fun x y => q t x.val y.val) hDiag
    (fun x y => (F.actualOneWallRelativeDensity_spectral_hasSum G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd e φ lam hφ hRep hEigen ht x y).tendsto_sum_nat) hC

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
