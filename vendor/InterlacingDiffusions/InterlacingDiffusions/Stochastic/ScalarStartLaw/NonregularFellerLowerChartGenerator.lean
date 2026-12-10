module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularChartEigenGenerator
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.NonregularJointStateRestartKernel

/-! The actual Feller lower generator on a compact interior chart is
identified by the killed semigroup eigenrelation for each strict lower
start in the chart. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Place upper coordinates at the chart endpoints and at the adjacent
lower midpoints, obtaining a strict joint state for any strict lower
start inside the chart. -/
theorem exists_strictUnequalFibre_of_lower_in_chart
    {n : ℕ} {I : Set ℝ} {l u : ℝ} (hI : Icc l u ⊆ I)
    (y : interiorStrictChamber I (n+1)) (hy : ∀ i, y.val i ∈ Ioo l u) :
    ∃ x : interiorStrictChamber I (n+2), y.val ∈ strictFibre x.val := by
  let m (i : Fin n) := (y.val i.castSucc+y.val i.succ)/2
  let z : Fin (n+2) → ℝ := Fin.cons l (Fin.lastCases u m)
  have hMid (i : Fin n) : y.val i.castSucc < m i ∧ m i < y.val i.succ := by
    have h := y.property.1 i.castSucc_lt_succ
    dsimp only [m]
    constructor <;> linarith
  have hzR (i : Fin (n+1)) : y.val i < z i.succ := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simpa [z] using (hy (Fin.last n)).2
    · simpa [z] using (hMid k).1
  have hzL (i : Fin (n+1)) : z i.castSucc < y.val i := by
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa [z] using (hy 0).1
    · rw [Fin.castSucc_succ]
      simpa [z] using (hMid k).2
  have hStrict : StrictMono z := Fin.strictMono_iff_lt_succ.mpr fun i => (hzL i).trans (hzR i)
  have hI' (i : Fin (n+2)) : z i ∈ I := by
    have hlu := (hy 0).1.le.trans (hy 0).2.le
    have hz0 : z 0 = l := by simp [z]
    have hzLast : z (Fin.last (n+1)) = u := by
      change z (Fin.last n).succ = u
      simp [z]
    apply hI
    exact ⟨hz0 ▸ (hStrict.monotone (Fin.zero_le i)),hzLast ▸ (hStrict.monotone (Fin.le_last i))⟩
  exact ⟨⟨z,hStrict,hI'⟩,fun i => ⟨hzL i,hzR i⟩⟩

variable {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀}
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 m₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F₀ : LifetimeScalarKernelFamily a b E hB₀ ℱ₀ hBa₀ hind₀)
  (G₀ : LifetimeScalarKernelFamily a (fun x => deriv a x-b x) E hB₀ ℱ₀ hBa₀ hind₀)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω₀, P₀ N = 0 → MeasurableSet[ℱ₀ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k) {n : ℕ}

local notation "J" => (Fin (n+2) ⊕ Fin (n+1))
local notation "Y" => interiorStrictChamber I (n+1)
local notation "S" => UnequalInitialLive I (n+1)
local notation "yKilled" => actualFellerKMKernel (n := n+1) G₀ R.dual hNull hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "pKilled" => actualUnequalFellerBlockKernel (n := n+1) F₀ G₀ R hNull hc hk

include F₀ in
/-- The actual stopped reflected equations and the source all-time
lower eigenrelation give the physical eigen equation for a smooth
representative on a fixed interior chart. -/
theorem actualFellerLowerChartGenerator_eq_eigen_of_killed_eigenrelation
    {v : ℝ} (hv : v ∈ I)
    (hLower : scalarFellerLowerSigma a b I c k v = ⊤)
    (hUpper : scalarFellerUpperSigma a b I c k v = ⊤)
    (Lb Ly K : ℝ≥0) (hb : LipschitzOnWith Lb b I)
    (hyb : LipschitzOnWith Ly (fun z => deriv a z-b z) I)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
    (hNoise : ∀ s ∈ I, ∀ r ∈ I, s ≠ r →
      (Real.sqrt (2*a s)-Real.sqrt (2*a r))^2 ≤ (K : ℝ)*ρ |s-r|)
    (rate : ℝ) (h : Y → ℝ≥0∞)
    (hh : Measurable h) (hPosFin : ∀ z, 0 < h z ∧ h z < ∞)
    (hEigen : ∀ d y, ∫⁻ z, h z ∂yKilled d y = fellerDoobEigenvalue rate d * h y)
    (z₀ : S)
    (H : (Fin (n+1) → ℝ) → ℝ) (hH : ContDiff ℝ 2 H)
    (O : Set (Fin (n+1) → ℝ)) (hO : IsOpen O)
    (hRep : ∀ y : Y, y.val ∈ O → (h y).toReal = H y.val)
    {l u : ℝ} (hlu : l ≤ u) (hSeg : Icc l u ⊆ I)
    (hBox : ∀ z : Fin (n+1) → ℝ, (∀ i, z i ∈ Icc l u) → z ∈ O)
    (y₀ : Y) (hy₀ : ∀ i, y₀.val i ∈ Ioo l u) :
    (∑ i, (a (y₀.val i)*vectorSecondPartial H i i y₀.val +
      (deriv a (y₀.val i)-b (y₀.val i))*vectorPartial H i y₀.val)) = rate*H y₀.val := by
  obtain ⟨x,hx⟩ := exists_strictUnequalFibre_of_lower_in_chart hSeg y₀ hy₀
  let point : StrictUnequalInitialFibre x := ⟨y₀.val,hx⟩
  let μ := Measure.dirac point
  let P := constructedBrownianDriverMeasure J
  let B := constructedBrownianDriver J
  letI : IsProbabilityMeasure P := constructedBrownianDriverMeasure_probability J
  letI : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  let Pj := (μ.prod P).completion
  letI : IsProbabilityMeasure Pj := completion_probability (μ.prod P)
  let hBm := constructedCouplingDriver_measurable J
  let ℱj := initialProductCompleteFiltration μ P (driverVectorNaturalFiltration B hBm)
  have hBrown := (constructedBrownianDrivers_contract J).1
  have hIndep := constructedBrownianDrivers_iIndepFun_paths J
  obtain ⟨C,hB,hBa,hInd,⟨A⟩⟩ := exists_unequalProductCouplingBasis_nonregular_BC_withPrefixes
    F₀ G₀ R hNull hc hk P B hBrown hBm hIndep x μ hv hLower hUpper Lb Ly K hb hyb hρ hNoise
  obtain ⟨_,_,_,hcross,hjoint⟩ := initialProductComplete_driverVector_contract μ P B hBrown hBm hIndep
  have hNullJ (N : Set (InitialProductSpace μ P)) (hN : Pj N = 0) : MeasurableSet[ℱj 0] N :=
    initialProductCompleteFiltration_null_initial μ P _ N hN
  have hDirac : ∀ᵐ p ∂μ, p = point := by simp [μ,ae_dirac_eq]
  have hLaw := initialProductCompleteFiltration_initial_hasLaw μ P
  have hA : ∀ᵐ ω : InitialProductSpace μ P ∂Pj, ω.1 = point :=
    ae_of_ae_map hLaw.aemeasurable (hLaw.map_eq.symm ▸ hDirac)
  have hInit : ∀ᵐ ω ∂Pj, (C.observation 0 ω).2 = y₀.val := by
    filter_upwards [hA] with ω hω
    rw [C.initial ω,hω]
  let _ (t : ℝ≥0) : IsFiniteKernel (pKilled t) :=
    actualUnequalFellerBlockKernel_isFinite F₀ G₀ R hNull hc hk hv hLower hUpper t
  have hPair (t : ℝ≥0) (z : S) : (∫⁻ q, h (liveYProjection q) ∂pKilled t z) =
      fellerDoobEigenvalue rate t * h (liveYProjection z) :=
    eigen_comp_projection measurable_liveYProjection (pKilled t) (yKilled t)
      (actualUnequalFellerBlockKernel_project_y F₀ G₀ R hNull hc hk hv hLower hUpper t) hh (hEigen t) z
  refine lowerPhysicalGenerator_eq_eigen_of_killed_eigenrelation C A R hc hNullJ ?_ ?_
    z₀ y₀ rate h hh hPosFin hPair hInit H hH O hO hRep hlu hSeg hBox hy₀
  · intro i j hij s t hst
    cases i <;> cases j <;> exact hcross _ _ hij s t hst
  · intro i j hij s t hst
    cases i <;> cases j <;> exact hjoint _ _ hij s t hst

end InterlacingDiffusions.Stochastic.ScalarStartLaw
