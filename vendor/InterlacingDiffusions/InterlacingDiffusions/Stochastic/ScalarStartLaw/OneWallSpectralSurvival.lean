module

public import InterlacingDiffusions.Analysis.SpectralSurvivalAsymptotic
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallSpectralChamberRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpectralGroundLifetime
import Mathlib.Tactic

/-! Equations (39)–(40) and the ground-state survival asymptotic on
the actual chamber with one regular reflecting wall. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 900000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory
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
    (if isLower then scalarFellerUpperN a b I c k q₀ = ⊤
      else scalarFellerLowerN a b I c k q₀ = ⊤))

local notation "State" => (insert wall I : Set ℝ)
local notation "ν" => scalarSpeedMeasure a b I c k
local notation "q" => F.actualOneWallRelativeDensity G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd
local notation "K" => F.actualOneWallUpperAmbientKernel G R D hNull hc hk L hb hρ hNoise u v
local notation "S" => F.l2Operator hNull R D L hb hρ hNoise hc hk

include R in
/-- Zero extension from the physical scalar interval preserves
the continuous representatives and their speed L² classes. -/
theorem oneWallSpectralRepresentatives_indicator_contract
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 ν)) (φ : ℕ → ℝ → ℝ)
    (hφ : ∀ j, ContinuousOn (φ j) State)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[ν] fun y => (φ j y : ℂ)) :
    (∀ j, Measurable ((State).indicator (φ j))) ∧
    (∀ j, ContinuousOn ((State).indicator (φ j)) State) ∧
    ∀ j, (fun y => e j y) =ᵐ[ν] fun y => (((State).indicator (φ j) y : ℝ) : ℂ) := by
  classical
  refine ⟨fun j => ?_,fun j => ?_,fun j => ?_⟩
  · rw [← Set.piecewise_eq_indicator]
    exact (hφ j).measurable_piecewise continuousOn_const (R.isOpen.measurableSet.insert wall)
  · exact (hφ j).congr (fun y hy => indicator_of_mem hy _)
  · filter_upwards [hRep j,ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero R :
      ν Iᶜ = 0)] with y hy hY
    rw [indicator_of_mem (mem_insert_of_mem wall hY)]
    exact hy

private theorem spectralDeterminant_stateIndicator_eq {n : ℕ}
    (φ : Fin n → ℝ → ℝ) (x : Fin n → ℝ) (hx : ∀ i, x i ∈ State) :
    spectralDeterminant (fun i => (State).indicator (φ i)) x = spectralDeterminant φ x := by
  unfold spectralDeterminant
  congr 1
  ext i j
  exact indicator_of_mem (hx j) _

private theorem oneWallRelativeDensity_spectral_hasSum_real
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 ν)) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hφ : ∀ j, ContinuousOn (φ j) State)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[ν] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (t : ℝ≥0), 0 < t → S t (e j) = (Real.exp (-lam j*(t : ℝ)) : ℂ) • e j)
    (t : ℝ) (ht : 0 < t)
    (x : ℝ) (hx : x ∈ State) (y : ℝ) (hy : y ∈ State) :
    HasSum (fun j => Real.exp (-lam j*t)*(State).indicator (φ j) x*(State).indicator (φ j) y)
      (q t.toNNReal x y) := by
  let ψ (j : ℕ) := (State).indicator (φ j)
  obtain ⟨_,hψC,hψRep⟩ := oneWallSpectralRepresentatives_indicator_contract
    (c := c) (k := k) (wall := wall) R e φ hφ hRep
  simpa only [Real.coe_toNNReal t ht.le] using
    F.actualOneWallRelativeDensity_spectral_hasSum G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd e ψ lam hψC hψRep hEigen
      (Real.toNNReal_pos.mpr ht) ⟨x,hx⟩ ⟨y,hy⟩

/-- The ordered determinant expansion (39) is an absolutely
summable series of the actual one-wall speed kernel. -/
theorem actualOneWallUpper_speedDensity_spectral_hasSum {n : ℕ}
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 ν)) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hφ : ∀ j, ContinuousOn (φ j) State)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[ν] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (t : ℝ≥0), 0 < t → S t (e j) = (Real.exp (-lam j*(t : ℝ)) : ℂ) • e j)
    {t : ℝ≥0} (ht : 0 < t)
    (x y : Fin n → ℝ) (hx : ∀ i, x i ∈ State) (hy : ∀ i, y i ∈ State) :
    HasSum (fun s : powersetCard ℕ n => spectralChamberExpansionTerm lam φ (t : ℝ) s x y)
      (determinantKernel (q t) x y) ∧
    Summable (fun s : powersetCard ℕ n => ‖spectralChamberExpansionTerm lam φ (t : ℝ) s x y‖) := by
  exact determinantKernel_spectral_hasSum lam φ (t : ℝ) (q t) State
    (fun z hz w hw => F.actualOneWallRelativeDensity_spectral_hasSum G R D hNull hc hk L hb hρ
      hNoise q₀ u v huv hEnd e φ lam hφ hRep hEigen ht ⟨z,hz⟩ ⟨w,hw⟩) x y hx hy

/-- The determinant expansion (39) is uniform on compact sets of
physical start and terminal pairs. -/
theorem actualOneWallUpper_speedDensity_spectral_tendstoUniformlyOn {n : ℕ}
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 ν)) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hφ : ∀ j, ContinuousOn (φ j) State)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[ν] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (t : ℝ≥0), 0 < t → S t (e j) = (Real.exp (-lam j*(t : ℝ)) : ℂ) • e j)
    {t : ℝ≥0} (ht : 0 < t)
    {C : Set ((Fin n → ℝ) × (Fin n → ℝ))} (hC : IsCompact C)
    (hCS : ∀ x ∈ C, (∀ i, x.1 i ∈ State) ∧ (∀ i, x.2 i ∈ State)) :
    TendstoUniformlyOn (fun N p => ∑ s ∈ spectralSelectionsBelow n N,
      spectralChamberExpansionTerm lam φ (t : ℝ) s p.1 p.2)
      (fun p => determinantKernel (q t) p.1 p.2) atTop C := by
  exact tendstoUniformlyOn_determinantKernel_spectral lam φ (t : ℝ) (q t) State hφ
    (F.actualOneWallRelativeDensity_continuousOn_uncurry G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd ht)
    (fun z hz w hw => F.actualOneWallRelativeDensity_spectral_hasSum G R D hNull hc hk L hb hρ
      hNoise q₀ u v huv hEnd e φ lam hφ hRep hEigen ht ⟨z,hz⟩ ⟨w,hw⟩) C hC hCS

include q₀ huv hEnd in
/-- The actual finite-speed survival law has the series (40) at every
strict physical start. Its natural truncations converge uniformly
on compact sets of such starts. -/
theorem actualOneWallUpperAmbientKernel_spectral_survival {n : ℕ} [IsFiniteMeasure ν]
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 ν)) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hφ : ∀ j, ContinuousOn (φ j) State)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[ν] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (t : ℝ≥0), 0 < t → S t (e j) = (Real.exp (-lam j*(t : ℝ)) : ℂ) • e j)
    (t : ℝ≥0) (ht : 0 < t) :
    let M := orderedSpectralMeasure ν (n+1)
    let A (x : Fin (n+1) → ℝ) (s : powersetCard ℕ (n+1)) :=
      spectralChamberExpansionCoefficient lam φ (t : ℝ) x s *
        ∫ y, spectralFeatureMinor φ s y ∂M
    (∀ x ∈ interiorStrictChamber State (n+1), HasSum (A x) ((K t x).real univ)) ∧
    ∀ C : Set (Fin (n+1) → ℝ), IsCompact C → C ⊆ interiorStrictChamber State (n+1) →
      TendstoUniformlyOn (fun N x => ∑ s ∈ spectralSelectionsBelow (n+1) N, A x s)
        (fun x => (K t x).real univ) atTop C := by
  let M := orderedSpectralMeasure ν (n+1)
  let Q (r : ℝ) := q r.toNNReal
  let ψ (j : ℕ) := (State).indicator (φ j)
  let : NullSingletonClass ν := by unfold scalarSpeedMeasure; infer_instance
  have hS : ∀ᵐ y ∂ν, y ∈ State := (ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero R :
    ν Iᶜ = 0)).mono fun _ hy => mem_insert_of_mem wall hy
  obtain ⟨hψM,hψC,hψRep⟩ := oneWallSpectralRepresentatives_indicator_contract
    (c := c) (k := k) (wall := wall) R e φ hφ hRep
  obtain ⟨hLp,hOrth⟩ := memLp_orthonormal_real_spectral_representatives ν e ψ hψRep
  have hQ := F.oneWallRelativeDensity_spectral_hasSum_real G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd e φ lam hφ hRep hEigen
  have hMinor (x : Fin (n+1) → ℝ) (hx : ∀ i, x i ∈ State) (s : powersetCard ℕ (n+1)) :
      spectralFeatureMinor ψ s x = spectralFeatureMinor φ s x :=
    spectralDeterminant_stateIndicator_eq (fun i => φ (powersetCard.ofFinEmbEquiv.symm s i)) x hx
  have hInt (s : powersetCard ℕ (n+1)) : (∫ y, spectralFeatureMinor ψ s y ∂M) =
      ∫ y, spectralFeatureMinor φ s y ∂M := by
    apply integral_congr_ae
    filter_upwards [ae_orderedSpectralMeasure_interior (n := n+1) ν hS] with y hy
    exact hMinor y hy.2 s
  have hTerm (x : Fin (n+1) → ℝ) (hx : ∀ i, x i ∈ State) (s : powersetCard ℕ (n+1)) :
      spectralChamberExpansionCoefficient lam ψ (t : ℝ) x s * (∫ y, spectralFeatureMinor ψ s y ∂M) =
      spectralChamberExpansionCoefficient lam φ (t : ℝ) x s * (∫ y, spectralFeatureMinor φ s y ∂M) := by
    rw [spectralChamberExpansionCoefficient,spectralChamberExpansionCoefficient,hMinor x hx s,hInt s]
  have hMass (x : Fin (n+1) → ℝ) (hx : x ∈ interiorStrictChamber State (n+1)) :
      (∫ y, determinantKernel (Q (t : ℝ)) x y ∂M) = (K t x).real univ := by
    simpa only [Q,Real.toNNReal_coe] using
      (F.oneWallUpperAmbientKernel_real_univ_eq_spectralIntegral G R D hNull hc hk L hb hρ hNoise
        q₀ u v huv hEnd ht ⟨x,hx⟩).symm
  refine ⟨?_,?_⟩
  · intro x hx
    rw [← hMass x hx]
    exact ((determinantKernel_spectral_survival_hasSum ν State hS lam ψ Q hQ hψM hLp hOrth
      (NNReal.coe_pos.mpr ht) x hx.2).2).congr_fun (fun s => (hTerm x hx.2 s).symm)
  · intro C hC hCS
    have hCont : ContinuousOn (uncurry (Q (2*(t : ℝ)))) (State ×ˢ State) :=
      F.actualOneWallRelativeDensity_continuousOn_uncurry G R D hNull hc hk L hb hρ hNoise
        q₀ u v huv hEnd (Real.toNNReal_pos.mpr (by positivity))
    have h := tendstoUniformlyOn_determinantKernel_spectral_survival ν State hS
      lam ψ Q hQ hψM hLp hOrth hψC (NNReal.coe_pos.mpr ht) hCont C hC (fun x hx => (hCS hx).2)
    refine (h.congr (.of_forall fun N x hx => ?_)).congr_right (fun x hx => hMass x (hCS hx))
    exact Finset.sum_congr rfl (fun s _ => hTerm x (hCS hx).2 s)

include q₀ huv hEnd in
/-- The normalized surviving mass converges to the first determinant
times its integral, uniformly on compact strict physical starts. -/
theorem tendstoUniformlyOn_actualOneWallUpperAmbientKernel_survival {n : ℕ} [IsFiniteMeasure ν]
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 ν)) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hφ : ∀ j, ContinuousOn (φ j) State)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[ν] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (t : ℝ≥0), 0 < t → S t (e j) = (Real.exp (-lam j*(t : ℝ)) : ℂ) • e j)
    (hlam : StrictMono lam)
    {C : Set (Fin (n+1) → ℝ)} (hC : IsCompact C)
    (hCS : C ⊆ interiorStrictChamber State (n+1)) :
    TendstoUniformlyOn
      (fun t x => Real.exp ((∑ i : Fin (n+1), lam i.val)*t) * (K t.toNNReal x).real univ)
      (fun x => spectralDeterminant (fun i : Fin (n+1) => φ i.val) x *
        ∫ y, spectralDeterminant (fun i : Fin (n+1) => φ i.val) y ∂orderedSpectralMeasure ν (n+1))
      atTop C := by
  let M := orderedSpectralMeasure ν (n+1)
  let Q (r : ℝ) := q r.toNNReal
  let ψ (j : ℕ) := (State).indicator (φ j)
  let : NullSingletonClass ν := by unfold scalarSpeedMeasure; infer_instance
  have hS : ∀ᵐ y ∂ν, y ∈ State := (ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero R :
    ν Iᶜ = 0)).mono fun _ hy => mem_insert_of_mem wall hy
  obtain ⟨hψM,_,hψRep⟩ := oneWallSpectralRepresentatives_indicator_contract
    (c := c) (k := k) (wall := wall) R e φ hφ hRep
  obtain ⟨hLp,hOrth⟩ := memLp_orthonormal_real_spectral_representatives ν e ψ hψRep
  have hQ := F.oneWallRelativeDensity_spectral_hasSum_real G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd e φ lam hφ hRep hEigen
  have hCont : ContinuousOn (uncurry (Q (2*1))) (State ×ˢ State) :=
    F.actualOneWallRelativeDensity_continuousOn_uncurry G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd (Real.toNNReal_pos.mpr (by norm_num))
  have h := tendstoUniformlyOn_spectral_survival_ground ν State hS lam hlam ψ Q hQ
    hψM hLp hOrth (s := 1) zero_lt_one hCont hC (fun x hx => (hCS hx).2)
  have hMass :
      ∀ᶠ t in atTop, Set.EqOn
        (fun x => Real.exp ((∑ i : Fin (n+1), lam i.val)*t) * ∫ y, determinantKernel (Q t) x y ∂M)
        (fun x => Real.exp ((∑ i : Fin (n+1), lam i.val)*t) * (K t.toNNReal x).real univ) C := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    intro x hx
    exact congrArg (fun z : ℝ => Real.exp ((∑ i : Fin (n+1), lam i.val)*t)*z)
      (F.oneWallUpperAmbientKernel_real_univ_eq_spectralIntegral G R D hNull hc hk L hb hρ hNoise
        q₀ u v huv hEnd (Real.toNNReal_pos.mpr ht) ⟨x,hCS hx⟩).symm
  refine (h.congr hMass).congr_right ?_
  intro x hx
  have hEq (y : Fin (n+1) → ℝ) (hy : ∀ i, y i ∈ State) :
      spectralDeterminant (fun i : Fin (n+1) => ψ i.val) y =
        spectralDeterminant (fun i : Fin (n+1) => φ i.val) y :=
    spectralDeterminant_stateIndicator_eq _ y hy
  simp only [hEq x (hCS hx).2]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_orderedSpectralMeasure_interior (n := n+1) ν hS] with y hy
  exact hEq y hy.2

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
