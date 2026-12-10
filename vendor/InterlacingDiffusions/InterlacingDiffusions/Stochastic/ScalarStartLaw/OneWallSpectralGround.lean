module

public import InterlacingDiffusions.Analysis.SpectralGroundStateOperator
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallSpectralChamberRows
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpectralSurvivalLifetime
import Mathlib.Tactic

/-! Corollary 3.37 for the actual collision- and lifetime-killed
upper process with one regular reflecting wall. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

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
local notation "Kₛ" => F.actualOneWallUpperKernel G R D hNull hc hk L hb hρ hNoise u v
local notation "S" => F.l2Operator hNull R D L hb hρ hNoise hc hk

include q₀ huv hEnd in
set_option maxHeartbeats 1700000 in
/-- The oriented first determinant is a normalized, strictly positive
ground eigenfunction on the physical chamber, including the reflecting
wall. Its eigenvalue attains the norm of the actual chamber L² operator. -/
theorem actualOneWallUpperSpectralDeterminant_is_ground_state {n : ℕ}
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 ν)) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hlam : StrictMono lam) (hφ : ∀ j, ContinuousOn (φ j) State)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[ν] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (t : ℝ≥0), 0 < t →
      S t (e j) = (Real.exp (-lam j*(t : ℝ)) : ℂ) • e j) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      let H (x : Fin (n+1) → ℝ) := s*spectralDeterminant (fun i : Fin (n+1) => φ i.val) x
      let M := orderedSpectralMeasure ν (n+1)
      let r (t : ℝ≥0) := Real.exp (-(∑ i : Fin (n+1), lam i.val)*(t : ℝ))
      ∃ hL2 : MemLp H 2 M,
        (∀ x ∈ interiorStrictChamber State (n+1), 0 < H x) ∧
        (∫ y, (H y)^2 ∂M) = 1 ∧
        (∀ (t : ℝ≥0) (x : interiorStrictChamber State (n+1)),
          Integrable (fun y : interiorStrictChamber State (n+1) => H y.val) (Kₛ t x) ∧
          (∫ y : interiorStrictChamber State (n+1), H y.val ∂Kₛ t x) = r t*H x.val) ∧
        ∀ (t : ℝ≥0), 0 < t →
          ∃ A : Lp ℝ 2 M →L[ℝ] Lp ℝ 2 M,
            (∀ f : Lp ℝ 2 M, A f =ᵐ[M] fun x => ∫ y, f y ∂K t x) ∧
            A (hL2.toLp H) = r t • hL2.toLp H ∧ ‖A‖ = r t := by
  let DT := interiorStrictChamber State (n+1)
  let DO := interiorStrictChamber I (n+1)
  let M := orderedSpectralMeasure ν (n+1)
  let r (t : ℝ≥0) := Real.exp (-(∑ i : Fin (n+1), lam i.val)*(t : ℝ))
  let Q (t : ℝ) := q t.toNNReal
  let : NullSingletonClass ν := by unfold scalarSpeedMeasure; infer_instance
  have hI : ∀ᵐ y ∂ν, y ∈ I := ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero R)
  have hIS : I ⊆ State := fun _ hy => mem_insert_of_mem wall hy
  have hS : ∀ᵐ y ∂ν, y ∈ State := hI.mono fun _ hy => hIS hy
  have hDO : ∀ᵐ y ∂M, y ∈ DO := ae_orderedSpectralMeasure_interior ν hI
  have hDT : ∀ᵐ y ∂M, y ∈ DT := ae_orderedSpectralMeasure_interior ν hS
  have hSeries (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ State) (y : ℝ) (hy : y ∈ State) :
      Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, Real.exp (-lam j*t)*φ j x*φ j y)
        atTop (𝓝 (Q t x y)) := by
    simpa only [Q,Real.coe_toNNReal t ht.le] using
      (F.actualOneWallRelativeDensity_spectral_hasSum G R D hNull hc hk L hb hρ hNoise
        q₀ u v huv hEnd e φ lam hφ hRep hEigen
        (Real.toNNReal_pos.mpr ht) ⟨x,hx⟩ ⟨y,hy⟩).tendsto_sum_nat
  obtain ⟨hLp,hOrth⟩ := memLp_orthonormal_real_spectral_representatives ν e φ hRep
  have hRow (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ State) :=
    memLp_scalar_spectralRow_and_eigen_of_expansion ν State hS lam φ Q hSeries hLp hOrth ht hx
  have hL1 (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ State) : Integrable (Q t x) ν :=
    (F.realTimeKernel_eq_actualOneWallRelativeDensity G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd (Real.toNNReal_pos.mpr ht) x hx).1
  have hSignOpen (t : ℝ) (ht : 0 < t) (x : Fin (n+1) → ℝ) (hx : x ∈ DO) :
      0 ≤ᵐ[M] determinantKernel (Q t) x :=
    (F.oneWallUpperAmbientKernel_spectral_row G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd
      (Real.toNNReal_pos.mpr ht) ⟨x,hx.1,fun i => hIS (hx.2 i)⟩).1
  have hQC (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ State) : ContinuousOn (Q t x) State :=
    (F.actualOneWallRelativeDensity_continuousOn_uncurry G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd (Real.toNNReal_pos.mpr ht)).comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx,hy⟩)
  obtain ⟨s,hs,hPos⟩ :=
    exists_sign_spectralDeterminant_pos_of_scalar_initial_trace ν I R.isOpen R.ordConnected.convex
      hI (fun x hx U hU hxU => scalarSpeedMeasure_pos_of_interior_open R hc hk hx hU hxU)
      lam hlam φ Q (fun t ht x hx y hy => hSeries t ht x (hIS hx) y (hIS hy))
      hLp hOrth (fun i => (hφ i.val).mono hIS)
      (fun t ht x hx => hL1 t ht x (hIS hx))
      (fun x hx => F.actualOneWallRelativeDensity_initial_trace G R D hNull hc hk L hb hρ hNoise
        q₀ u v huv hEnd x (hIS hx))
      hSignOpen (t₀ := 1) zero_lt_one (fun x hx => (hQC 1 zero_lt_one x (hIS hx)).mono hIS)
  let H₀ := spectralDeterminant (fun i : Fin (n+1) => φ i.val)
  let H (x : Fin (n+1) → ℝ) := s*H₀ x
  let ψ (j : ℕ) := I.indicator (φ j)
  obtain ⟨hψM,_,hψR⟩ := scalarSpectralRepresentatives_indicator_contract R e φ
    (fun j => (hφ j).mono hIS) hRep
  obtain ⟨hψLp,_⟩ := memLp_orthonormal_real_spectral_representatives ν e ψ hψR
  have hL2 : MemLp H 2 M := by
    apply ((memLp_spectralDeterminant ν (fun i : Fin (n+1) => ψ i.val)
      (fun i => hψM i.val) (fun i => hψLp i.val)).const_mul s).ae_eq
    filter_upwards [hDO] with y hy
    change s*spectralDeterminant (fun i : Fin (n+1) => ψ i.val) y = s*H₀ y
    congr 1
    unfold H₀ spectralDeterminant
    congr 1
    ext i j
    exact indicator_of_mem (hy.2 j) _
  have hNorm₀ : (∫ y, (H₀ y)^2 ∂M) = 1 :=
    integral_selected_spectralDeterminant_sq_eq_one ν φ Fin.val Fin.val_injective
      (fun i j => (hLp i).integrable_mul (hLp j)) hOrth
  have hNorm : (∫ y, (H y)^2 ∂M) = 1 := by
    simp_rw [H,mul_pow,integral_const_mul,hNorm₀]
    rcases hs with rfl | rfl <;> norm_num
  have hNe : ¬ H =ᵐ[M] 0 := by
    intro hz
    have hZero : (∫ y, (H y)^2 ∂M) = 0 := by
      rw [← integral_zero]
      apply integral_congr_ae
      filter_upwards [hz] with y hy
      change H y = 0 at hy
      rw [hy,zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    exact one_ne_zero (hNorm.symm.trans hZero)
  have hAmbient (t : ℝ≥0) (ht : 0 < t) (x : DT) :
      Integrable H (spectralKMKernel ν (q t) x.val) ∧
      (∫ y, H y ∂spectralKMKernel ν (q t) x.val) = r t*H x.val := by
    have hRel (i j : Fin (n+1)) := (hRow (t : ℝ) (NNReal.coe_pos.mpr ht) _ (x.property.2 i)).2 j.val
    have hInt (i j : Fin (n+1)) :
        Integrable (fun y => q t (x.val i) y*φ j.val y) ν := by
      simpa only [Q,Real.toNNReal_coe] using (hRel i j).1
    have hE (i j : Fin (n+1)) :
        (∫ y, q t (x.val i) y*φ j.val y ∂ν) = Real.exp (-lam j.val*(t : ℝ))*φ j.val (x.val i) := by
      simpa only [Q,Real.toNNReal_coe] using (hRel i j).2
    have hM := F.actualOneWallRelativeDensity_measurable_uncurry G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd ht
    have hSign := (F.oneWallUpperAmbientKernel_spectral_row G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd ht x).1
    refine ⟨(integrable_spectralDeterminant_kernel ν hM _ x.val hInt hSign).const_mul s,?_⟩
    simp only [H,integral_const_mul,H₀]
    rw [integral_spectralDeterminant_kernel_eigen ν hM _ _ x.val hInt hE hSign,
      ← Real.exp_sum,← Finset.sum_mul,Finset.sum_neg_distrib]
    exact mul_left_comm s (r t) (H₀ x.val)
  have hPosPhysical (x : Fin (n+1) → ℝ) (hx : x ∈ DT) : 0 < H x := by
    let f := determinantKernel (q 1) x
    let A := spectralKMKernel ν (q 1) x
    let C := scalarInteriorProduct State (n+1)
    have hExp := scalar_spectral_hasSum_on lam φ Q State hSeries
    have hRank (z : Fin (n+1) → ℝ) (hz : z ≠ 0) :
        ∃ j, (∑ i, z i*φ j (x i)) ≠ 0 :=
      exists_spectralEvaluation_nonzero_of_scalar_initial_trace ν State hS lam φ Q x
        hx.1.injective hx.2 hExp (fun t ht i => hL1 t ht _ (hx.2 i))
        (fun i => F.actualOneWallRelativeDensity_initial_trace G R D hNull hc hk L hb hρ hNoise
          q₀ u v huv hEnd (x i) (hx.2 i)) z hz
    have hDiag : 0 < f x := by
      simpa only [f,Q,Real.toNNReal_one] using
        determinantKernel_diag_pos_of_spectral_evaluations State lam φ Q x hx.2 hExp hRank
          (t := 1) zero_lt_one
    have hCont : ContinuousOn f C := by
      apply continuous_id.matrix_det.comp_continuousOn
      apply continuousOn_pi.mpr
      intro i
      apply continuousOn_pi.mpr
      intro j
      have hi : ContinuousOn (q 1 (x i)) State := by
        simpa only [Q,Real.toNNReal_one] using hQC 1 zero_lt_one (x i) (hx.2 i)
      exact hi.comp (continuous_apply j).continuousOn (fun y hy => hy j)
    have hN : {y | 0 < f y} ∈ 𝓝[C] x := (hCont x hx.2).tendsto (Ioi_mem_nhds hDiag)
    obtain ⟨U,hU,hxU,hUF⟩ := mem_nhdsWithin.mp hN
    have hClose : x ∈ closure DO := by
      apply (isOpen_strictChamber (n+1)).inter_closure
      refine ⟨hx.1,?_⟩
      rw [scalarInteriorProduct_eq_pi,closure_pi_set,mem_univ_pi]
      intro i
      rcases mem_insert_iff.mp (hx.2 i) with he | hi
      · rw [he]
        exact physicalWall_mem_closure (W := W)
      · exact subset_closure hi
    have hInt : (U ∩ DO).Nonempty := mem_closure_iff_nhds.mp hClose U (hU.mem_nhds hxU)
    have hO : IsOpen (U ∩ DO) := hU.inter (isOpen_interiorStrictChamber R.isOpen _)
    have hMass : 0 < M (U ∩ DO) := orderedSpectralMeasure_pos_of_chamber_open ν I
      (fun y hy V hV hyV => scalarSpeedMeasure_pos_of_interior_open R hc hk hy hV hyV)
      _ hO inter_subset_right hInt
    have hqm := F.actualOneWallRelativeDensity_measurable_uncurry G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd (t := 1) zero_lt_one
    have hfm : Measurable (fun y => ENNReal.ofReal (f y)) :=
      ((measurable_uncurry_spectralKM_determinant hqm).comp
        (measurable_const.prodMk measurable_id)).ennreal_ofReal
    have hMeasure : A = M.withDensity (fun y => ENNReal.ofReal (f y)) :=
      spectralKMKernel_apply ν hqm x
    have hAmass : 0 < A (U ∩ DO) := by
      rw [hMeasure,withDensity_apply _ hO.measurableSet,lintegral_pos_iff_support hfm,
        Measure.restrict_apply (measurableSet_support hfm)]
      apply hMass.trans_le (measure_mono ?_)
      intro y hy
      have hF : 0 < f y := hUF ⟨hy.1,fun i => hIS (hy.2.2 i)⟩
      exact ⟨(ENNReal.ofReal_pos.mpr hF).ne',hy⟩
    have hAac : A ≪ M := by rw [hMeasure]; exact withDensity_absolutelyContinuous _ _
    have hNonneg : 0 ≤ᵐ[A] H := hAac.ae_le (hDO.mono (fun y hy => (hPos y hy).le))
    have hEv := hAmbient 1 zero_lt_one ⟨x,hx⟩
    have hPositive : 0 < ∫ y, H y ∂A := by
      apply (integral_pos_iff_support_of_nonneg_ae hNonneg hEv.1).mpr
      exact hAmass.trans_le (measure_mono (fun y hy => (hPos y hy.2).ne'))
    rw [hEv.2] at hPositive
    exact pos_of_mul_pos_right hPositive (Real.exp_pos _).le
  have hTyped (t : ℝ≥0) (x : DT) :
      Integrable (fun y : DT => H y.val) (Kₛ t x) ∧
      (∫ y : DT, H y.val ∂Kₛ t x) = r t*H x.val := by
    by_cases ht : 0 < t
    · have he := F.map_actualOneWallUpperKernel_eq_ambient G R D hNull hc hk L hb hρ hNoise
        u v q₀ huv hEnd ht x
      rw [(F.oneWallUpperAmbientKernel_spectral_row G R D hNull hc hk L hb hρ hNoise
        q₀ u v huv hEnd ht x).2] at he
      have h := hAmbient t ht x
      rw [← he] at h
      exact ⟨(integrable_map_measure h.1.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp h.1,
        (integral_map measurable_subtype_coe.aemeasurable h.1.aestronglyMeasurable).symm.trans h.2⟩
    · have h0 : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
      subst t
      simp only [actualOneWallUpperKernel_zero,Kernel.id_apply,r,NNReal.coe_zero,mul_zero,
        Real.exp_zero,one_mul]
      exact ⟨integrable_dirac (by simp),integral_dirac _ _⟩
  refine ⟨s,hs,hL2,hPosPhysical,hNorm,hTyped,?_⟩
  intro t ht
  have hSym := ae_determinantKernel_symm_of_speed_symm (n := n+1) ν hS
    (fun x _ y _ => F.actualOneWallRelativeDensity_symm G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd t x y)
  have hM := F.actualOneWallRelativeDensity_measurable_uncurry G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd ht
  have hEigAE : ∀ᵐ x ∂M, Integrable H (spectralKMKernel ν (q t) x) ∧
      (∫ y, H y ∂spectralKMKernel ν (q t) x) = r t*H x := hDT.mono fun x hx => hAmbient t ht ⟨x,hx⟩
  obtain ⟨A,hA,_,hNormA⟩ := exists_spectralKMKernelL2Operator ν hM hSym hL2.aestronglyMeasurable
    (hDO.mono hPos) (Real.exp_pos _).le hEigAE
  have hAE (f : Lp ℝ 2 M) : A f =ᵐ[M] fun x => ∫ y, f y ∂K t x := by
    filter_upwards [hDT,hA f] with x hx he
    rwa [← (F.oneWallUpperAmbientKernel_spectral_row G R D hNull hc hk L hb hρ hNoise
      q₀ u v huv hEnd ht ⟨x,hx⟩).2] at he
  obtain ⟨hA₁,hA₂⟩ := hNormA hL2 hNe
  exact ⟨A,hAE,hA₁,hA₂⟩

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
