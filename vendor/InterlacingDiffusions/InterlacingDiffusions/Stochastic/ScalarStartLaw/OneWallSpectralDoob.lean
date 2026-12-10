module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerYDoob
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularUpperSemigroup
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallSpectralGround
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallSpectralSurvival
import InterlacingDiffusions.Kernel.IndependentTilt
import Mathlib.Tactic

/-! The actual one-wall ground state gives the conservative Doob
semigroup with the literal transition density after equation (41). -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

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
local notation "p" => F.averagedDensity G hNull R D L hb hρ hNoise hc hk
local notation "d" => F.upperScalarDensity G R D hNull hc hk L hb hρ hNoise u v
local notation "K" => F.actualOneWallUpperKernel G R D hNull hc hk L hb hρ hNoise u v
local notation "Kₐ" => F.actualOneWallUpperAmbientKernel G R D hNull hc hk L hb hρ hNoise u v
local notation "S" => F.l2Operator hNull R D L hb hρ hNoise hc hk

include q₀ huv hEnd in
/-- The physical collision- and lifetime-killed upper kernel has
subprobability rows for every time. -/
theorem actualOneWallUpperKernel_isFinite {n : ℕ} (t : ℝ≥0) :
    IsFiniteKernel (F.actualOneWallUpperKernel (m := n+1) G R D hNull hc hk L hb hρ hNoise u v t) := by
  refine ⟨⟨1, ENNReal.one_lt_top,fun x => ?_⟩⟩
  rcases eq_zero_or_pos t with rfl | ht
  · rw [F.actualOneWallUpperKernel_zero G R D hNull hc hk L hb hρ hNoise u v,Kernel.id_apply]
    simp
  · exact (F.actualOneWallUpperKernel_properties G R D hNull hc hk L hb hρ hNoise u v
      q₀ huv hEnd ht x).2

include q₀ huv hEnd in
/-- The Doob transform of the actual one-wall upper transition on the
half-closed physical chamber. -/
def actualOneWallUpperDoobKernel {n : ℕ} (t : ℝ≥0) (η : ℝ≥0∞)
    (h : interiorStrictChamber State (n+1) → ℝ≥0∞) :
    Kernel (interiorStrictChamber State (n+1)) (interiorStrictChamber State (n+1)) :=
  haveI := F.actualOneWallUpperKernel_isFinite (n := n) G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd t
  hTransform (K t) η h

local notation "Doob" => F.actualOneWallUpperDoobKernel G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd

/-- A positive real weight gives the literal Lebesgue density of the
physical one-wall Doob row. -/
theorem actualOneWallUpperDoobKernel_map_weighted_density {n : ℕ}
    (H : (Fin (n+1) → ℝ) → ℝ) (hHM : Measurable H)
    (hH : ∀ x ∈ interiorStrictChamber State (n+1), 0 < H x)
    (rate : ℝ) (t : ℝ≥0) (ht : 0 < t) (x : interiorStrictChamber State (n+1)) :
    let h (y : interiorStrictChamber State (n+1)) := ENNReal.ofReal (H y.val)
    Measure.map Subtype.val (Doob t (fellerDoobEigenvalue rate t) h x) =
      (volume.restrict (interiorStrictChamber I (n+1))).withDensity (fun y => ENNReal.ofReal
        (Real.exp (-rate*(t : ℝ))*H y/H x.val*determinantKernel (p t u v) x.val y)) := by
  let DS := interiorStrictChamber State (n+1)
  let DO := interiorStrictChamber I (n+1)
  let h (y : DS) := ENNReal.ofReal (H y.val)
  let f (y : Fin (n+1) → ℝ) := ENNReal.ofReal (Real.exp (-rate*(t : ℝ))*H y/H x.val)
  let (r : ℝ≥0) := F.actualOneWallUpperKernel_isFinite (n := n) G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd r
  have hh : Measurable h := hHM.ennreal_ofReal.comp measurable_subtype_coe
  have hf : Measurable f := ((measurable_const.mul hHM).div_const _).ennreal_ofReal
  have hEq : (fun y : DS => ENNReal.ofReal (Real.exp (-rate*(t : ℝ)))*h y/h x) =
      f ∘ Subtype.val := by
    funext y
    change ENNReal.ofReal (Real.exp (-rate*(t : ℝ)))*ENNReal.ofReal (H y.val)/
      ENNReal.ofReal (H x.val) = _
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_div_of_pos (hH x.val x.property)]
    rfl
  have hDM : Measurable (fun y => ENNReal.ofReal (determinantKernel (d t) x.val y)) :=
    ((F.measurable_determinant_upperScalarDensity G R D hNull hc hk L hb hρ hNoise u v
      q₀ huv hEnd ht).of_uncurry_left (x := x.val)).ennreal_ofReal
  change Measure.map Subtype.val (Doob t (fellerDoobEigenvalue rate t) h x) = _
  have hDoob : Doob t (fellerDoobEigenvalue rate t) h x =
      (K t x).withDensity (fun y : DS => ENNReal.ofReal (Real.exp (-rate*(t : ℝ)))*h y/h x) := by
    simp only [actualOneWallUpperDoobKernel,hTransform,weightedKernel,fellerDoobEigenvalue_inv]
    exact Kernel.withDensity_apply (K t) (measurable_weight hh hh _) x
  rw [hDoob,hEq,map_withDensity_observable _ _ _ measurable_subtype_coe hf,
    F.map_actualOneWallUpperKernel_eq_ambient G R D hNull hc hk L hb hρ hNoise u v q₀ huv hEnd ht,
    F.actualOneWallUpperAmbientKernel_apply G R D hNull hc hk L hb hρ hNoise u v q₀ huv hEnd ht,
    ← withDensity_mul _ hDM hf]
  apply withDensity_congr_ae
  have hSupport : ∀ᵐ y ∂(volume.restrict DO), y ∈ DO :=
    ae_restrict_mem (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet
  filter_upwards [hSupport] with y hy
  let w := Real.exp (-rate*(t : ℝ))*H y/H x.val
  have hyS : y ∈ DS := ⟨hy.1,fun i => mem_insert_of_mem wall (hy.2 i)⟩
  have hw : 0 ≤ w := (div_pos (mul_pos (Real.exp_pos _) (hH y hyS)) (hH x.val x.property)).le
  have hD := F.determinantKernel_upperScalarDensity_eq G R D hNull hc hk L hb hρ hNoise
    u v t x.property.2 hy.2
  change ENNReal.ofReal (determinantKernel (d t) x.val y)*ENNReal.ofReal w =
    ENNReal.ofReal (w*determinantKernel (p t u v) x.val y)
  rw [hD,mul_comm,← ENNReal.ofReal_mul hw]

/-- The normalized ground determinant gives the actual conservative
one-wall Doob semigroup and the transition density in (41). -/
theorem actualOneWallUpperDoobKernel_spectral_ground_state {n : ℕ}
    (e : HilbertBasis ℕ ℂ (Lp ℂ 2 ν)) (φ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hlam : StrictMono lam) (hφ : ∀ j, ContinuousOn (φ j) State)
    (hRep : ∀ j, (fun y => e j y) =ᵐ[ν] fun y => (φ j y : ℂ))
    (hEigen : ∀ j (t : ℝ≥0), 0 < t →
      F.l2Operator hNull R D L hb hρ hNoise hc hk t (e j) =
        (Real.exp (-lam j*(t : ℝ)) : ℂ) • e j) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      let DS := interiorStrictChamber State (n+1)
      let H := spectralDeterminant (fun i : Fin (n+1) => φ i.val)
      let A := ∑ i : Fin (n+1), lam i.val
      let h (y : DS) := ENNReal.ofReal (s*H y.val)
      let Dh (t : ℝ≥0) := Doob t (fellerDoobEigenvalue (-A) t) h
      Measurable h ∧ (∀ x : DS, 0 < h x ∧ h x < ∞) ∧
      Dh 0 = Kernel.id ∧ (∀ t, IsMarkovKernel (Dh t)) ∧
      (∀ s t, Dh (s+t) = Dh t ∘ₖ Dh s) ∧
      ∀ (t : ℝ≥0), 0 < t → ∀ x : DS,
        Measure.map Subtype.val (Dh t x) =
          (volume.restrict (interiorStrictChamber I (n+1))).withDensity (fun y => ENNReal.ofReal
            (Real.exp (A*(t : ℝ))*(H y/H x.val)*determinantKernel (p t u v) x.val y)) := by
  let DS := interiorStrictChamber State (n+1)
  let DO := interiorStrictChamber I (n+1)
  let H := spectralDeterminant (fun i : Fin (n+1) => φ i.val)
  let A := ∑ i : Fin (n+1), lam i.val
  obtain ⟨s,hs,_,hPos,_,hTyped,_⟩ := F.actualOneWallUpperSpectralDeterminant_is_ground_state
    G R D hNull hc hk L hb hρ hNoise q₀ u v huv hEnd e φ lam hlam hφ hRep hEigen (n := n)
  let h (y : DS) := ENNReal.ofReal (s*H y.val)
  let ψ (j : ℕ) := (State).indicator (φ j)
  let H' (y : Fin (n+1) → ℝ) := s*spectralDeterminant (fun i : Fin (n+1) => ψ i.val) y
  obtain ⟨hψM,_,_⟩ := oneWallSpectralRepresentatives_indicator_contract
    (c := c) (k := k) (wall := wall) R e φ hφ hRep
  have hM : Measurable H' := measurable_const.mul
    (measurable_spectralDeterminant (fun i : Fin (n+1) => ψ i.val) (fun i => hψM i.val))
  have hEq (y : Fin (n+1) → ℝ) (hy : y ∈ DS) : H' y = s*H y := by
    change s*spectralDeterminant (fun i : Fin (n+1) => ψ i.val) y = s*H y
    congr 1
    unfold H spectralDeterminant
    congr 1
    ext i j
    exact indicator_of_mem (hy.2 j) _
  have hWeights : (fun y : DS => ENNReal.ofReal (H' y.val)) = h := by
    funext y
    rw [hEq y.val y.property]
  have hh : Measurable h := hWeights ▸ (hM.ennreal_ofReal.comp measurable_subtype_coe)
  have hPosFin (y : DS) : 0 < h y ∧ h y < ∞ :=
    ⟨ENNReal.ofReal_pos.mpr (hPos y.val y.property),ENNReal.ofReal_lt_top⟩
  let η := fellerDoobEigenvalue (-A)
  have hE (t : ℝ≥0) (y : DS) : ∫⁻ z : DS, h z ∂K t y = η t*h y := by
    have hT := hTyped t y
    change (∫⁻ z : DS, ENNReal.ofReal (s*H z.val) ∂K t y) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hT.1 (ae_of_all _ (fun z : DS => (hPos z.val z.property).le)),
      hT.2]
    exact ENNReal.ofReal_mul (Real.exp_pos _).le
  let (t : ℝ≥0) := F.actualOneWallUpperKernel_isFinite (n := n) G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd t
  obtain ⟨h0,hMarkov,hAdd⟩ := hTransform_semigroup (fun t => K t) η hh hPosFin
    (fellerDoobEigenvalue_pos_finite (-A)) (fellerDoobEigenvalue_zero (-A))
    (fellerDoobEigenvalue_add (-A))
    (F.actualOneWallUpperKernel_zero G R D hNull hc hk L hb hρ hNoise u v)
    (F.actualOneWallUpperKernel_add G R D hNull hc hk L hb hρ hNoise u v q₀ huv hEnd) hE
  refine ⟨s,hs,hh,hPosFin,h0,hMarkov,hAdd,?_⟩
  intro t ht x
  have hpos' (y : Fin (n+1) → ℝ) (hy : y ∈ DS) : 0 < H' y := by
    rw [hEq y hy]
    exact hPos y hy
  have hDens := F.actualOneWallUpperDoobKernel_map_weighted_density G R D hNull hc hk L hb hρ hNoise
    q₀ u v huv hEnd H' hM hpos' (-A) t ht x
  rw [hWeights] at hDens
  rw [hDens]
  apply withDensity_congr_ae
  have hSupport : ∀ᵐ y ∂(volume.restrict DO), y ∈ DO :=
    ae_restrict_mem (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet
  filter_upwards [hSupport] with y hy
  have hyS : y ∈ DS := ⟨hy.1,fun i => mem_insert_of_mem wall (hy.2 i)⟩
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  simp only [neg_neg,hEq _ hyS,hEq _ x.property]
  congr 1
  change Real.exp (A*(t : ℝ))*(s*H y)/(s*H x.val)*determinantKernel (p t u v) x.val y =
    Real.exp (A*(t : ℝ))*(H y/H x.val)*determinantKernel (p t u v) x.val y
  rw [mul_div_assoc,mul_div_mul_left _ _ hs0]

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
