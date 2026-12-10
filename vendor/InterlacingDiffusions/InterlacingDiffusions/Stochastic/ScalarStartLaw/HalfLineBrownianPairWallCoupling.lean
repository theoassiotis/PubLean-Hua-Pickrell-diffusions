module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.HalfLineBrownianPairWallHorizons
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularDoobContinuousCoupling
import Mathlib.Tactic

/-! The continuous physical-wall law obtained from the coherent original
Brownian and regulator laws on finite horizons. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open RandomInitialSourceBrownianBasis
attribute [local instance] gaussianSequenceMeasure_probability completion_probability

local notation "X" => halfLineBrownianCanonicalKilled
local notation "Y" => halfLineBrownianCanonicalFamilies.primal
local notation "G" => halfLineBrownianCanonicalFamilies.dual
local notation "hNull" =>
  scalar_null_initial gaussianSequenceMeasure constructedBrownian constructedBrownian_isBrownianReal
local notation "R" => halfLineBrownianR
local notation "D" => halfLineBrownianD
local notation "hc₁" => (by norm_num : (1 : ℝ) ∈ Ioi 0)
local notation "hk₁" => (by norm_num : (0 : ℝ) < 1)
local notation "q" => (⟨1,hc₁⟩ : Ioi (0 : ℝ))
local notation "v" => (⟨2,by norm_num⟩ : Ioi (0 : ℝ))
local notation "hN" => (fun _ hx _ hy hxy => halfLineBrownian_noise hx hy hxy)
local notation "Λ" => actualAbsorbingLeftEqualNormalizedLink (n := 0) (c := 1) (k := 1) R (fun _ => 1)


local notation "hk₂" => (by norm_num : (0 : ℝ) < 2)
local notation "huv" => (by norm_num : (q : ℝ) < (v : ℝ))
local notation "hHb" => (((measurable_pi_apply 0).comp measurable_subtype_coe).ennreal_ofReal :
  Measurable halfLineBrownianH)

open ContinuousPathHorizon

open OneWallRegularTwoLevelStage

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (B : (Fin 2 ⊕ Fin 1) → ℝ≥0 → Ω → ℝ)
  (hB : ∀ i, IsBrownianReal (B i) P) (hBm : ∀ i t, Measurable (B i t))
  (hBi : iIndepFun (fun i ω t => B i t ω) P)
  (x : HalfLineBrownianPairWallState)

local notation "V" => ReflectedPathValues (Fin 2) (Fin 1)
local notation "w" => InterlacingWallIndices.unequal 1
local notation "hf" => (halfLineBrownianH ∘ (liveYProjection : HalfLineBrownianPairLive → HalfLineBrownianState))
local notation "η" => fellerDoobEigenvalue 0
local notation "K" => halfLineBrownianPairWallJointBase

include hB hBm hBi in
/-- A single actual continuous wall-start reflected system, with both original
physical pushes and independent upper Brownian drivers. Both row laws are
the actual displayed Doob semigroups. -/
theorem exists_halfLineBrownianPairWall_continuousCoupling :
    ∃ (ν : Measure C(ℝ≥0,V)) (hν : IsProbabilityMeasure ν),
      letI := hν
      let J (t : ℝ≥0) (f : C(ℝ≥0,V)) :=
        observationIn (halfLineBrownianPairWallStart x) (fun z : V => z.1) (f t)
      ∃ (M : MarkovTransitionFamily HalfLineBrownianPairLive)
        (hJ : ∀ t, StronglyMeasurable (J t)),
      HasCanonicalOneWallReflectedSDER ν halfLineBrownianA halfLineBrownianB (Ioi 0) w true 0 ∧
      (∀ s t : ℝ≥0, s ≤ t → Indep
        (MeasurableSpace.comap (fun f : C(ℝ≥0,V) =>
          canonicalReflectedDriverVector (f t)-canonicalReflectedDriverVector (f s)) inferInstance)
        (canonicalFiltration s) ν) ∧
      iIndepFun (fun i (f : C(ℝ≥0,V)) => (canonicalReflectedDriver i).comp f) ν ∧
      IndepFun (fun f : C(ℝ≥0,V) => canonicalReflectedDriverVector.comp f)
        (fun f => canonicalReflectedLowerRow.comp f) ν ∧
      (∀ᵐ f ∂ν, ∀ t : ℝ≥0, (f t).1 ∈ HalfLineBrownianPairLive ∧ (J t f).val=(f t).1) ∧
      (∀ s t, M.kernel s t=halfLineBrownianPairWallJoint (t-s)) ∧
      HasMarkovFiniteDimensionalLaws ν J (halfLineBrownianPairWallLink x) M ∧
      ν.map (fun f => halfLineBrownianPairWallUpperObservation x (J 0 f))=Measure.dirac x ∧
      HasNaturalMarkovProperty ν (fun t f => halfLineBrownianPairWallUpperObservation x (J t f))
        (fun t => ((measurable_halfLineBrownianPairWallUpperObservation x).comp (hJ t).measurable).stronglyMeasurable)
        halfLineBrownianPairWallTransitions ∧
      HasNaturalMarkovProperty ν (fun t => liveYProjection ∘ J t)
        (fun t => (measurable_liveYProjection.comp (hJ t).measurable).stronglyMeasurable)
        halfLineBrownianPairWallLowerTransitions ∧
      ∀ t, ∀ᵐ f ∂ν, (halfLineBrownianPairWallUpperObservation x (J t f)).val=(f t).1.1 := by
  let μ := halfLineBrownianPairWallInitialFibreMeasure x
  let Pj := (μ.prod P).completion
  let Ξ := InitialProductSpace μ P
  let ℱj := initialProductCompleteFiltration μ P (driverVectorNaturalFiltration B hBm)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_halfLineBrownianPairWallInitialFibreMeasure x
  let _ : IsProbabilityMeasure Pj := completion_probability (μ.prod P)
  let XB (i : Fin 2) (t : ℝ≥0) (ω : Ξ) := B (.inl i) t ω.2
  let z₀ := halfLineBrownianPairWallStart x
  obtain ⟨C,hOriginalInit,hCoherent,hHorizon⟩ := exists_halfLineBrownianPairWall_finiteHorizons P B hB hBm hBi x
  let Z := C.observation
  let τ := C.lifetime
  let Qt (j : ℕ) := nnrealKilledRandomInitialDoobMeasure Pj z₀ Z τ hf η (j : ℝ≥0)
  have data (j : ℕ) := hHorizon (j : ℝ≥0)
  choose hProb tilt hSurv hDrivers hLower A hPush using data
  let _ (j : ℕ) : IsProbabilityMeasure (Qt j) := hProb j
  have hAC (j : ℕ) : Qt j ≪ Pj := (tilt j).absolutelyContinuous
  have hNullJ (N : Set Ξ) (_ : MeasurableSet N) (hZero : Pj N=0) : MeasurableSet[ℱj 0] N :=
    initialProductCompleteFiltration_null_initial μ P _ N hZero
  have hBc (i : Fin 2) : ∀ᵐ ω ∂Pj, Continuous (fun t => XB i t ω) :=
    ((initialProductComplete_brownian μ P (driverVectorNaturalFiltration B hBm)
      (B (.inl i)) (hB (.inl i)) (driverVectorNaturalFiltration_adapted B hBm (.inl i))).1).cont
  have hPhysical : IsLocallyClosed (insert 0 (Ioi (0 : ℝ))) := by
    have he : insert 0 (Ioi (0 : ℝ))=Ici 0 := by
      ext r
      simp only [mem_insert_iff,mem_Ioi,mem_Ici]
      constructor
      · rintro (rfl | hr)
        · exact le_rfl
        · exact hr.le
      · intro hr
        rcases eq_or_lt_of_le hr with he | he
        · exact Or.inl he.symm
        · exact Or.inr he
    rw [he]
    exact isClosed_Ici.isLocallyClosed
  have hCarrier : IsLocallyClosed (HalfLineBrownianPairLive : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ))) :=
    interlacingLiveSet_isLocallyClosed (isClosed_unequalInterlacing 1) hPhysical isOpen_Ioi.isLocallyClosed
  have hX (j : ℕ) : ∀ᵐ ω ∂Qt j, ∀ t ≤ (j : ℝ≥0), ∀ i, (Z t ω).1 i ∈ insert 0 (Ioi (0 : ℝ)) := by
    filter_upwards [(hAC j).ae_le C.live,hSurv j] with ω hL hs t ht
    exact (hL t ((WithTop.coe_le_coe.mpr ht).trans_lt hs)).2.2.1
  obtain ⟨ν,F,hν,hSDER,hVInd,hDInd,hYInd,hF,hWindow,hLaw⟩ :=
    exists_oneWallCanonicalReflectedLaw_of_horizons R w D hPhysical Pj ℱj Z
      C.lowerPush C.upperPush XB τ C.lifetime_isStoppingTime hNullJ C.adapted
      C.lowerPush_adapted C.upperPush_adapted (tilt 0).adapted C.continuous_live
      C.regulator_continuous_live hBc Qt hAC hSurv
      (fun m j hj => hCoherent m j (Nat.cast_le.mpr hj))
      (fun j => (tilt j).brownian) (fun j => (tilt j).coordinate_increment_indep)
      (fun j => (tilt j).vector_increment_indep) hDrivers hLower A
      (fun j => ⟨(hPush j).1,(hPush j).2⟩) hX
  let _ : IsProbabilityMeasure ν := hν
  let Wref := reflectedPathValues Z C.lowerPush C.upperPush XB
  have hFm (j : ℕ) : Measurable (F j) := (hF j).mono (ℱj.le _) le_rfl
  have hEq (j : ℕ) : ∀ᵐ ω ∂Qt j, ∀ t : Iic (j : ℝ≥0), F j ω t=Wref t ω := by
    filter_upwards [(hAC j).ae_le hWindow,hSurv j] with ω hw hs t
    exact hw j hs t
  have hh : Measurable halfLineBrownianH := hHb
  have hPosFin (y : HalfLineBrownianState) : 0<halfLineBrownianH y ∧ halfLineBrownianH y<∞ :=
    ⟨ENNReal.ofReal_pos.mpr (y.property.2 0),ENNReal.ofReal_lt_top⟩
  have hPairEigen (t : ℝ≥0) (z : HalfLineBrownianPairLive) : ∫⁻ z', hf z' ∂K t z=η t*hf z :=
    eigen_comp_projection measurable_liveYProjection (K t) _
      ((Y).actualOneWallUnequalSemigroupKernel_project_y G R D hNull hc₁ hk₁
        0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q v q huv halfLineBrownian_upperSigma t)
      hh (halfLineBrownianPair_lowerEigen t) z
  have hK₀ := actualOneWallUnequalSemigroupKernel_zero (n := 0) Y G R D hNull hc₁ hk₁
    0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q v
  have hKadd := actualOneWallUnequalSemigroupKernel_add (n := 0) Y G R D hNull hc₁ hk₁
    0 halfLineBrownian_lipschitz scalarLinearYWModulus hN q q v huv halfLineBrownian_upperSigma
  obtain ⟨hState,hInit,M,hJ,hM,hNatural⟩ := canonicalJointDoobMarkov_of_horizons
    hCarrier z₀ (fun z : V => z.1) continuous_fst Pj ℱj Wref Z (fun _ _ => rfl) τ
    C.lifetime_isStoppingTime C.adapted C.live K hK₀ hKadd hf (hh.comp measurable_liveYProjection)
    (fun z => hPosFin (liveYProjection z)) η
    (fellerDoobEigenvalue_zero 0) (fellerDoobEigenvalue_pos_finite 0)
    (fellerDoobEigenvalue_add 0) hPairEigen (C.killed z₀) C.lifetime_pos Qt (fun _ => rfl)
    ν F hFm hLaw hEq
  let J (t : ℝ≥0) (f : C(ℝ≥0,V)) := observationIn z₀ (fun z : V => z.1) (f t)
  have hFDD : HasMarkovFiniteDimensionalLaws ν J (halfLineBrownianPairWallLink x) M := by
    have h := markovFDD_of_natural_markov ν J hJ M hNatural
    rwa [hInit,hOriginalInit] at h
  have hMK (s t : ℝ≥0) : M.kernel s t=halfLineBrownianPairWallJoint (t-s) := by
    simpa only [halfLineBrownianPairWallJoint,fellerDoobEigenvalue,zero_mul,Real.exp_zero,ENNReal.ofReal_one] using hM s t
  obtain ⟨hUpperInit,hUpperMark⟩ := halfLineBrownianPairWall_upperMarkov ν x J
    (fun t => (hJ t).measurable) M hMK hFDD
  have hLowerMark := halfLineBrownianPairWall_lowerMarkov ν x J (fun t => (hJ t).measurable) M hMK hFDD
  refine ⟨ν,hν,M,hJ,hSDER,hVInd,hDInd,hYInd,?_,hMK,hFDD,hUpperInit,hUpperMark,hLowerMark,?_⟩
  · filter_upwards [hState] with f hs t
    exact ⟨(hs t) ▸ (J t f).property,hs t⟩
  · intro t
    filter_upwards [halfLineBrownianPairWall_ae_upper_at ν x J (fun t => (hJ t).measurable) M hMK hFDD t,hState]
      with f ht hs
    exact (observationIn_coe_of_mem x id _ ht).trans (congrArg Prod.fst (hs t))

end InterlacingDiffusions.Stochastic.ScalarStartLaw
