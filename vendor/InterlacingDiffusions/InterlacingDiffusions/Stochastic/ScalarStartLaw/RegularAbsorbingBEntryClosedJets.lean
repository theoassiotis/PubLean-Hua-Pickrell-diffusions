module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RegularAbsorbingCEntryClosedJets
public import InterlacingDiffusions.Stochastic.C12RegularBlockRowFamily
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RegularAbsorbingPrimitiveJets

/-! Closed absorbing-wall backward jets for the primal cumulative B row. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 550000

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily

private theorem reflected_flux_to_primal {a b m g gx : ℝ} (ha : a ≠ 0) :
    -(a*m*gx) = a*(-(-(b/a)*m*g + m*gx)) + b*(-(m*g)) := by
  field_simp [ha]
  ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I true wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
    scalarFellerUpperN a b I c k q₀.val = ⊤)

local notation "mhat" => scalarScaleDensity a b c k

include R D G Y R' D' hd hNull hc hk hbd hρ hNoise q₀ u v huv hEnd in
/-- Positive-time jets of the actual primal inclusive CDF, with its
physical value one at the regular absorbing left wall. -/
theorem exists_regularAbsorbingLeft_absorbedCDF_closed_backward_jets (n : ℕ) :
    ∃ U : I → ℝ → ℝ → ℝ,
      (∀ z t, 0 < t → EqOn (U z t) (fun x => X.absorbedRealCDF t.toNNReal x z.val)
        (Ioc wall (W.cutoff n))) ∧
      ∃ J : C12JointFamilyOn
          (Ioi (0 : ℝ) ×ˢ oneWallRegularExtendedInterval true wall (W.cutoff n)) U,
        (∀ z t, 0 < t → ∀ x ∈ Icc (W.lower n) (W.upper n),
          (J.jets z).time t x = a x * (J.jets z).hessian t x 1 1 + b x * (J.jets z).space t x 1) ∧
        (∀ z t, 0 < t → U z t wall = 1 ∧ (J.jets z).time t wall = 0) := by
  let r := W.cutoff n
  let S := Ioi (0 : ℝ)
  let K := Icc (2*wall-r) r
  let Q := S ×ˢ K
  have hlr : wall < r := W.wall_gap n
  have hwK : wall ∈ K := ⟨by change 2*wall-r ≤ wall; linarith,hlr.le⟩
  obtain ⟨j,hj⟩ := W.exists_strictly_larger_chart n
  obtain ⟨i,hi⟩ := W.covers c hc
  let m := max i j
  have hrr : r < W.cutoff m :=
    (show r < W.cutoff j from hj.2).trans_le (W.ordered j m (le_max_right _ _))
  have hcm : c < W.cutoff m :=
    (show c < W.cutoff i from hi).trans_le (W.ordered i m (le_max_left _ _))
  have hSide (x : ℝ) (hx : x ∈ I) : wall < x :=
    W.strict_side_of_mem R.ordConnected D.endpoint_outside hx
  obtain ⟨M,Rext,hM,hRext,hMphys,hRphys,hDxM⟩ := exists_regularAbsorbingLeft_scaleContinuation R D
    (W.wall_gap m).le (W.chart_subset m) (c := c) (k := k) ⟨(hSide c hc).le,hcm.le⟩
  let kd := 1/(a c*k)
  have hkd : 0 < kd := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  have hEndD := regularAbsorbingLeft_dual_opposite_nonregular R R' hd hc hk q₀ hEnd
  let phat := Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc hkd
  let Adual := regularAbsorbingLeftDEntry_of_oneWall Y G R' D' hNull hc hkd
    L hbd hρ hNoise q₀ u v huv hEndD
  obtain ⟨JD,hPDE,hDwall⟩ := Adual.regular_jets m
  let O := oneWallRegularExtendedInterval true wall (W.cutoff m)
  let dualDensity (z : I) (t x : ℝ) := phat t.toNNReal u v (oneWallRegularArgument true wall x) z.val
  let normalizer (z : I) := (mhat z.val)⁻¹
  have hNorm : Continuous normalizer :=
    ((R.scaleDensity_continuousOn hc k).comp_continuous continuous_subtype_val (fun z => z.property)).inv₀
      (fun z => (scalarScaleDensity_pos a b c hk z.val).ne')
  let normalizedDual (z : I) (t x : ℝ) := normalizer z * (dualDensity z t x - 0)
  let normalizedDualJets : C12JointFamilyOn (S ×ˢ O) normalizedDual := JD.scalarAffine_terminal normalizer hNorm 0
  have hReg (z : I) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ Icc wall (W.cutoff m)) :
      (normalizedDualJets.jets z).time t x = a x * (normalizedDualJets.jets z).hessian t x 1 1 + d x * (normalizedDualJets.jets z).space t x 1 := by
    simp only [normalizedDualJets,C12JointFamilyOn.scalarAffine_terminal,C12JetsOn.scalarAffine,
      _root_.smul_apply,smul_eq_mul]
    rw [hPDE z t ht x hx]
    ring
  have hDualNeumann (z : I) (t : ℝ) (ht : 0 < t) : (normalizedDualJets.jets z).space t wall 1 = 0 := by
    simp only [normalizedDualJets,C12JointFamilyOn.scalarAffine_terminal,C12JetsOn.scalarAffine,
      _root_.smul_apply,smul_eq_mul,hDwall z t ht,mul_zero]
  let weightedDensity (z : I) (t x : ℝ) := M x * normalizedDual z t x
  let weightedTimeJet (z : I) (t x : ℝ) := M x * (normalizedDualJets.jets z).time t x
  let cdf (z : I) (t x : ℝ) := 1 - ∫ y in wall..x, weightedDensity z t y
  let cdfTime (z : I) (t x : ℝ) := -(∫ y in wall..x, weightedTimeJet z t y)
  let cdfSpace (z : I) (t x : ℝ) := -weightedDensity z t x
  let cdfSpaceSecond (z : I) (t x : ℝ) :=
    -((-Rext x * M x) * normalizedDual z t x + M x * (normalizedDualJets.jets z).space t x 1)
  have hKO : K ⊆ O := fun x hx => by
    change 2*wall-W.cutoff m < x ∧ x < W.cutoff m
    have hx₁ : 2*wall-r ≤ x := hx.1
    exact ⟨by linarith,hx.2.trans_lt hrr⟩
  have hOpenO : IsOpen O := isOpen_Ioo
  have hMul : Continuous (fun p : (ℝ × ℝ) × I => M p.1.2) :=
    hM.comp continuous_fst.snd
  have hMv : ContinuousOn (fun p : (ℝ × ℝ) × I => weightedDensity p.2 p.1.1 p.1.2) ((S ×ˢ O) ×ˢ univ) :=
    hMul.continuousOn.mul normalizedDualJets.value
  have hMvt : ContinuousOn (fun p : (ℝ × ℝ) × I => weightedTimeJet p.2 p.1.1 p.1.2) ((S ×ˢ O) ×ˢ univ) :=
    hMul.continuousOn.mul normalizedDualJets.time
  have hCspace : ContinuousOn (fun p : (ℝ × ℝ) × I => (normalizedDualJets.jets p.2).space p.1.1 p.1.2 1)
      ((S ×ˢ O) ×ˢ univ) :=
    (ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).continuous.comp_continuousOn normalizedDualJets.space
  obtain ⟨J,hEval⟩ : ∃ J : C12JointFamilyOn Q cdf, ∀ z t x,
      (J.jets z).time t x = cdfTime z t x ∧ (J.jets z).space t x 1 = cdfSpace z t x ∧
      (J.jets z).hessian t x 1 1 = cdfSpaceSecond z t x :=
    exists_absorbingLeft_weightedPrimitiveC12 hlr hOpenO hKO M (fun x => -Rext x * M x) hM
      (hRext.neg.mul hM) hDxM normalizedDual normalizedDualJets 1
  have hPhysO (x : ℝ) (hx : x ∈ Ico wall (W.cutoff m)) : x ∈ O := by
    change 2*wall-W.cutoff m < x ∧ x < W.cutoff m
    exact ⟨by linarith [hx.1,W.wall_gap m],hx.2⟩
  have hMod (x : ℝ) (hx : x ∈ Icc (W.lower n) (W.upper n)) : x ∈ Icc wall (W.cutoff m) :=
    ⟨hx.1,hx.2.trans hrr.le⟩
  have hVol (z : I) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ Ioc wall (W.cutoff n)) :
      (Y.law ⟨z.val,mem_insert_of_mem wall z.property⟩ t.toNNReal).real (Icc wall x) =
        ∫ y in wall..x, weightedDensity z t y := by
    let κ := Y.realTimeKernel hNull R' D' L hbd hρ hNoise
    have hK : κ t.toNNReal z.val = Y.law ⟨z.val,mem_insert_of_mem wall z.property⟩ t.toNNReal := by
      change Y.realStartKernel hNull R' D' L hbd hρ hNoise (z.val,t.toNNReal) = _
      exact Y.realStartKernel_apply_of_mem hNull R' D' L hbd hρ hNoise (z.val,t.toNNReal)
        (mem_insert_of_mem wall z.property)
    have hPos := Real.toNNReal_pos.mpr ht
    have hDen := Adual.law_eq t.toNNReal hPos z.val (mem_insert_of_mem wall z.property)
    have hAEm : (fun y => phat t.toNNReal u v z.val y) =ᵐ[volume.restrict (Ioc wall x)] weightedDensity z t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hym : y ∈ Icc wall (W.cutoff m) := ⟨hy.1.le,hy.2.trans (hx.2.trans hrr.le)⟩
      have hyI := W.inside m ⟨hy.1,hym.2⟩
      have hSym := regularAbsorbingLeftDEntry_speed_symmetry Y G R' D' hNull hc hkd
        L hbd hρ hNoise q₀ u v huv hEndD hPos z ⟨y,hyI⟩
      have hSpeed := regularAbsorbingLeft_dual_speedDensity_eq_scaleDensity R hd hc hk
      change phat t.toNNReal u v z.val y * scalarSpeedDensity a d c kd z.val =
        phat t.toNNReal u v y z.val * scalarSpeedDensity a d c kd y at hSym
      rw [hSpeed z.property,hSpeed hyI] at hSym
      have hFold : oneWallRegularArgument true wall y = y := lowerNeumannArgument_of_le hy.1.le
      unfold weightedDensity normalizedDual dualDensity normalizer
      rw [hMphys hym,hFold,sub_zero]
      have hne := (scalarScaleDensity_pos a b c hk z.val).ne'
      calc
        _ = (phat t.toNNReal u v z.val y * mhat z.val) / mhat z.val :=
          (mul_div_cancel_right₀ _ hne).symm
        _ = (phat t.toNNReal u v y z.val * mhat y) * (mhat z.val)⁻¹ := by
          rw [hSym,div_eq_mul_inv]
        _ = _ := by
          rw [mul_comm (phat t.toNNReal u v y z.val) (mhat y),mul_assoc,
            mul_comm (phat t.toNNReal u v y z.val) (mhat z.val)⁻¹]
    have hCv : ContinuousOn (weightedDensity z t) (Icc wall x) :=
      hMv.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
        (fun y hy => ⟨⟨ht,hPhysO y ⟨hy.1,hy.2.trans_lt (hx.2.trans_lt hrr)⟩⟩,mem_univ z⟩)
    have hInt : IntegrableOn (weightedDensity z t) (Ioc wall x) :=
      (hCv.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hNN : ∀ᵐ y ∂volume.restrict (Ioc wall x), 0 ≤ weightedDensity z t y := by
      filter_upwards [hAEm,ae_restrict_mem measurableSet_Ioc] with y he hy
      rw [← he]
      exact Adual.nonneg t.toNNReal hPos z.val (mem_insert_of_mem wall z.property) y
        (W.inside m ⟨hy.1,hy.2.trans (hx.2.trans hrr.le)⟩)
    have hIoc : Ioc wall x ⊆ I := fun y hy =>
      W.inside m ⟨hy.1,hy.2.trans (hx.2.trans hrr.le)⟩
    rw [← hK,measureReal_def,hDen,withDensity_apply _ measurableSet_Icc,
      ← restrict_Ioc_eq_restrict_Icc,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr hIoc,intervalIntegral.integral_of_le hx.1.le]
    change (∫⁻ y in Ioc wall x, ENNReal.ofReal (phat t.toNNReal u v z.val y)).toReal = _
    have hLeq : ∫⁻ y in Ioc wall x, ENNReal.ofReal (phat t.toNNReal u v z.val y) =
        ∫⁻ y in Ioc wall x, ENNReal.ofReal (weightedDensity z t y) :=
      lintegral_congr_ae (hAEm.mono fun _ h => congrArg ENNReal.ofReal h)
    rw [hLeq,← ofReal_integral_eq_lintegral_ofReal hInt hNN,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hNN)]
  have hEq (z : I) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ Ioc wall (W.cutoff n)) :
      cdf z t x = X.absorbedRealCDF t.toNNReal x z.val := by
    have hxI := W.inside n hx
    have hComp := regularAbsorbingLeft_absorbedRealCDF_complement X Y R D' hd hNull hc hk
      q₀ hEnd (Real.toNNReal_pos.mpr ht) ⟨x,hxI⟩ z
    rw [Y.absorbedRealCDF_eq_regularWall_side_law R' D'
      ⟨z.val,mem_insert_of_mem wall z.property⟩ t.toNNReal ⟨x,hxI⟩] at hComp
    change X.absorbedRealCDF t.toNNReal x z.val =
      1-(Y.law ⟨z.val,mem_insert_of_mem wall z.property⟩ t.toNNReal).real (Icc wall x) at hComp
    rw [hVol z t ht x hx] at hComp
    exact hComp.symm
  let flux (z : I) (t x : ℝ) := (a x * M x) * (normalizedDualJets.jets z).space t x 1
  have hFlux (z : I) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ Icc (W.lower n) (W.upper n)) :
      ∫ y in wall..x, weightedTimeJet z t y = flux z t x := by
    have hWallP : flux z t wall = 0 := by simp [flux,hDualNeumann z t ht]
    have hCO : Icc wall x ⊆ O := fun y hy => hPhysO y ⟨hy.1,hy.2.trans_lt (hx.2.trans_lt hrr)⟩
    have hConA : ContinuousOn a (Icc wall x) :=
      (D.continuousOn_compact R (W.chart_subset m)).1.mono
        (Icc_subset_Icc le_rfl (hx.2.trans hrr.le))
    let eval (y : ℝ) : (ℝ × ℝ) × I := ((t,y),z)
    have hEvalC : Continuous eval := (continuous_const.prodMk continuous_id).prodMk continuous_const
    have hEvalM : MapsTo eval (Icc wall x) ((S ×ˢ O) ×ˢ univ) :=
      fun y hy => ⟨⟨ht,hCO hy⟩,mem_univ z⟩
    have hSpace := hCspace.comp (f := eval) hEvalC.continuousOn hEvalM
    change ContinuousOn (fun y => (normalizedDualJets.jets z).space t y 1) (Icc wall x) at hSpace
    have hCon : ContinuousOn (flux z t) (Icc wall x) :=
      (hConA.mul hM.continuousOn).mul hSpace
    have hFI := hMvt.comp (f := eval) hEvalC.continuousOn hEvalM
    change ContinuousOn (weightedTimeJet z t) (Icc wall x) at hFI
    have hDer (y : ℝ) (hy : y ∈ Ioo wall x) : HasDerivAt (flux z t) (weightedTimeJet z t y) y := by
      have hyC : y ∈ Icc wall (W.cutoff m) := ⟨hy.1.le,hy.2.le.trans (hx.2.trans hrr.le)⟩
      have hyI := W.inside m ⟨hy.1,hyC.2⟩
      have hyO := hCO (Ioo_subset_Icc_self hy)
      have hCoeff : HasDerivAt (fun y => a y * M y) (d y * M y) y := by
        have hDA := (R.diffusion.differentiableOn_one y hyI).differentiableAt (R.isOpen.mem_nhds hyI)
        apply (hDA.hasDerivAt.mul (hDxM y)).congr_deriv
        rw [hRphys hyC,hd hyI]
        field_simp [(R.positive y hyI).ne']
        ring
      have hSec : HasDerivAt (fun x => (normalizedDualJets.jets z).space t x 1) ((normalizedDualJets.jets z).hessian t y 1 1) y := by
        apply ((normalizedDualJets.jets z).scalar_hasDerivAt_second (isOpen_Ioi.prod hOpenO) ⟨ht,hyO⟩).congr_of_eventuallyEq
        filter_upwards [hOpenO.mem_nhds hyO] with w hw
        exact ((normalizedDualJets.jets z).scalar_hasDerivAt_space ⟨ht,hw⟩).deriv.symm
      apply (hCoeff.mul hSec).congr_deriv
      unfold weightedTimeJet
      rw [hReg z t ht y hyC]
      ring
    have hxl : wall ≤ x := hx.1
    have hInt : IntervalIntegrable (weightedTimeJet z t) volume wall x := hFI.intervalIntegrable_of_Icc hxl
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxl hCon hDer hInt,hWallP,sub_zero]
  let U := S ×ˢ oneWallRegularExtendedInterval true wall (W.cutoff n)
  have hUK : U ⊆ Q := prod_mono Subset.rfl Ioo_subset_Icc_self
  refine ⟨cdf,hEq,J.mono hUK,?_,?_⟩
  · intro z t ht x hx
    obtain ⟨h₀,h₁,h₂⟩ := hEval z t x
    change (J.jets z).time t x = a x * (J.jets z).hessian t x 1 1 + b x * (J.jets z).space t x 1
    rw [h₀,h₁,h₂]
    change -(∫ y in wall..x, weightedTimeJet z t y) = _
    rw [hFlux z t ht x hx]
    unfold cdfSpace cdfSpaceSecond weightedDensity flux
    rw [hRphys (hMod x hx)]
    exact reflected_flux_to_primal (D.positive_on_compact R (W.chart_subset m) x (hMod x hx)).ne'
  · intro z t ht
    refine ⟨by simp [cdf],?_⟩
    change (J.jets z).time t wall = 0
    rw [(hEval z t wall).1]
    simp [cdfTime]


include R D G Y R' D' hd hNull hc hk hbd hρ hNoise q₀ u v huv hEnd in
/-- The actual B row, including its terminal speed and fixed rank
subtraction, has the mixed regular-wall backward jets. -/
theorem exists_regularAbsorbingLeft_BEntry_closed_backward_jets (n : ℕ) (shift : ℝ) :
    ∃ V : I → ℝ → ℝ → ℝ,
      (∀ z t, 0 < t → EqOn (V z t)
        (fun x => mhat z.val * (X.absorbedRealCDF t.toNNReal x z.val-shift))
        (Ioc wall (W.cutoff n))) ∧
      ∃ J : C12JointFamilyOn
          (Ioi (0 : ℝ) ×ˢ oneWallRegularExtendedInterval true wall (W.cutoff n)) V,
        (∀ z t, 0 < t → ∀ x ∈ Icc (W.lower n) (W.upper n),
          (J.jets z).time t x = a x * (J.jets z).hessian t x 1 1 + b x * (J.jets z).space t x 1) ∧
        (∀ z t, 0 < t → V z t wall = mhat z.val*(1-shift) ∧ (J.jets z).time t wall = 0) := by
  obtain ⟨U,hEq,J,hP,hWall⟩ := exists_regularAbsorbingLeft_absorbedCDF_closed_backward_jets
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd n
  let V (z : I) (t x : ℝ) := mhat z.val * (U z t x-shift)
  have hm : Continuous (fun z : I => mhat z.val) :=
    (R.scaleDensity_continuousOn hc k).comp_continuous continuous_subtype_val (fun z => z.property)
  let K := J.scalarAffine_terminal (fun z => mhat z.val) hm shift
  refine ⟨V,?_,K,?_,?_⟩
  · intro z t ht x hx
    unfold V
    rw [hEq z t ht hx]
  · intro z t ht x hx
    simp only [K,C12JointFamilyOn.scalarAffine_terminal,C12JetsOn.scalarAffine,
      _root_.smul_apply,smul_eq_mul]
    rw [hP z t ht x hx]
    ring
  · intro z t ht
    obtain ⟨hU,hT⟩ := hWall z t ht
    simp [V,K,hU,hT,C12JointFamilyOn.scalarAffine_terminal,C12JetsOn.scalarAffine]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
