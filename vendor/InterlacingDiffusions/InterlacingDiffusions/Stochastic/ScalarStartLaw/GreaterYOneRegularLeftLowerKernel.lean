module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftScalarKernels
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftTypedReflection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightInteriorKernel

/-! The lower Karlin–McGregor kernel for a regular absorbing primal left
endpoint. The lower motion reflects there. The interior observation
kernel retains the exact reflecting dual determinant under orientation
reflection. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ}
  {E : ScalarInteriorExhaustion I c} {W : ScalarOneWallExhaustion I true wall}
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val) (hN : scalarFellerUpperN a b I c k q₀.val = ⊤)
  {n : ℕ}

local notation "Lower" => interiorStrictChamber (insert wall I) (n+1)
local notation "LowerI" => interiorStrictChamber I (n+1)
local notation "Row" => Fin (n+1) → ℝ
local notation "hkd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "pd" => Y.averagedDensity G hNull R' D' L hb hρ hNoise hc hkd
local notation "hOpp" => Or.inl (regularAbsorbing_oneWall_dual_oppositeSigma
  (isLower := true) R R' hd hc hk q₀ hN)
local notation "iY" => regularInteriorUpperInclusion (I := I) (wall := wall) (m := n+1)
local notation "hiY" => measurableEmbedding_regularInteriorUpperInclusion (I := I) (wall := wall) (m := n+1) R.isOpen

/-- The Borel collision-killed lower kernel, including starts at the
physical reflecting endpoint. -/
abbrev actualGreaterYOneRegularLeftLowerKernel : ℝ≥0 → Kernel Lower Lower :=
  Y.actualOneWallUpperKernel G R' D' hNull hc hkd L hb hρ hNoise u v

local notation "K" => actualGreaterYOneRegularLeftLowerKernel (n := n) Y G R R' D' hNull hc hk L hb hρ hNoise u v

/-- The lower kernel on interior observation coordinates. -/
def actualGreaterYOneRegularLeftInteriorLowerKernel (t : ℝ≥0) : Kernel LowerI LowerI :=
  regularInteriorUpperKernel R.isOpen (K t)

local notation "Ki" => actualGreaterYOneRegularLeftInteriorLowerKernel (n := n)
  Y G R R' D' hNull hc hk L hb hρ hNoise u v

@[simp] theorem actualGreaterYOneRegularLeftInteriorLowerKernel_zero : Ki 0 = Kernel.id := by
  rw [actualGreaterYOneRegularLeftInteriorLowerKernel,regularInteriorUpperKernel,actualGreaterYOneRegularLeftLowerKernel,
    Y.actualOneWallUpperKernel_zero G R' D' hNull hc hkd L hb hρ hNoise u v,kernelOnEmbeddedCarrier_id]

include hd q₀ huv hN in
theorem map_actualGreaterYOneRegularLeftLowerKernel_pos {t : ℝ≥0} (ht : 0 < t) (x : Lower) :
    Measure.map Subtype.val (K t x) = (volume.restrict (LowerI : Set Row)).withDensity
      (fun y => ENNReal.ofReal (determinantKernel (pd t u v) x.val y)) :=
  Y.map_actualOneWallUpperKernel_pos G R' D' hNull hc hkd L hb hρ hNoise u v q₀ huv hOpp ht x

include hd q₀ huv hN in
private theorem leftLowerKernel_supportsInterior (t : ℝ≥0) (x : LowerI) :
    ∀ᵐ z ∂K t (iY x), z ∈ range iY := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [actualGreaterYOneRegularLeftLowerKernel,Y.actualOneWallUpperKernel_zero G R' D' hNull hc hkd L hb hρ hNoise u v,Kernel.id_apply]
    exact (ae_dirac_iff (hiY).measurableSet_range).mpr (mem_range_self x)
  apply ae_regularInteriorUpperInclusion_of_density R.isOpen (K t) (iY x)
  exact map_actualGreaterYOneRegularLeftLowerKernel_pos Y G R R' D' hd hNull hc hk L hb hρ hNoise
    q₀ u v huv hN ht (iY x)

include hd q₀ huv hN in
/-- The actual positive-time lower determinant on the strict interior
has the original left reflecting dual density in every entry. -/
theorem map_actualGreaterYOneRegularLeftInteriorLowerKernel_pos {t : ℝ≥0} (ht : 0 < t) (x : LowerI) :
    Measure.map Subtype.val (Ki t x) = (volume.restrict (LowerI : Set Row)).withDensity
      (fun y => ENNReal.ofReal (determinantKernel (pd t u v) x.val y)) := by
  have h := map_kernelOnEmbeddedCarrier hiY (K t) x
    (leftLowerKernel_supportsInterior Y G R R' D' hd hNull hc hk L hb hρ hNoise q₀ u v huv hN t x)
  have hMap : (Measure.map (Subtype.val ∘ iY) (Ki t x)) = Measure.map Subtype.val (K t (iY x)) := by
    rw [← Measure.map_map measurable_subtype_coe (hiY).measurable]
    exact congrArg (Measure.map Subtype.val) h
  rw [show (Subtype.val : LowerI → Row) = Subtype.val ∘ iY from rfl,hMap]
  exact map_actualGreaterYOneRegularLeftLowerKernel_pos Y G R R' D' hd hNull hc hk L hb hρ hNoise
    q₀ u v huv hN ht (iY x)

include hd q₀ huv hN in
theorem actualGreaterYOneRegularLeftInteriorLowerKernel_add (s t : ℝ≥0) :
    Ki (s+t) = Ki t ∘ₖ Ki s := by
  unfold actualGreaterYOneRegularLeftInteriorLowerKernel regularInteriorUpperKernel actualGreaterYOneRegularLeftLowerKernel
  have hAdd := Y.actualOneWallUpperKernel_add (n := n) G R' D' hNull hc hkd L hb hρ hNoise u v q₀ huv hOpp s t
  rw [hAdd]
  have hSupport := leftLowerKernel_supportsInterior (n := n) Y G R R' D' hd hNull hc hk L hb hρ hNoise q₀ u v huv hN
  apply kernelOnEmbeddedCarrier_comp hiY _ _ (hSupport s) (hSupport t)
  simpa only [← hAdd] using hSupport (s+t)

include hd q₀ huv hN in
theorem actualGreaterYOneRegularLeftInteriorLowerKernel_isFinite (t : ℝ≥0) : IsFiniteKernel (Ki t) := by
  have hMass (z : Lower) : K t z univ ≤ 1 := by
    rcases eq_zero_or_pos t with rfl | ht
    · rw [actualGreaterYOneRegularLeftLowerKernel,Y.actualOneWallUpperKernel_zero G R' D' hNull hc hkd L hb hρ hNoise u v,
        Kernel.id_apply,Measure.dirac_apply_of_mem (mem_univ _)]
    exact (Y.actualOneWallUpperKernel_properties G R' D' hNull hc hkd L hb hρ hNoise u v q₀ huv hOpp ht z).2
  let _ : IsFiniteKernel (K t) := ⟨⟨1,ENNReal.one_lt_top,hMass⟩⟩
  exact regularInteriorUpperKernel_isFinite R.isOpen (K t)

/-- The physical strict lower chamber retains its reflecting endpoint
under spatial orientation reversal. -/
def greaterYOneRegularLeftLowerReflection (I : Set ℝ) (wall : ℝ) (n : ℕ) :
    interiorStrictChamber (insert wall I) (n+1) ≃ᵐ
      interiorStrictChamber (insert (-wall) ((fun z : ℝ => -z) ⁻¹' I)) (n+1) :=
  restrict_measurableEquiv_of_mem_iff (greaterYRowReflection (n+1)) fun x => by
    refine and_congr (strictMono_reverseNegate_iff x) ?_
    have hCoord (i : Fin (n+1)) :
        greaterYRowReflection (n+1) x i ∈ insert (-wall) ((fun z : ℝ => -z) ⁻¹' I) ↔
          x i.rev ∈ insert wall I := by
      change -x i.rev ∈ insert (-wall) ((fun z : ℝ => -z) ⁻¹' I) ↔ x i.rev ∈ insert wall I
      simp only [mem_insert_iff,mem_preimage,neg_inj,neg_neg]
    exact ⟨fun hx i => by simpa only [Fin.rev_rev] using (hCoord i.rev).mp (hx i.rev),
      fun hx i => (hCoord i).mpr (hx i.rev)⟩

section Reflection

local notation "Iᵣ" => (fun z : ℝ => -z) ⁻¹' I
local notation "aᵣ" => fun z : ℝ => a (-z)
local notation "bᵣ" => fun z : ℝ => -b (-z)
local notation "dᵣ" => fun z : ℝ => -d (-z)

variable {Eᵣ : ScalarInteriorExhaustion ((fun z : ℝ => -z) ⁻¹' I) (-c)}
  {Wᵣ : ScalarOneWallExhaustion ((fun z : ℝ => -z) ⁻¹' I) false (-wall)}
  (Yᵣ : OneWallLifetimeKernelFamily (fun z => a (-z)) (fun z => -d (-z)) Wᵣ hB.neg ℱ
    (fun t => (hBa t).neg) (indep_brownianIncrement_neg ℱ hind))
  (Gᵣ : LifetimeScalarKernelFamily (fun z => a (-z)) (fun z => deriv (fun y => a (-y)) z-(-d (-z)))
    Eᵣ hB.neg ℱ (fun t => (hBa t).neg) (indep_brownianIncrement_neg ℱ hind))
  (uᵣ vᵣ : ↑((fun z : ℝ => -z) ⁻¹' I : Set ℝ)) (huvᵣ : uᵣ.val < vᵣ.val)

local notation "e" => greaterYRowReflection (n+1)
local notation "ie" => greaterYInteriorChamberReflection I (n+1)
local notation "pe" => greaterYOneRegularLeftLowerReflection I wall n
local notation "Lowerᵣ" => interiorStrictChamber (insert (-wall) Iᵣ) (n+1)
local notation "LowerIᵣ" => interiorStrictChamber Iᵣ (n+1)
local notation "hcᵣ" => (reflectedScalarStart (⟨c,hc⟩ : I)).property
local notation "hbᵣ" => lipschitzOnWith_reflectSpace hb
local notation "hNoiseᵣ" => scalarNoiseBound_reflectSpace hNoise
local notation "Dᵣ'" => ScalarRegularEndpointLimits.reflectSpace R' D'
local notation "q₀ᵣ" => reflectedScalarStart q₀
local notation "hkdᵣ" => one_div_pos.mpr (mul_pos (R.reflectSpace.positive (-c) hcᵣ) hk)
local notation "pdᵣ" => Yᵣ.averagedDensity Gᵣ hNull R'.reflectSpace Dᵣ' L hbᵣ hρ hNoiseᵣ hcᵣ hkdᵣ
local notation "Kᵣ" => Yᵣ.actualRegularAbsorbingRightLowerKernel (n := n)
  Gᵣ R.reflectSpace R'.reflectSpace Dᵣ' hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ uᵣ vᵣ
local notation "Kiᵣ" => actualGreaterYOneRegularRightInteriorLowerKernel (n := n)
  Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣ' hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ uᵣ vᵣ

private theorem map_restrict_lowerChamber_greaterYRowReflection :
    ((volume : Measure Row).restrict LowerIᵣ).map e = volume.restrict LowerI := by
  have hPre : e ⁻¹' (LowerI : Set Row) = LowerIᵣ := by
    ext z
    change e z ∈ (LowerI : Set Row) ↔ z ∈ (LowerIᵣ : Set Row)
    constructor
    · intro hz
      simpa only [show (ie ⟨e z,hz⟩).val = z from (e).left_inv z] using (ie ⟨e z,hz⟩).property
    · intro hz
      exact ((ie).symm ⟨z,hz⟩).property
  have hVol : volume.map e = (volume : Measure Row) :=
    (measurePreserving_reverseNegateCoordinates (Fin.revPerm (n := n+1))).map_eq
  rw [← hPre,← (e).measurableEmbedding.restrict_map,hVol]

include hd q₀ huv hN huvᵣ in
private theorem leftLowerDeterminant_reflectSpace {t : ℝ≥0} (ht : 0 < t)
    (x : Lower) (y : LowerI) : determinantKernel (pdᵣ t uᵣ vᵣ) (e x.val) (e y.val) =
      determinantKernel (pd t u v) x.val y.val := by
  let M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of (fun i j => pd t u v (x.val i) (y.val j))
  have hEntry (i j : Fin (n+1)) : pdᵣ t uᵣ vᵣ (e x.val i) (e y.val j) =
      M (Fin.revPerm i) (Fin.revPerm j) := by
    have hEq := oneWallAveragedDensity_reflectSpace_right_of_left Y G Yᵣ Gᵣ R' D' hNull hc
      hkd L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hOpp ht
      ⟨x.val i.rev,x.property.2 i.rev⟩ ⟨y.val j.rev,y.property.2 j.rev⟩
    change pdᵣ t uᵣ vᵣ (-x.val i.rev) (-y.val j.rev) = pd t u v (x.val i.rev) (y.val j.rev)
    simpa only [neg_neg] using hEq
  change (Matrix.of (fun i j => pdᵣ t uᵣ vᵣ (e x.val i) (e y.val j))).det = M.det
  have hM : Matrix.of (fun i j => pdᵣ t uᵣ vᵣ (e x.val i) (e y.val j)) = M.submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    exact hEntry i j
  rw [hM,Matrix.det_submatrix_equiv_self]

include q₀ huv huvᵣ hN hd in
/-- Conjugacy of the actual autonomous lower kernels on the entire physical
chamber, including starts at the regular reflecting wall. -/
theorem actualGreaterYOneRegularLeftLowerKernel_eq_transport (t : ℝ≥0) :
    K t = transportKernelBetween pe pe (Kᵣ t) := by
  rcases eq_zero_or_pos t with rfl | ht
  · simp only [actualGreaterYOneRegularLeftLowerKernel,OneWallLifetimeKernelFamily.actualRegularAbsorbingRightLowerKernel,
      OneWallLifetimeKernelFamily.actualOneWallUpperKernel_zero]
    exact (transportKernel_id pe).symm
  have hNᵣ : scalarFellerLowerN aᵣ bᵣ Iᵣ (-c) k (q₀ᵣ).val = ⊤ := by
    change scalarFellerLowerN aᵣ bᵣ Iᵣ (-c) k (-q₀.val) = ⊤
    rwa [scalarFellerLowerN_reflectSpace]
  have hdᵣ : EqOn dᵣ (fun z => deriv aᵣ z-bᵣ z) Iᵣ := by
    intro z hz
    exact (congrArg Neg.neg (hd (show -z ∈ I from hz))).trans (scalarDualDrift_reflectSpace R hz).symm
  apply Kernel.ext
  intro x
  apply (MeasurableEmbedding.subtype_coe (measurableSet_oneWallUpperState R.isOpen.measurableSet)).map_injective
  rw [map_actualGreaterYOneRegularLeftLowerKernel_pos Y G R R' D' hd hNull hc hk L hb hρ hNoise q₀ u v huv hN ht,
    transportKernelBetween_apply,Measure.map_map measurable_subtype_coe (pe).symm.measurable]
  rw [show (Subtype.val : Lower → Row) ∘ (pe).symm = e ∘ (Subtype.val : Lowerᵣ → Row) from rfl,
    ← Measure.map_map (e).measurable measurable_subtype_coe,
    Yᵣ.map_actualRegularAbsorbingRightLowerKernel_pos Gᵣ R.reflectSpace R'.reflectSpace Dᵣ' hdᵣ
      hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ q₀ᵣ uᵣ vᵣ huvᵣ hNᵣ ht (pe x),
    map_withDensity_measurableEquiv_of_inverse,greaterYRowReflection_symm,
    map_restrict_lowerChamber_greaterYRowReflection]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet] with y hy
  exact congrArg ENNReal.ofReal
    (leftLowerDeterminant_reflectSpace Y G R R' D' hd hNull hc hk L hb hρ hNoise q₀ u v huv hN
      Yᵣ Gᵣ uᵣ vᵣ huvᵣ ht x ⟨y,hy⟩).symm

include q₀ huv huvᵣ hN hd in
/-- Exact conjugacy between the original left reflecting dual determinant
and the actual right reflecting dual determinant in reversed coordinates. -/
theorem actualGreaterYOneRegularLeftInteriorLowerKernel_eq_transport (t : ℝ≥0) :
    Ki t = transportKernelBetween ie ie (Kiᵣ t) := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [actualGreaterYOneRegularLeftInteriorLowerKernel_zero,actualGreaterYOneRegularRightInteriorLowerKernel_zero]
    exact (transportKernel_id ie).symm
  have hNᵣ : scalarFellerLowerN aᵣ bᵣ Iᵣ (-c) k (q₀ᵣ).val = ⊤ := by
    change scalarFellerLowerN aᵣ bᵣ Iᵣ (-c) k (-q₀.val) = ⊤
    rwa [scalarFellerLowerN_reflectSpace]
  have hdᵣ : EqOn dᵣ (fun z => deriv aᵣ z-bᵣ z) Iᵣ := by
    intro z hz
    exact (congrArg Neg.neg (hd (show -z ∈ I from hz))).trans (scalarDualDrift_reflectSpace R hz).symm
  apply Kernel.ext
  intro x
  apply (MeasurableEmbedding.subtype_coe (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet).map_injective
  rw [map_actualGreaterYOneRegularLeftInteriorLowerKernel_pos Y G R R' D' hd hNull hc hk L hb hρ hNoise
    q₀ u v huv hN ht,transportKernelBetween_apply,Measure.map_map measurable_subtype_coe (ie).symm.measurable]
  rw [show (Subtype.val : LowerI → Row) ∘ (ie).symm = e ∘ (Subtype.val : LowerIᵣ → Row) from rfl,
    ← Measure.map_map (e).measurable measurable_subtype_coe]
  have hMap := map_actualGreaterYOneRegularRightInteriorLowerKernel (n := n) Yᵣ Gᵣ R.reflectSpace
    R'.reflectSpace Dᵣ' hdᵣ hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ q₀ᵣ uᵣ vᵣ huvᵣ hNᵣ t (ie x)
  let iYᵣ := greaterYOneRegularRightInteriorLowerInclusion (n := n) (I := Iᵣ) (wall := -wall)
  have hiYᵣ := measurableEmbedding_greaterYOneRegularRightInteriorLowerInclusion (n := n) (wall := -wall)
    R.reflectSpace.isOpen
  have hRow : Measure.map Subtype.val (Kiᵣ t (ie x)) = (volume.restrict (LowerIᵣ : Set Row)).withDensity
      (fun z => ENNReal.ofReal (determinantKernel (pdᵣ t uᵣ vᵣ) (e x.val) z)) := by
    calc
      _ = Measure.map Subtype.val (Measure.map iYᵣ (Kiᵣ t (ie x))) :=
        (Measure.map_map measurable_subtype_coe hiYᵣ.measurable).symm
      _ = _ := congrArg (Measure.map Subtype.val) hMap
      _ = _ := Yᵣ.map_actualOneWallUpperKernel_pos Gᵣ R'.reflectSpace Dᵣ' hNull hcᵣ hkdᵣ L hbᵣ hρ hNoiseᵣ
        uᵣ vᵣ q₀ᵣ huvᵣ (Or.inl (regularAbsorbing_oneWall_dual_oppositeSigma (isLower := false)
          R.reflectSpace R'.reflectSpace hdᵣ hcᵣ hk q₀ᵣ hNᵣ)) ht (iYᵣ (ie x))
  rw [hRow,map_withDensity_measurableEquiv_of_inverse,greaterYRowReflection_symm,
    map_restrict_lowerChamber_greaterYRowReflection]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (isOpen_interiorStrictChamber R.isOpen (n+1)).measurableSet] with y hy
  exact congrArg ENNReal.ofReal
    (leftLowerDeterminant_reflectSpace Y G R R' D' hd hNull hc hk L hb hρ hNoise q₀ u v huv hN
      Yᵣ Gᵣ uᵣ vᵣ huvᵣ ht (iY x) ⟨y,hy⟩).symm

end Reflection
end InterlacingDiffusions.Stochastic.ScalarStartLaw
