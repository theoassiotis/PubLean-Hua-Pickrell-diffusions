module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftWeightedProjectionMeasure
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerEqualKernelIntertwining

/-! The equal-size absorbing-left weighted kernel identity on strict
interior upper observations. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2500000

open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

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
local notation "p" => actualLifetimeRegularDensity X R hNull hc hk
local notation "pd" => Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc
  (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "C₀" => absorbingLeftBlockC Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "F₀" => absorbingLeftBlockCDF (wall := wall) X
local notation "P₀" => (fun (t x z : ℝ) => p t.toNNReal x z)
local notation "D₀" => (fun (t x z : ℝ) => pd t.toNNReal u v x z)

variable {n : ℕ}
local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "rank" => (fun i j : Fin (n+1) => if i.val < j.val then (1 : ℝ) else 0)
local notation "M" => closedProductBlockMatrix rank P₀ F₀ C₀ D₀ mhat

local notation "V" => (Fin (n+1) → ℝ)
local notation "Pair" => V × V
local notation "q" => absorbingLeftEqualBlockDensity X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

local notation "weakₙ" => {z : Pair | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weakₙ I I
local notation "Upper" => interiorStrictChamber I (n+1)
local notation "hw" => isClosed_equalInterlacing (n+1)
local notation "speed" => actualPhysicalDualSpeed I a b c k
local notation "ν" => terminalInterlacingVolume weakₙ I

/-- The literal absorbing-left density kernel carried by the interior live
subtype, with the identity at time zero. Positive-time actual observations
are on this carrier by the fixed-time strictness theorem. -/
def actualAbsorbingLeftEqualInteriorKernel (t : ℝ≥0) : Kernel Live Live :=
  let _ : SFinite (interlacingLiveVolume weakₙ I I) := liveVolume_sFinite R weakₙ hw
  if 0 < t then densityKernel (interlacingLiveVolume weakₙ I I)
    (fun z z' => ENNReal.ofReal (q (t:ℝ) (Sum.elim z.val.1 z.val.2)
      (Sum.elim z'.val.1 z'.val.2))) else Kernel.id

local notation "Q" => actualAbsorbingLeftEqualInteriorKernel (n := n)
  X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

@[simp] theorem actualAbsorbingLeftEqualInteriorKernel_zero : Q 0 = Kernel.id := by
  simp only [actualAbsorbingLeftEqualInteriorKernel,lt_irrefl,ite_false]

theorem actualAbsorbingLeftEqualInteriorKernel_isSFinite (t : ℝ≥0) : IsSFiniteKernel (Q t) := by
  let _ : SFinite (interlacingLiveVolume weakₙ I I) := liveVolume_sFinite R weakₙ hw
  by_cases ht : 0 < t
  · rw [actualAbsorbingLeftEqualInteriorKernel,ite_eq_left ht]
    apply densityKernel_isSFinite
    exact fun _ _ => ENNReal.ofReal_ne_top
  · rw [actualAbsorbingLeftEqualInteriorKernel,ite_eq_right ht]
    infer_instance

/-- The literal determinant in paired X/Y coordinates. -/
def pairedAbsorbingLeftDensity (t : ℝ≥0) (z z' : Pair) : ℝ :=
  q (t:ℝ) (Sum.elim z.1 z.2) (Sum.elim z'.1 z'.2)

local notation "Dq" => pairedAbsorbingLeftDensity X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

include D hd q₀ huv hEnd in
private theorem measurable_interior_density {t : ℝ≥0} (ht : 0 < t) :
    Measurable (fun zz : Live × Live => ENNReal.ofReal (Dq t zz.1.val zz.2.val)) := by
  let h (z : Live) : ι → ℝ := Sum.elim z.val.1 z.val.2
  have hh : Continuous h := by
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)
    | inr i => exact (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
  have hg : Continuous (fun zz : Live × Live => (h zz.1,h zz.2)) :=
    (hh.comp continuous_fst).prodMk (hh.comp continuous_snd)
  have hm (z : Live) (i : ι) : h z i ∈ I := by
    cases i with
    | inl i => exact z.property.2.2.1 i
    | inr i => exact z.property.2.2.2 i
  have he : MapsTo (fun zz : Live × Live => (h zz.1,h zz.2)) univ
      ((univ.pi fun _ : ι => insert wall I) ×ˢ (univ.pi fun _ : ι => I)) :=
    fun zz _ => ⟨mem_univ_pi.mpr (fun i => mem_insert_of_mem wall (hm zz.1 i)),
      mem_univ_pi.mpr (hm zz.2)⟩
  have hCont := (absorbingLeftEqualBlockMatrix_det_continuousOn_halfClosed_terminal
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd
    (n := n) (NNReal.coe_pos.mpr ht)).comp hg.continuousOn he
  exact ENNReal.measurable_ofReal.comp (continuousOn_univ.mp hCont).measurable

include D hd q₀ huv hEnd in
/-- Exact pushforward of the interior block row into the ambient pair space. -/
theorem map_actualAbsorbingLeftEqualInteriorKernel_pos
    {t : ℝ≥0} (ht : 0 < t) (z : Live) :
    Measure.map Subtype.val (Q t z) =
      (ν).withDensity (fun z' => ENNReal.ofReal (Dq t z.val z')) := by
  let _ : SFinite (interlacingLiveVolume weakₙ I I) := liveVolume_sFinite R weakₙ hw
  rw [actualAbsorbingLeftEqualInteriorKernel,ite_eq_left ht,
    densityKernel_apply _ (measurable_interior_density X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
      q₀ u v huv hEnd (n := n) ht)]
  exact map_interlacingLiveVolume_withDensity_eq_terminalInterlacingVolume
    hw R.isOpen (fun z' => ENNReal.ofReal (Dq t z.val z'))

local notation "K" => actualFellerKMKernel (n := n+1) X R hNull hc hk
local notation "Λ₀" => physicalWeightedFibreKernel R.isOpen hw speed

include D hd q₀ huv in
set_option maxHeartbeats 3250000 in
/-- Equation (25) for the actual absorbing-left equal-size determinant,
on the interior upper starting and observation chambers. -/
theorem actualAbsorbingLeftEqualWeightedKernel_intertwining
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    (Lb : ℝ≥0) (hb : LipschitzOnWith Lb b I) (t : ℝ≥0) :
    Λ₀ ∘ₖ K t = Q t ∘ₖ Λ₀ := by
  rcases eq_zero_or_pos t with rfl | ht
  · simp only [actualFellerKMKernel_zero,actualAbsorbingLeftEqualInteriorKernel_zero,Kernel.comp_id,Kernel.id_comp]
  have hEnd' : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨ scalarFellerUpperN a b I c k q₀.val = ⊤ :=
    Or.inl hSigma
  let : IsSFiniteKernel (Q t) :=
    actualAbsorbingLeftEqualInteriorKernel_isSFinite X Y G R R' D' hNull hc hk L hbd hρ hNoise u v t
  let : SFinite ν := by unfold terminalInterlacingVolume; infer_instance
  have hS : MeasurableSet Live := interlacingLiveSet_measurableSet hw R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  let emb : MeasurableEmbedding (Subtype.val : Live → Pair) := MeasurableEmbedding.subtype_coe hS
  have hV : ∀ᵐ z ∂ν, z ∈ Live := ae_restrict_mem hS
  let dQ (z z' : Live) := ENNReal.ofReal (Dq t z.val z'.val)
  have hmd : Measurable (uncurry dQ) :=
    measurable_interior_density X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd' ht
  obtain ⟨qbar,hbar,hAgree⟩ := (emb.prodMap emb).exists_measurable_extend hmd (fun _ => ⟨0⟩)
  let qr (z z' : Pair) := qbar (z,z')
  have hm : Measurable (uncurry qr) := by
    convert hbar using 1
    funext z
    rcases z with ⟨_,_⟩
    rfl
  have hq (z z' : Live) : qr z.val z'.val = dQ z z' := congrFun hAgree (z,z')
  have hRows (z : Live) : Measure.map Subtype.val (Q t z) = (ν).withDensity (qr z.val) := by
    rw [map_actualAbsorbingLeftEqualInteriorKernel_pos X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd' ht z]
    apply withDensity_congr_ae
    filter_upwards [hV] with z' hz'
    exact (hq z ⟨z',hz'⟩).symm
  have hOrder (z : Pair) (hz : z ∈ weakₙ) : Monotone z.1 :=
    Fin.monotone_iff_le_succ.mpr (fun i => (hz.2 i.castSucc i.succ rfl).trans (hz.1 i.succ))
  apply Kernel.ext
  intro x
  apply emb.map_injective
  let μ := (volume : Measure V).restrict (physicalLiveYFibre (weak := weakₙ) x)
  let d := fun z => ENNReal.ofReal (determinantKernel (p t) x.val z)
  have hP := actualFellerKMKernel_map_physicalDensity X R hNull hc hk ht x
  have hmW := measurable_actualPhysicalDualSpeed R hc k
  have hFin := actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
  rw [map_weightedFibre_comp_of_upperDensity R.isOpen hw speed hmW hFin (K t) x d hP.1 hP.2 hOrder,
    map_comp_weightedFibre_of_blockDensity R.isOpen hw speed hmW hFin (Q t) qr hm hRows x]
  have hMult := fun (u : V) =>
    Finset.prod_nonneg (fun i (_ : i ∈ Finset.univ) => (scalarScaleDensity_pos a b c hk (u i)).le)
  have hDens : (fun yz => (∏ i, speed (yz.1 i)) * qr (x.val,yz.1) yz.2) =ᵐ[μ.prod ν]
      (fun yz => ENNReal.ofReal ((∏ i, mhat (yz.1 i)) * Dq t (x.val,yz.1) yz.2)) := by
    have hProd : ∀ᵐ yz ∂μ.prod ν, yz ∈ physicalLiveYFibre (weak := weakₙ) x ×ˢ Live :=
      (Measure.ae_prod_mem_iff_ae_ae_mem
        ((measurableSet_physicalLiveYFibre R.isOpen hw x).prod hS)).mpr
        ((ae_restrict_mem (measurableSet_physicalLiveYFibre R.isOpen hw x)).mono
          (fun y hy => hV.mono (fun z hz => ⟨hy,hz⟩)))
    filter_upwards [hProd] with yz hyz
    let y : Live := ⟨(x.val,yz.1),hyz.1⟩
    let z : Live := ⟨yz.2,hyz.2⟩
    change (∏ i, speed (yz.1 i)) * qr y.val z.val = _
    rw [prod_actualPhysicalDualSpeed hk _ y.property.2.2.2, hq y z, ENNReal.ofReal_mul (hMult _)]
  rw [withDensity_congr_ae hDens]
  change (ν).withDensity (fun z => (∏ i, speed (z.2 i)) * d z.1) =
    Measure.map Prod.snd (((volume.restrict (physicalLiveYFibre (weak := weakₙ) x)).prod ν).withDensity
      (fun yz => ENNReal.ofReal ((∏ i, mhat (yz.1 i)) * Dq t (x.val,yz.1) yz.2)))
  rw [restrict_physicalLiveYFibre_equal_eq x]
  simp only [pairedAbsorbingLeftDensity]
  rw [map_snd_absorbingLeft_weightedEqualDensity_terminalInterlacing X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hSigma Lb hb ht x.val x.property.2 x.property.1.monotone]
  apply withDensity_congr_ae
  filter_upwards [hV] with z hz
  rw [prod_actualPhysicalDualSpeed hk _ hz.2.2.2,ENNReal.ofReal_mul (hMult _)]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
