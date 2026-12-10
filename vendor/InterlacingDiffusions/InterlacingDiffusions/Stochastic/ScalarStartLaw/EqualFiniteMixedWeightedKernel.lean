module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedWeightedProjectionMeasure
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualFellerEqualKernelIntertwining
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedInteriorKernel

/-! Actual weighted kernel intertwining for the finite mixed equal-size system. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 2200000

open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory Interval
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily

open ScalarStartLaw OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u : ℝ} {A : ScalarTwoRegularExtension a b l u}
  (F : ScalarTwoRegularMixedSiegmundFamily (P := P) (hB := hB) (ℱ := ℱ) (hBa := hBa)
    (hind := hind) A)
  {E₁ : ScalarOneWallExhaustion (Ioo l u) false u} {E₂ : ScalarOneWallExhaustion (Ioo l u) true l}
  (X : OneWallLifetimeKernelFamily a b E₁ hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a A.dualDrift E₂ hB ℱ hBa hind)
  (hlu : l < u)
  (Dₗ : ScalarRegularEndpointLimits a b (Ioo l u) l)
  (Dᵤ : ScalarRegularEndpointLimits a b (Ioo l u) u)
  (Y₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind (A.swap Dₗ Dᵤ hlu))
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b (Ioo l u))
  (RY : ScalarDiffusionRegularOn a A.dualDrift (Ioo l u))
  (DY : ScalarRegularEndpointLimits a A.dualDrift (Ioo l u) l)
  (L : ℝ≥0) (hb : LipschitzOnWith L b (Ioo l u))
  (LY : ℝ≥0) (hbY : LipschitzOnWith LY A.dualDrift (Ioo l u))
  {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ Ioo l u, ∀ y ∈ Ioo l u, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

variable (X₀ : ScalarTwoRegularSiegmundFamily P B hB ℱ hBa hind A)

local notation "mid" => (l+u)/2
local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "Pos" => Ioi (0 : ℝ)
local notation "pX" => X.actualFiniteMixedDensity X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "pY" => Y.actualFiniteMixedDensity Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "C" => X.actualFiniteMixedCEntry X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
local notation "κ" => X.realTimeKernel hNull R Dᵤ L hb hρ hNoise
local notation "ss" => scalarScaleDensity a b mid 1

variable {n : ℕ}
local notation "ι" => Fin (n+1) ⊕ Fin (n+1)
local notation "V" => (Fin (n+1) → ℝ)
local notation "Pair" => V × V
local notation "q" => finiteMixedEqualBlockDensity (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "weakₙ" => {z : Pair | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet weakₙ I I
local notation "hw" => isClosed_equalInterlacing (n+1)
local notation "speed" => actualPhysicalDualSpeed I a b mid 1
local notation "ν" => terminalInterlacingVolume weakₙ I

/-- The literal finite mixed density kernel carried by the interior live
subtype, with the identity at time zero. Positive-time actual observations
are on this carrier by the fixed-time strictness theorem. -/
def actualFiniteMixedEqualInteriorKernel (t : ℝ≥0) : Kernel Live Live :=
  let _ : SFinite (interlacingLiveVolume weakₙ I I) := liveVolume_sFinite R weakₙ hw
  if 0 < t then densityKernel (interlacingLiveVolume weakₙ I I)
    (fun z z' => ENNReal.ofReal (q (t:ℝ) (Sum.elim z.val.1 z.val.2)
      (Sum.elim z'.val.1 z'.val.2))) else Kernel.id

local notation "Q" => actualFiniteMixedEqualInteriorKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀

@[simp] theorem actualFiniteMixedEqualInteriorKernel_zero : Q 0 = Kernel.id := by
  simp only [actualFiniteMixedEqualInteriorKernel,lt_irrefl,ite_false]

theorem actualFiniteMixedEqualInteriorKernel_isSFinite (t : ℝ≥0) : IsSFiniteKernel (Q t) := by
  let _ : SFinite (interlacingLiveVolume weakₙ I I) := liveVolume_sFinite R weakₙ hw
  by_cases ht : 0 < t
  · rw [actualFiniteMixedEqualInteriorKernel,ite_eq_left ht]
    apply densityKernel_isSFinite
    exact fun _ _ => ENNReal.ofReal_ne_top
  · rw [actualFiniteMixedEqualInteriorKernel,ite_eq_right ht]
    infer_instance

/-- The literal determinant in paired X/Y coordinates. -/
def pairedFiniteMixedEqualDensity (t : ℝ≥0) (z z' : Pair) : ℝ :=
  q (t:ℝ) (Sum.elim z.1 z.2) (Sum.elim z'.1 z'.2)

local notation "Dq" => pairedFiniteMixedEqualDensity X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀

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
      ((univ.pi fun _ : ι => J) ×ˢ (univ.pi fun _ : ι => I)) :=
    fun zz _ => ⟨mem_univ_pi.mpr (fun i => Ioo_subset_Icc_self (hm zz.1 i)),
      mem_univ_pi.mpr (hm zz.2)⟩
  have hCont := (finiteMixedEqualBlockDensity_continuousOn_start_terminal
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ (n := n) (NNReal.coe_pos.mpr ht)).comp hg.continuousOn he
  exact ENNReal.measurable_ofReal.comp (continuousOn_univ.mp hCont).measurable

/-- Exact pushforward of the interior block row into the ambient pair space. -/
theorem map_actualFiniteMixedEqualInteriorKernel_pos
    {t : ℝ≥0} (ht : 0 < t) (z : Live) :
    Measure.map Subtype.val (Q t z) =
      (ν).withDensity (fun z' => ENNReal.ofReal (Dq t z.val z')) := by
  let _ : SFinite (interlacingLiveVolume weakₙ I I) := liveVolume_sFinite R weakₙ hw
  rw [actualFiniteMixedEqualInteriorKernel,ite_eq_left ht,
    densityKernel_apply _ (measurable_interior_density X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ (n := n) ht)]
  exact map_interlacingLiveVolume_withDensity_eq_terminalInterlacingVolume
    hw R.isOpen (fun z' => ENNReal.ofReal (Dq t z.val z'))

local notation "K" => actualFiniteMixedUpperInteriorKernel X X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise (m := n+1)
local notation "Λ₀" => physicalWeightedFibreKernel R.isOpen hw speed

include F in
set_option maxHeartbeats 3250000 in
/-- Equation (25) for the actual finite mixed equal-size determinant,
on the interior upper starting and observation chambers. -/
theorem actualFiniteMixedEqualWeightedKernel_intertwining
    (t : ℝ≥0) :
    Λ₀ ∘ₖ K t = Q t ∘ₖ Λ₀ := by
  rcases eq_zero_or_pos t with rfl | ht
  · simp only [actualFiniteMixedUpperInteriorKernel_zero,actualFiniteMixedEqualInteriorKernel_zero,Kernel.comp_id,Kernel.id_comp]
  let : IsSFiniteKernel (Q t) :=
    actualFiniteMixedEqualInteriorKernel_isSFinite X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ t
  let : SFinite ν := by unfold terminalInterlacingVolume; infer_instance
  have hS : MeasurableSet Live := interlacingLiveSet_measurableSet hw R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  let emb : MeasurableEmbedding (Subtype.val : Live → Pair) := MeasurableEmbedding.subtype_coe hS
  have hV : ∀ᵐ z ∂ν, z ∈ Live := ae_restrict_mem hS
  let dQ (z z' : Live) := ENNReal.ofReal (Dq t z.val z'.val)
  have hmd : Measurable (uncurry dQ) :=
    measurable_interior_density X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ ht
  obtain ⟨qbar,hbar,hAgree⟩ := (emb.prodMap emb).exists_measurable_extend hmd (fun _ => ⟨0⟩)
  let qr (z z' : Pair) := qbar (z,z')
  have hm : Measurable (uncurry qr) := by
    convert hbar using 1
    funext z
    rcases z with ⟨_,_⟩
    rfl
  have hq (z z' : Live) : qr z.val z'.val = dQ z z' := congrFun hAgree (z,z')
  have hRows (z : Live) : Measure.map Subtype.val (Q t z) = (ν).withDensity (qr z.val) := by
    rw [map_actualFiniteMixedEqualInteriorKernel_pos X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ ht z]
    apply withDensity_congr_ae
    filter_upwards [hV] with z' hz'
    exact (hq z ⟨z',hz'⟩).symm
  have hOrder (z : Pair) (hz : z ∈ weakₙ) : Monotone z.1 :=
    Fin.monotone_iff_le_succ.mpr (fun i => (hz.2 i.castSucc i.succ rfl).trans (hz.1 i.succ))
  apply Kernel.ext
  intro x
  apply emb.map_injective
  let μ := (volume : Measure V).restrict (physicalLiveYFibre (weak := weakₙ) x)
  let d := fun z => ENNReal.ofReal (finiteMixedUpperDensity X X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
    t x.val z)
  have hP := map_actualFiniteMixedUpperInteriorKernel_pos X X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise ht x
  have hmW := measurable_actualPhysicalDualSpeed R (show mid ∈ I from ⟨by linarith,by linarith⟩) 1
  have hFin (z : ℝ) : speed z ≠ ∞ := actualPhysicalDualSpeed_ne_top z
  rw [map_weightedFibre_comp_of_upperDensity R.isOpen hw speed hmW hFin (K t) x d hP.1 hP.2 hOrder,
    map_comp_weightedFibre_of_blockDensity R.isOpen hw speed hmW hFin (Q t) qr hm hRows x]
  have hMult := fun (u : V) =>
    Finset.prod_nonneg (fun i (_ : i ∈ Finset.univ) => (scalarScaleDensity_pos a b mid one_pos (u i)).le)
  have hDens : (fun yz => (∏ i, speed (yz.1 i)) * qr (x.val,yz.1) yz.2) =ᵐ[μ.prod ν]
      (fun yz => ENNReal.ofReal ((∏ i, ss (yz.1 i)) * Dq t (x.val,yz.1) yz.2)) := by
    have hProd : ∀ᵐ yz ∂μ.prod ν, yz ∈ physicalLiveYFibre (weak := weakₙ) x ×ˢ Live :=
      (Measure.ae_prod_mem_iff_ae_ae_mem
        ((measurableSet_physicalLiveYFibre R.isOpen hw x).prod hS)).mpr
        ((ae_restrict_mem (measurableSet_physicalLiveYFibre R.isOpen hw x)).mono
          (fun y hy => hV.mono (fun z hz => ⟨hy,hz⟩)))
    filter_upwards [hProd] with yz hyz
    let y : Live := ⟨(x.val,yz.1),hyz.1⟩
    let z : Live := ⟨yz.2,hyz.2⟩
    change (∏ i, speed (yz.1 i)) * qr y.val z.val = _
    rw [prod_actualPhysicalDualSpeed one_pos _ y.property.2.2.2, hq y z, ENNReal.ofReal_mul (hMult _)]
  rw [withDensity_congr_ae hDens]
  change (ν).withDensity (fun z => (∏ i, speed (z.2 i)) * d z.1) =
    Measure.map Prod.snd (((volume.restrict (physicalLiveYFibre (weak := weakₙ) x)).prod ν).withDensity
      (fun yz => ENNReal.ofReal ((∏ i, ss (yz.1 i)) * Dq t (x.val,yz.1) yz.2)))
  rw [restrict_physicalLiveYFibre_equal_eq x]
  simp only [pairedFiniteMixedEqualDensity]
  rw [F.map_snd_finiteMixed_weightedEqualDensity_terminalInterlacing
      X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀ ht x.val x.property.2 x.property.1.monotone]
  apply withDensity_congr_ae
  filter_upwards [hV] with z hz
  have hZ : z.1 ∈ univ.pi (fun _ : Fin (n+1) => I) := mem_univ_pi.mpr hz.2.2.1
  rw [prod_actualPhysicalDualSpeed one_pos _ hz.2.2.2,ENNReal.ofReal_mul (hMult _)]
  simp only [d,finiteMixedUpperDensity,indicator_of_mem hZ]

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
