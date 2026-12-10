module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYBlockKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ActualGreaterYWeightedProjectionMeasure

/-! Initial speed-weighted intertwining of the literal opposite unequal
block with the upper collision-killed Karlin–McGregor kernel. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c v : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - b z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity F R hNull hc hk
local notation "kd_pos" => (one_div_pos.mpr (mul_pos (R.positive c hc) hk))
local notation "phat" => actualLifetimeRegularDensity G R.dual hNull hc kd_pos
local notation "mhat" => scalarScaleDensity a b c k
local notation "speed" => actualPhysicalDualSpeed I a b c k

variable {n : ℕ}
local notation "X" => Fin (n+1) → ℝ
local notation "Y" => Fin (n+2) → ℝ
local notation "Pair" => X × Y
local notation "relation" => {z : Pair | greaterYInterlaces z.1 z.2}
local notation "hw" => isClosed_greaterYInterlacing (n+1)
local notation "S" => GreaterYInitialLive I (n+1)
local notation "ν" => terminalInterlacingVolume relation I
local notation "rank" => greaterYRankStep (n+1)
local notation "q" => actualFellerBlockDensity F G R hNull hc hk relation rank
local notation "Q" => actualGreaterYFellerBlockKernel (n := n+1) F G R hNull hc hk
local notation "K" => actualFellerKMKernel (n := n+1) F R hNull hc hk
local notation "Kh" => actualFellerKMKernel (n := n+2) G R.dual hNull hc kd_pos
local notation "Λ₀" => physicalWeightedFibreKernel R.isOpen hw speed
local notation "Π" => liveYProjectionKernel relation I I

/-- The literal initial-fibre weighted kernel intertwines the upper and
two-level source kernels for the endpoints in (10)–(11). -/
theorem actualFellerGreaterYWeightedKernel_intertwining
    (hv : v ∈ I) (hL : scalarFellerLowerN a b I c k v = ⊤) (hU : scalarFellerUpperN a b I c k v = ⊤)
    (t : ℝ≥0) : Λ₀ ∘ₖ K t = Q t ∘ₖ Λ₀ := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [actualGreaterYFellerBlockKernel_zero,actualFellerKMKernel_zero,Kernel.comp_id,Kernel.id_comp]
  let : SFinite ν := by unfold terminalInterlacingVolume; infer_instance
  have hS : MeasurableSet (interlacingLiveSet relation I I) :=
    interlacingLiveSet_measurableSet hw R.isOpen.isLocallyClosed R.isOpen.isLocallyClosed
  let e : MeasurableEmbedding (Subtype.val : S → Pair) := MeasurableEmbedding.subtype_coe hS
  have hV : ∀ᵐ z ∂ν, z ∈ (interlacingLiveSet relation I I) := ae_restrict_mem hS
  let dQ (z z' : S) := ENNReal.ofReal (q t z z')
  have hmQ : Measurable (uncurry dQ) := ENNReal.measurable_ofReal.comp
    (continuous_actualGreaterYFellerBlockDensity F G R hNull hc hk hv hL hU ht).measurable
  obtain ⟨qbar,hbar,hAgree⟩ := (e.prodMap e).exists_measurable_extend hmQ (fun _ => ⟨0⟩)
  let d (z z' : Pair) := qbar (z,z')
  have hm : Measurable (uncurry d) := hbar
  have hq (z z' : S) : d z.val z'.val = dQ z z' := congrFun hAgree (z,z')
  have hRows (z : S) : Measure.map Subtype.val (Q t z) = (ν).withDensity (d z.val) := by
    rw [actualGreaterYFellerBlockKernel_apply F G R hNull hc hk hv hL hU ht z]
    change Measure.map Subtype.val ((interlacingLiveVolume relation I I).withDensity (dQ z)) = _
    rw [show dQ z = (fun z' : S => d z.val z'.val) from funext fun z' => (hq z z').symm]
    exact map_interlacingLiveVolume_withDensity_eq_terminalInterlacingVolume hw R.isOpen (d z.val)
  have hMono (z : Pair) (hz : z ∈ relation) : Monotone z.1 :=
    Fin.monotone_iff_le_succ.mpr (fun i => (hz i.castSucc).2.trans (hz i.succ).1)
  apply Kernel.ext
  intro x
  apply e.map_injective
  let μ := (volume : Measure Y).restrict (physicalLiveYFibre (weak := relation) x)
  let dX := fun z => ENNReal.ofReal (determinantKernel (p t) x.val z)
  have hP := actualFellerKMKernel_map_physicalDensity F R hNull hc hk ht x
  have hmW := measurable_actualPhysicalDualSpeed R hc k
  have hFin := actualPhysicalDualSpeed_ne_top (I := I) (a := a) (b := b) (c := c) (k := k)
  rw [map_weightedFibre_comp_of_upperDensity R.isOpen hw speed hmW hFin (K t) x dX hP.1 hP.2 hMono,
    map_comp_weightedFibre_of_blockDensity R.isOpen hw speed hmW hFin (Q t) d hm hRows x]
  have hMult (u : Y) : 0 ≤ ∏ i, mhat (u i) :=
    Finset.prod_nonneg (fun i _ => (scalarScaleDensity_pos a b c hk (u i)).le)
  have hDens : (fun yz => (∏ i, speed (yz.1 i)) * d (x.val,yz.1) yz.2) =ᵐ[μ.prod ν]
      (fun yz => ENNReal.ofReal ((∏ i, mhat (yz.1 i)) *
        diffusionBlockDensity rank (p t) (F.absorbedRealCDF t) (phat t) mhat x.val yz.2.1 yz.1 yz.2.2)) := by
    have hProd : ∀ᵐ yz ∂μ.prod ν, yz ∈ physicalLiveYFibre (weak := relation) x ×ˢ (interlacingLiveSet relation I I) :=
      (Measure.ae_prod_mem_iff_ae_ae_mem
        ((measurableSet_physicalLiveYFibre R.isOpen hw x).prod hS)).mpr
        ((ae_restrict_mem (measurableSet_physicalLiveYFibre R.isOpen hw x)).mono
          (fun _ hy => hV.mono (fun _ hz => ⟨hy,hz⟩)))
    filter_upwards [hProd] with yz hyz
    let y : S := ⟨(x.val,yz.1),hyz.1⟩
    let z : S := ⟨yz.2,hyz.2⟩
    change (∏ i, speed (yz.1 i)) * d y.val z.val = _
    rw [prod_actualPhysicalDualSpeed hk _ y.property.2.2.2,hq y z,ENNReal.ofReal_mul (hMult _)]
    rfl
  have hFibre : μ = volume.restrict (greaterYInitialFibre I x.val) :=
    restrict_physicalLiveYFibre_greaterY_eq x
  rw [withDensity_congr_ae hDens,hFibre]
  rw [map_snd_actual_weightedGreaterYDensity_terminalInterlacing F G R hNull hc hk hv hL hU
    ht x.val x.property.2 x.property.1.monotone]
  apply withDensity_congr_ae
  filter_upwards [hV] with z hz
  rw [prod_actualPhysicalDualSpeed hk _ hz.2.2.2,ENNReal.ofReal_mul (hMult _)]

/-- Projecting the speed-weighted intertwining onto the lower row gives
its unnormalized marginal form with the lower Karlin–McGregor kernel. -/
theorem actualFellerGreaterYWeightedY_intertwining
    (hv : v ∈ I) (hL : scalarFellerLowerN a b I c k v = ⊤) (hU : scalarFellerUpperN a b I c k v = ⊤)
    (t : ℝ≥0) : (Π ∘ₖ Λ₀) ∘ₖ K t = Kh t ∘ₖ (Π ∘ₖ Λ₀) := by
  have hLink := actualFellerGreaterYWeightedKernel_intertwining (n := n) F G R hNull hc hk hv hL hU t
  have hProj := actualGreaterYFellerBlockKernel_project_y (n := n+1) F G R hNull hc hk hv hL hU t
  calc
    (Π ∘ₖ Λ₀) ∘ₖ K t = Π ∘ₖ (Λ₀ ∘ₖ K t) := by rw [Kernel.comp_assoc]
    _ = (Π ∘ₖ Q t) ∘ₖ Λ₀ := by rw [hLink,Kernel.comp_assoc]
    _ = Kh t ∘ₖ (Π ∘ₖ Λ₀) := by rw [hProj,Kernel.comp_assoc]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
