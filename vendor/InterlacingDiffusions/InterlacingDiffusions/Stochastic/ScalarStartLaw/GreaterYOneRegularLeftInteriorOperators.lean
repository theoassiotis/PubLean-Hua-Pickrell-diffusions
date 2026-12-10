module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftInteriorPairKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftLowerKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftUpperKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularLeftWeightedReflection

/-! Projection and intertwining of the three original absorbing-left kernels. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option quotPrecheck false

open Set Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ}
  {E : ScalarInteriorExhaustion I c} {W : ScalarOneWallExhaustion I true wall}
  {Eᵣ : ScalarInteriorExhaustion ((fun z : ℝ => -z) ⁻¹' I) (-c)}
  {Wᵣ : ScalarOneWallExhaustion ((fun z : ℝ => -z) ⁻¹' I) false (-wall)}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (Xᵣ : LifetimeScalarKernelFamily (fun z => a (-z)) (fun z => -b (-z)) Eᵣ
    hB.neg ℱ (fun t => (hBa t).neg) (indep_brownianIncrement_neg ℱ hind))
  (Yᵣ : OneWallLifetimeKernelFamily (fun z => a (-z)) (fun z => -d (-z)) Wᵣ
    hB.neg ℱ (fun t => (hBa t).neg) (indep_brownianIncrement_neg ℱ hind))
  (Gᵣ : LifetimeScalarKernelFamily (fun z => a (-z)) (fun z => deriv (fun y => a (-y)) z-(-d (-z)))
    Eᵣ hB.neg ℱ (fun t => (hBa t).neg) (indep_brownianIncrement_neg ℱ hind))
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hb : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (uᵣ vᵣ : ↑((fun z : ℝ => -z) ⁻¹' I : Set ℝ)) (huvᵣ : uᵣ.val < vᵣ.val)
  (hN : scalarFellerUpperN a b I c k q₀.val = ⊤)

local notation "Iᵣ" => (fun z : ℝ => -z) ⁻¹' I
local notation "aᵣ" => fun z : ℝ => a (-z)
local notation "bᵣ" => fun z : ℝ => -b (-z)
local notation "hcᵣ" => (reflectedScalarStart (⟨c,hc⟩ : I)).property
local notation "hbᵣ" => lipschitzOnWith_reflectSpace hb
local notation "hNoiseᵣ" => scalarNoiseBound_reflectSpace hNoise
local notation "Dᵣ'" => ScalarRegularEndpointLimits.reflectSpace R' D'

variable {n : ℕ}
local notation "Upper" => interiorStrictChamber I (n+1)
local notation "Lower" => interiorStrictChamber I (n+2)
local notation "Pair" => GreaterYInitialLive I (n+1)
local notation "Q" => actualGreaterYOneRegularLeftInteriorPairKernel (n := n+1)
  X Y G R R' D' hNull hc hk L hb hρ hNoise u v
local notation "Qᵣ" => actualGreaterYOneRegularRightInteriorPairKernel (n := n+1)
  Xᵣ Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣ' hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ uᵣ vᵣ
local notation "KY" => actualGreaterYOneRegularLeftInteriorLowerKernel (n := n+1)
  Y G R R' D' hNull hc hk L hb hρ hNoise u v
local notation "KYᵣ" => actualGreaterYOneRegularRightInteriorLowerKernel (n := n+1)
  Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣ' hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ uᵣ vᵣ
local notation "KX" => actualFellerKMKernel (n := n+1) X R hNull hc hk
local notation "KXᵣ" => actualFellerKMKernel (n := n+1) Xᵣ R.reflectSpace hNull hcᵣ hk
local notation "weakL" => {z : (Fin (n+1) → ℝ) × (Fin (n+2) → ℝ) | greaterYInterlaces z.1 z.2}
local notation "hWeak" => isClosed_greaterYInterlacing (n+1)
local notation "Π" => liveYProjectionKernel weakL I I
local notation "Πᵣ" => liveYProjectionKernel weakL Iᵣ Iᵣ
local notation "Γ" => physicalWeightedFibreKernel R.isOpen hWeak (actualPhysicalDualSpeed I a b c k)
local notation "Γᵣ" => physicalWeightedFibreKernel R.reflectSpace.isOpen hWeak
  (actualPhysicalDualSpeed Iᵣ aᵣ bᵣ (-c) k)
local notation "iX" => greaterYInteriorChamberReflection I (n+1)
local notation "iY" => greaterYInteriorChamberReflection I (n+2)
local notation "iP" => greaterYInteriorPairReflection I (n+1)
local notation "Dᵣ" => ScalarRegularEndpointLimits.reflectSpace R D
local notation "qᵣ" => reflectedScalarStart q₀

include hN in
theorem greaterYOneRegularLeft_reflectedFellerLowerN :
    scalarFellerLowerN aᵣ bᵣ Iᵣ (-c) k (qᵣ).val = ⊤ := by
  change scalarFellerLowerN aᵣ bᵣ Iᵣ (-c) k (-q₀.val) = ⊤
  rwa [scalarFellerLowerN_reflectSpace]

include hc in
theorem actualGreaterYPhysicalWeightedFibreKernel_eq_transport {n : ℕ} :
    physicalWeightedFibreKernel R.isOpen (isClosed_greaterYInterlacing n) (actualPhysicalDualSpeed I a b c k) =
      transportKernelBetween (greaterYInteriorChamberReflection I n) (greaterYInteriorPairReflection I n)
        (physicalWeightedFibreKernel R.reflectSpace.isOpen (isClosed_greaterYInterlacing n)
          (actualPhysicalDualSpeed Iᵣ aᵣ bᵣ (-c) k)) :=
  physicalWeightedFibreKernel_eq_reflection R.isOpen
    (measurable_actualPhysicalDualSpeed R hc k) (measurable_actualPhysicalDualSpeed R.reflectSpace hcᵣ k)
    actualPhysicalDualSpeed_ne_top actualPhysicalDualSpeed_ne_top (actualPhysicalDualSpeed_reflectSpace a b I c k)

include Xᵣ Yᵣ Gᵣ D hd q₀ huv huvᵣ hN in
theorem actualGreaterYOneRegularLeftInteriorPairKernel_project_y (t : ℝ≥0) :
    Π ∘ₖ Q t = KY t ∘ₖ Π := by
  have hQ := actualGreaterYOneRegularLeftInteriorPairKernel_eq_transport (n := n+1)
    X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN t
  have hY := actualGreaterYOneRegularLeftInteriorLowerKernel_eq_transport (n := n+1)
    Y G R R' D' hd hNull hc hk L hb hρ hNoise q₀ u v huv hN Yᵣ Gᵣ uᵣ vᵣ huvᵣ t
  have hProj : transportKernelBetween iP iY Πᵣ = Π :=
    transportKernelBetween_deterministic iP iY measurable_liveYProjection measurable_liveYProjection
      (fun z => (greaterYInteriorPairReflection_lower I (n+1) z).symm)
  have hRight := actualGreaterYOneRegularRightInteriorPairKernel_project_y (n := n+1)
    Xᵣ Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣ Dᵣ' (dualDrift_eqOn_reflectSpace R hd)
    hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ qᵣ uᵣ vᵣ huvᵣ (greaterYOneRegularLeft_reflectedFellerLowerN q₀ hN) t
  rw [hQ,hY,← hProj,← transportKernelBetween_comp,← transportKernelBetween_comp,hRight]

include Xᵣ Yᵣ Gᵣ D hd q₀ huv huvᵣ hN in
theorem actualGreaterYOneRegularLeftInteriorWeightedLink_intertwining (t : ℝ≥0) :
    Γ ∘ₖ KX t = Q t ∘ₖ Γ := by
  have hQ := actualGreaterYOneRegularLeftInteriorPairKernel_eq_transport (n := n+1)
    X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN t
  have hX := actualFellerKMKernel_eq_reflectSpace (n := n+1) X Xᵣ R hNull hc hk t
  have hΓ := actualGreaterYPhysicalWeightedFibreKernel_eq_transport (n := n+1) R hc (k := k)
  have hRight := actualGreaterYOneRegularRightInteriorWeightedLink_intertwining (n := n)
    Xᵣ Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣ Dᵣ' (dualDrift_eqOn_reflectSpace R hd)
    hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ qᵣ uᵣ vᵣ huvᵣ (greaterYOneRegularLeft_reflectedFellerLowerN q₀ hN) t
  rw [hX,hQ,hΓ,← transportKernelBetween_comp,← transportKernelBetween_comp]
  exact congrArg (transportKernelBetween iX iP) hRight

include Xᵣ Yᵣ Gᵣ D hd q₀ huv huvᵣ hN in
theorem actualGreaterYOneRegularLeftInteriorPairKernel_isFinite (t : ℝ≥0) : IsFiniteKernel (Q t) := by
  rw [actualGreaterYOneRegularLeftInteriorPairKernel_eq_transport
    X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN]
  let _ := actualGreaterYOneRegularRightInteriorPairKernel_isFinite (n := n+1)
    Xᵣ Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣ Dᵣ' (dualDrift_eqOn_reflectSpace R hd)
    hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ qᵣ uᵣ vᵣ huvᵣ (greaterYOneRegularLeft_reflectedFellerLowerN q₀ hN) t
  exact transportKernelBetween_isFinite iP iP (Qᵣ t)

include Xᵣ Yᵣ Gᵣ D hd q₀ huv huvᵣ hN in
theorem actualGreaterYOneRegularLeftInteriorPairKernel_add
    (Lb : ℝ≥0) (hLb : LipschitzOnWith Lb b I) (s t : ℝ≥0) :
    Q (s+t) = Q t ∘ₖ Q s := by
  simp_rw [actualGreaterYOneRegularLeftInteriorPairKernel_eq_transport
    X Y G Xᵣ Yᵣ Gᵣ R R' D D' hd hNull hc hk L hb hρ hNoise q₀ u v huv uᵣ vᵣ huvᵣ hN]
  rw [← transportKernelBetween_comp,
    actualGreaterYOneRegularRightInteriorPairKernel_add (n := n)
      Xᵣ Yᵣ Gᵣ R.reflectSpace R'.reflectSpace Dᵣ Dᵣ' (dualDrift_eqOn_reflectSpace R hd)
      hNull hcᵣ hk L hbᵣ hρ hNoiseᵣ qᵣ uᵣ vᵣ huvᵣ (greaterYOneRegularLeft_reflectedFellerLowerN q₀ hN)
      Lb (lipschitzOnWith_reflectSpace hLb) s t]

@[simp] theorem actualGreaterYOneRegularLeftInteriorPairKernel_zero : Q 0 = Kernel.id := by
  rw [actualGreaterYOneRegularLeftInteriorPairKernel,actualGreaterYOneRegularLeftAmbientBlockKernel_zero,
    kernelOnEmbeddedCarrier_id]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
