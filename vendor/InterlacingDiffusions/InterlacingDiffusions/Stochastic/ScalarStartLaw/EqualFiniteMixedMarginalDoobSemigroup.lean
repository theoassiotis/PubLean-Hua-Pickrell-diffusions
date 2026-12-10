module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualFiniteMixedDoobSemigroup
public import InterlacingDiffusions.Kernel.WeightedFibreUpperSupport
public import InterlacingDiffusions.Kernel.Projection

/-! The two finite mixed marginal Doob semigroups.
The link retains its upper starting point, and the lower projection is
surjective on the weakly interlacing interior carrier. -/

@[expose] public section
noncomputable section
set_option quotPrecheck false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace InterlacingDiffusions

private theorem semigroup_of_link_retraction {T X S : Type*} [AddMonoid T]
    [MeasurableSpace X] [MeasurableSpace S]
    (P : T → Kernel X X) (Q : T → Kernel S S) (L : Kernel X S) (proj : Kernel S X)
    (hRet : proj ∘ₖ L = Kernel.id) (hQ₀ : Q 0 = Kernel.id)
    (hQ : ∀ s t, Q (s+t) = Q t ∘ₖ Q s)
    (h : ∀ t, L ∘ₖ P t = Q t ∘ₖ L) :
    P 0 = Kernel.id ∧ ∀ s t, P (s+t) = P t ∘ₖ P s := by
  have cancel {A B : Kernel X X} (hAB : L ∘ₖ A = L ∘ₖ B) : A = B := by
    have hEq := congrArg (fun K => proj ∘ₖ K) hAB
    simpa only [← Kernel.comp_assoc,hRet,Kernel.id_comp] using hEq
  refine ⟨cancel ?_,fun s t => cancel ?_⟩
  · simpa only [hQ₀,Kernel.id_comp,Kernel.comp_id] using h 0
  · calc
      L ∘ₖ P (s+t) = Q (s+t) ∘ₖ L := h (s+t)
      _ = Q t ∘ₖ (Q s ∘ₖ L) := by rw [hQ,Kernel.comp_assoc]
      _ = L ∘ₖ (P t ∘ₖ P s) := by
        rw [← h s,← Kernel.comp_assoc,← h t,Kernel.comp_assoc]

private theorem semigroup_of_surjective_projection {T S Y : Type*} [AddMonoid T]
    [MeasurableSpace S] [MeasurableSpace Y]
    (Q : T → Kernel S S) (K : T → Kernel Y Y) {π : S → Y} (hπ : Measurable π)
    (hsurj : Function.Surjective π)
    (hQ₀ : Q 0 = Kernel.id) (hQ : ∀ s t, Q (s+t) = Q t ∘ₖ Q s)
    (h : ∀ t, Kernel.deterministic π hπ ∘ₖ Q t = K t ∘ₖ Kernel.deterministic π hπ) :
    K 0 = Kernel.id ∧ ∀ s t, K (s+t) = K t ∘ₖ K s := by
  let proj := Kernel.deterministic π hπ
  have cancel {A B : Kernel Y Y} (hAB : A ∘ₖ proj = B ∘ₖ proj) : A = B := by
    ext1 y
    obtain ⟨z,rfl⟩ := hsurj y
    rw [show proj = Kernel.deterministic π hπ from rfl,
      Kernel.comp_deterministic_eq_comap A hπ,Kernel.comp_deterministic_eq_comap B hπ] at hAB
    exact congrArg (fun κ => κ z) hAB
  refine ⟨cancel ?_,fun s t => cancel ?_⟩
  · simpa only [hQ₀,Kernel.id_comp,Kernel.comp_id] using (h 0).symm
  · calc
      K (s+t) ∘ₖ proj = proj ∘ₖ Q (s+t) := (h (s+t)).symm
      _ = (proj ∘ₖ Q t) ∘ₖ Q s := by rw [hQ,Kernel.comp_assoc]
      _ = (K t ∘ₖ K s) ∘ₖ proj := by rw [h t,Kernel.comp_assoc,h s,← Kernel.comp_assoc]

open InterlacingDiffusions.Analysis
namespace Stochastic.ScalarTwoRegularMixedSiegmundFamily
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

variable {n : ℕ}

local notation "I" => Ioo l u
local notation "Upper" => interiorStrictChamber I (n+1)
local notation "Q" => actualFiniteMixedEqualInteriorKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
local notation "Ky" => actualFiniteMixedUpperInteriorKernel Y Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise (m := n+1)
local notation "Qh" => actualFiniteMixedEqualJointDoobKernel (n := n)
  X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀

local notation "Pair" => (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)
local notation "Wk" => {z : Pair | equalInterlaces z.1 z.2}
local notation "Live" => interlacingLiveSet Wk I I
local notation "H" => actualFiniteMixedEqualNormalizer (n := n) R
local notation "Λ" => actualFiniteMixedEqualNormalizedLink (n := n) R
local notation "Kx" => actualFiniteMixedEqualUpperDoobKernel
  X hlu Dᵤ hNull R L hb hρ hNoise X₀ (n := n)
local notation "Kyd" => actualFiniteMixedEqualLowerDoobKernel (n := n)
  Y hlu Dₗ Dᵤ Y₀ hNull RY DY LY hbY hρ hNoise

include F in
theorem finiteMixedEqualDoobMarginalSemigroups
    (rate : ℝ) (h : Upper → ℝ≥0∞) (hh : Measurable h)
    (hPos : ∀ y, 0 < h y ∧ h y < ∞)
    (hEigen : ∀ t y, ∫⁻ y', h y' ∂Ky t y = fellerDoobEigenvalue rate t * h y)
    (hH : ∀ x : Upper, 0 < H h x ∧ H h x < ∞) :
    (Kx rate h 0 = Kernel.id ∧ ∀ s t, Kx rate h (s+t) = Kx rate h t ∘ₖ Kx rate h s) ∧
    (Kyd rate h 0 = Kernel.id ∧ ∀ s t, Kyd rate h (s+t) = Kyd rate h t ∘ₖ Kyd rate h s) := by
  have hJ := actualFiniteMixedEqualJointDoobKernel_semigroup F X Y hlu Dₗ Dᵤ Y₀
    hNull R RY DY L hb LY hbY hρ hNoise X₀ rate h hh hPos hEigen
  have hInter (t : ℝ≥0) := actualFiniteMixedEqualNormalizedIntertwining F X Y hlu Dₗ Dᵤ Y₀
    hNull R RY DY L hb LY hbY hρ hNoise X₀ rate h hh hPos hEigen hH t
  have hSurj : Function.Surjective (liveYProjection : Live → Upper) := by
    intro y
    have hy : equalInterlaces y.val y.val :=
      ⟨fun _ => le_rfl,fun i j hij => y.property.1.monotone (show i.val ≤ j.val by omega)⟩
    let z : Live := ⟨(y.val,y.val),hy,y.property.1,y.property.2,y.property.2⟩
    exact ⟨z,Subtype.ext rfl⟩
  refine ⟨?_,?_⟩
  · rcases isEmpty_or_nonempty Upper with hEmpty | hNonempty
    · exact ⟨by ext1 x; exact (hEmpty.false x).elim,
        fun s t => by ext1 x; exact (hEmpty.false x).elim⟩
    obtain ⟨x₀⟩ := hNonempty
    let π := physicalUpperProjection (weak := Wk) x₀
    have hm : Measurable π := measurable_physicalUpperProjection R.isOpen x₀
    let _ : IsMarkovKernel (Λ h) := (hInter 0).1
    have hRet : Kernel.deterministic π hm ∘ₖ Λ h = Kernel.id := by
      apply comp_projection_eq_id_of_ae _ hm
      intro x
      have hc : (l+u)/2 ∈ I := ⟨by linarith,by linarith⟩
      exact ae_normalizedPhysicalWeightedFibreKernel_projection R.isOpen
        (isClosed_equalInterlacing (n+1)) (measurable_actualPhysicalDualSpeed R hc 1)
        (fun z => actualPhysicalDualSpeed_ne_top z) (hh.comp measurable_liveYProjection) x₀ x
    exact semigroup_of_link_retraction (Kx rate h) (Qh rate h) (Λ h)
      (Kernel.deterministic π hm) hRet hJ.1 hJ.2.2 (fun t => (hInter t).2.2.2)
  · apply semigroup_of_surjective_projection (Qh rate h) (Kyd rate h)
      measurable_liveYProjection hSurj hJ.1 hJ.2.2
    intro t
    exact (actualFiniteMixedEqualLowerDoob_projection F X Y hlu Dₗ Dᵤ Y₀ hNull
      R RY DY L hb LY hbY hρ hNoise X₀ rate h hh hPos hEigen t).2.2

end Stochastic.ScalarTwoRegularMixedSiegmundFamily
end InterlacingDiffusions
