module

public import HuaPickrell.MultilevelLaw

/-! From the same-basis reference construction to the original supplied-array
contract, retaining the actual trajectories and both original pushes. -/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
open InterlacingDiffusions InterlacingDiffusions.Stochastic
  InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace HuaPickrell.Multilevel

section Row

variable {Ω ι κ : Type*} [Preorder κ] {mΩ : MeasurableSpace Ω}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration Time mΩ}
  {B : ι → Time → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) μ}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) μ}
  {σ b : ℝ → ℝ} {w : InterlacingWallIndices ι κ} {eL eU : Option ℝ}
  {X LP UP : Time → Ω → ι → ℝ} {Y : Time → Ω → κ → ℝ} {r : Ω → Time}

/-- Restriction preserves the original row and moving-wall Stieltjes contact. -/
def restrictOriginalRowPrefix
    (S : MultilevelOriginalRowPrefix μ B hB ℱ hBa hind σ b w eL eU X Y LP UP r)
    (q : Ω → Time) (hq : ∀ᵐ ω ∂μ, q ω ≤ r ω) :
    MultilevelOriginalRowPrefix μ B hB ℱ hBa hind σ b w eL eU X Y LP UP q where
  lower := S.lower
  upper := S.upper
  equation i := (S.equation i).restrictPrefix q hq (S.lower i) (S.upper i)
    (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
  readout := by
    filter_upwards [S.readout, hq] with ω hω hqω t ht
    exact hω t (ht.trans hqω)
  incidence := by
    filter_upwards [S.incidence, hq] with ω hω hqω t ht
    exact hω t (ht.trans hqω)
  lower_contact i := by
    filter_upwards [S.lower_contact i, hq] with ω hω hqω
    exact ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr hqω) hω
  upper_contact i := by
    filter_upwards [S.upper_contact i, hq] with ω hω hqω
    exact ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr hqω) hω

end Row

section Reference

open InterlacingDiffusions.Multilevel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration Time mΩ} {I : Set ℝ}
  {B : ∀ n, Fin (n+1) → Time → Ω → ℝ}
  {hB : ∀ n i, IsBrownianReal (B n i) μ} {hBa : ∀ n i, StronglyAdapted ℱ (B n i)}
  {hind : ∀ n i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B n i t ω - B n i s ω) inferInstance) (ℱ s) μ}
  {z : ∀ n, GTInteriorRow I n} {hI : IsOpen I}
  {K : ∀ n, MarkovTransitionFamily (GTInteriorRow I n)}
  {link : ∀ n, Kernel (GTInteriorRow I (n+1)) (GTInteriorRow I n)}
  {ξ : ∀ n, Ω → GTInteriorRow I n} {noise : ∀ n, Ω → GTPhysicalPath n}
  {C : ℕ → MultilevelUpperCoefficients} {N : ℕ} {a₀ b₀ : ℝ → ℝ}

set_option backward.isDefEq.respectTransparency false in
/-- The reference positions and pushes satisfy the supplied-array contract on
any bounded stopping prefix. The reference already exists on all finite horizons. -/
theorem supplied_array_of_reference
    (base : GTReferenceBottomStep (B := B) z hI K ξ noise N
      (hB 0 0) (hBa 0 0) (hind 0 0) a₀ b₀)
    {X : GTReferenceFamily μ ℱ} (hBase : X 0 = base.bottom)
    (H : GTReferenceThrough (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      z hI K link ξ noise C N N X) :
    GTSuppliedArray (B := B) (hB := hB) (hBa := hBa) (hind := hind)
      ξ C N a₀ b₀ X.raw X.lowerPush X.upperPush := by
  refine ⟨fun n => (X n).adapted, fun n _ => (X n).continuous,
    fun n hn => (H.row n hn).initial, ?_, ?_, ?_⟩
  · intro n hn
    exact (H.domain n hn).mono fun _ h t _ i => h t i
  · intro r _ hBound _
    obtain ⟨T, hT⟩ := hBound
    obtain ⟨S, hS⟩ := base.equation T
    refine ⟨⟨S.scalarRestrict r (Eventually.of_forall hT), ?_, ?_⟩⟩
    · exact Eventually.of_forall fun ω t _ => by
        change S.path t ω = (X 0).path t ω 0
        rw [hBase, hS]
    · exact Eventually.of_forall fun ω t _ => by
        change (X 0).lowerPush t ω = 0 ∧ (X 0).upperPush t ω = 0
        rw [hBase, base.lowerPush_zero, base.upperPush_zero]
        exact ⟨rfl, rfl⟩
  · intro n hn r _ hBound _
    obtain ⟨T, hT⟩ := hBound
    obtain ⟨S⟩ := H.equation n hn T
    exact ⟨restrictOriginalRowPrefix S r (Eventually.of_forall hT)⟩

end Reference

end HuaPickrell.Multilevel
