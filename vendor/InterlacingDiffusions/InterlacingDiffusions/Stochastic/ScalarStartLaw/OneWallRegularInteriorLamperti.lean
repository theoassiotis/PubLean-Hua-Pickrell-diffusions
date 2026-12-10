module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularInteriorPrefix
public import InterlacingDiffusions.Stochastic.ReflectedScalarAdaptedUnitPrefix
public import InterlacingDiffusions.Stochastic.C12CompactJoinedPrefix

/-! Unit-noise coordinates on the actual fixed interior chart, with
the original Brownian drivers and the physical moving-wall pushes. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.TwoLevelInteriorChartPrefixData

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι] {m : MeasurableSpace Ω} {n : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
  {B : (ι ⊕ Fin (n+1)) → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {w : InterlacingWallIndices ι (Fin (n+1))}
  {Z : ℝ≥0 → Ω → (ι → ℝ) × (Fin (n+1) → ℝ)} {pL pU : ℝ≥0 → Ω → ι → ℝ}
  {κ : ℕ → Ω → ℝ≥0} {τ : Ω → WithTop ℝ≥0} {l u : ℝ} {T : ℝ≥0} {I : Set ℝ} {c : ℝ}
  (C : TwoLevelInteriorChartPrefixData P ℱ B hB hBa hind a b w Z pL pU κ τ l u T)
  (R : ScalarDiffusionRegularOn a b I) (hc : c ∈ I) (hlu : l ≤ u) (hI : Icc l u ⊆ I)
  (hNull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)

include R hc hlu hI hNull in
/-- The upper coordinate uses its original Brownian driver and both
individually weighted original regulators. Their measures are supported
only at the ranked wall contacts on the common interior prefix. -/
theorem exists_upperLampertiPrefix (j : ℕ) (i : ι) :
    ∃ S : ScalarLampertiPrefixData (C.upperEquation j i) c,
      (∀ᵐ ω ∂P, ∀ᵐ t ∂(S.lowerPush ω).measure.restrict (Iic (C.clock j ω)),
        ∃ k, w.lower i = some k ∧ (Z t ω).1 i = (Z t ω).2 k) ∧
      (∀ᵐ ω ∂P, ∀ᵐ t ∂(S.upperPush ω).measure.restrict (Iic (C.clock j ω)),
        ∃ k, w.upper i = some k ∧ (Z t ω).1 i = (Z t ω).2 k) := by
  have hRange : ∀ᵐ ω ∂P, ∀ t ≤ C.clock j ω, (C.upperEquation j i).path t ω ∈ Icc l u := by
    filter_upwards [C.upper_eq,C.range] with ω he hr t ht
    rw [(he j t ht i).1]
    exact (hr j t ht).1 i
  obtain ⟨S⟩ := (C.upperEquation j i).exists_scalarLampertiPrefixData R hc hlu hI hNull hRange
    (C.lowerPush_adapted j i) (C.upperPush_adapted j i)
  refine ⟨S,?_,?_⟩
  · filter_upwards [C.lower_contact,S.lower_ac] with ω hs ha
    exact (ha.restrict (Iic (C.clock j ω))).ae_le (hs j i)
  · filter_upwards [C.upper_contact,S.upper_ac] with ω hs ha
    exact (ha.restrict (Iic (C.clock j ω))).ae_le (hs j i)

include R hc hlu hI hNull in
/-- The autonomous lower coordinate uses the dual drift and its original
Brownian driver. Its auxiliary pushes vanish through the common chart clock. -/
theorem exists_lowerLampertiPrefix (j : ℕ) (i : Fin (n+1)) :
    ∃ S : ScalarLampertiPrefixData (C.lowerEquation j i).toReflectedSelf c,
      ∀ᵐ ω ∂P, ∀ t ≤ C.clock j ω, S.lowerPush ω t = 0 ∧ S.upperPush ω t = 0 := by
  let G := (C.lowerEquation j i).toReflectedSelf
  have hRange : ∀ᵐ ω ∂P, ∀ t ≤ C.clock j ω, G.path t ω ∈ Icc l u := by
    filter_upwards [C.lower_eq,C.range] with ω he hr t ht
    change (C.lowerEquation j i).path t ω ∈ Icc l u
    rw [he j t ht i]
    exact (hr j t ht).2 i
  obtain ⟨S⟩ := G.exists_scalarLampertiPrefixData R.dual hc hlu hI hNull hRange
    (fun _ => stronglyMeasurable_const) (fun _ => stronglyMeasurable_const)
  refine ⟨S,?_⟩
  filter_upwards [S.physical_push] with ω hp t ht
  simpa [G,UnreflectedPrefixEquation.toReflectedSelf_lowerPush,
    UnreflectedPrefixEquation.toReflectedSelf_upperPush,Reflection.stieltjesPrimitive] using hp t ht

end InterlacingDiffusions.Stochastic.TwoLevelInteriorChartPrefixData
