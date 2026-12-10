module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYTwoRegularTerminalProjection
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightBlockRowsContacts

/-! Terminal-gap integration of the actual one-right-wall greater-Y block. -/

@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 700000
set_option quotPrecheck false

open Set Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)

local notation "p" => actualLifetimeRegularDensity X R hNull hc hk
local notation "mhat" => scalarScaleDensity a b c k

/-- The pair terminal integral is the determinant of the same reflected
scalar density that supplies the lower rows. The integration includes
every closed gap between consecutive terminal lower points. -/
theorem integral_regularAbsorbingRight_greaterYDensity_terminal {n : ℕ}
    (C D : ℝ → ℝ → ℝ) {t : ℝ≥0} (ht : 0 < t)
    (hC : ∀ y ∈ insert wall I, ContinuousOn (C y) I)
    (hCD : ∀ y ∈ insert wall I, ∀ z ∈ I,
      HasDerivAt (fun r => D y r / mhat r) (C y z) z)
    (x : Fin n → ℝ) (y z : Fin (n+1) → ℝ)
    (hy : ∀ i, y i ∈ insert wall I) (hz : ∀ j, z j ∈ I) (hOrder : Monotone z) :
    let q := fun xp : Fin n → ℝ =>
      (Matrix.fromBlocks (BlockFormula.A (p t) x xp)
        (fun i j => mhat (z j) * (X.absorbedRealCDF t (x i) (z j) - greaterYRankStep n i j))
        (fun i j => C (y i) (xp j)) (BlockFormula.D D y z)).det
    IntegrableOn q (fibre z) ∧ (∫ xp in fibre z, q xp) = determinantKernel D y z := by
  classical
  have hBox (j : Fin n) : Icc (z j.castSucc) (z j.succ) ⊆ I :=
    R.ordConnected.out (hz j.castSucc) (hz j.succ)
  have hP (i j : Fin n) : IntegrableOn (p t (x i)) (Icc (z j.castSucc) (z j.succ)) ∧
      (∫ r in Icc (z j.castSucc) (z j.succ), p t (x i) r) =
        X.absorbedRealCDF t (x i) (z j.succ) - X.absorbedRealCDF t (x i) (z j.castSucc) := by
    apply integrableOn_Icc_integral_eq_sub_of_continuous_hasDerivAt (hOrder j.castSucc_lt_succ.le)
    · by_cases hx : x i ∈ I
      · exact (actualLifetimeRegularDensity_continuousOn_pair X R hNull hc hk ht).comp
          (continuous_const.prodMk continuous_id).continuousOn (fun r hr => ⟨hx,hBox j hr⟩)
      · convert (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))).continuousOn using 1
        funext r
        unfold actualLifetimeRegularDensity lifetimeHalfTimeLebesgueDensity halfTimeRieszDensity
        simp [actualLifetimeRieszRow,hx]
    · intro r hr
      by_cases hx : x i ∈ I
      · exact actual_absorbedCDF_terminal_deriv X R hNull hc hk ht ⟨x i,hx⟩ ⟨r,hBox j hr⟩
      · have hp0 : p t (x i) r = 0 := by
          unfold actualLifetimeRegularDensity lifetimeHalfTimeLebesgueDensity halfTimeRieszDensity
          simp [actualLifetimeRieszRow,hx]
        rw [hp0]
        have hzero : X.absorbedRealCDF t (x i) = fun _ => 0 := by
          funext u
          simp [LifetimeScalarKernelFamily.absorbedRealCDF,hx]
        rw [hzero]
        exact hasDerivAt_const r 0
  have hCI (i : Fin (n+1)) (j : Fin n) :=
    integrableOn_Icc_integral_eq_sub_of_continuous_hasDerivAt (hOrder j.castSucc_lt_succ.le)
      ((hC (y i) (hy i)).mono (hBox j)) (fun r hr => hCD (y i) (hy i) r (hBox j hr))
  apply integral_greaterY_closedBlock_terminal_of_primitives (p t) (X.absorbedRealCDF t) C D
    (fun y z => D y z / mhat z) mhat x y z
    (fun i j => (hP i j).1) (fun i j => (hCI i j).1)
    (fun i j => (hP i j).2) (fun i j => (hCI i j).2)
  intro i j
  have hm := (scalarScaleDensity_pos a b c hk (z j)).ne'
  field_simp

/-- The genuine joint C charts give continuity in the terminal scalar
argument even when the starting lower point is the reflecting wall. -/
theorem continuous_regularAbsorbingRight_C_terminal
    (W : ScalarOneWallExhaustion I false wall) (F : I → ℝ → ℝ → ℝ)
    (hJ : ∀ m : ℕ, Nonempty (C12JointFamilyOn
      (Ioi (0 : ℝ) ×ˢ oneWallRegularExtendedInterval false wall (W.cutoff m))
      (fun z t x => F z t (oneWallRegularArgument false wall x))))
    {t : ℝ} (ht : 0 < t) {y : ℝ} (hy : y ∈ insert wall I)
    (hSide : ∀ r ∈ I, r < wall) : Continuous (fun z : I => F z t y) := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ, y ∈ Icc (W.cutoff m) wall := by
    rcases mem_insert_iff.mp hy with rfl | hy
    · exact ⟨0,(W.wall_gap 0).le,le_rfl⟩
    · obtain ⟨m,hm⟩ := W.covers y hy
      exact ⟨m,hm.le,(hSide y hy).le⟩
  obtain ⟨j,_,hChart⟩ := exists_oneWallRegularExtendedInterval_contains_chart W m
  obtain ⟨J⟩ := hJ j
  have hC : Continuous (fun z : I => F z t (oneWallRegularArgument false wall y)) := by
    apply continuousOn_univ.mp
    exact J.value.comp (f := fun z : I => ((t,y),z))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨⟨ht,hChart hm⟩,mem_univ _⟩)
  rwa [oneWallRegularArgument_eq_self_on_chart W m hm] at hC

variable {d : ℝ → ℝ} {W : ScalarOneWallExhaustion I false wall}
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z - d z) E hB ℱ hBa hind)
  (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall) (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z - b z) I)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hN : scalarFellerLowerN a b I c k q₀.val = ⊤)

local notation "C₀" => absorbingRightBlockC Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "hkd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "D₀" => Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc hkd

include D hd q₀ huv hN in
/-- Terminal projection of the literal right-wall block, with the same
actual continued C entry on reflecting lower starts as in the stopped test. -/
theorem integral_absorbingRightBlockDensity_terminal {n : ℕ}
    {t : ℝ≥0} (ht : 0 < t) (x : Fin n → ℝ) (y z : Fin (n+1) → ℝ)
    (hy : ∀ i, y i ∈ insert wall I) (hz : ∀ j, z j ∈ I) (hOrder : Monotone z) :
    let q := fun xp : Fin n → ℝ =>
      (Matrix.fromBlocks (BlockFormula.A (p t) x xp)
        (fun i j => mhat (z j) * (X.absorbedRealCDF t (x i) (z j) - greaterYRankStep n i j))
        (fun i j => C₀ t (y i) (xp j)) (BlockFormula.D (D₀ t u v) y z)).det
    IntegrableOn q (fibre z) ∧ (∫ xp in fibre z, q xp) = determinantKernel (D₀ t u v) y z := by
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  obtain ⟨F,_,hF,hJ⟩ := exists_regularAbsorbingRight_CEntry_closed_jets_of_normalized_D
    X Y G R R' D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hN D
  have hDer (r : ℝ) (hr : r ∈ insert wall I) (s : I) :
      HasDerivAt (fun w => D₀ t u v r w / mhat w) (C₀ t r s.val) s.val := by
    simpa only [Real.toNNReal_coe] using absorbingRightBlockC_hasDerivAt_normalized_D
      X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hN ht' hr s
  have hContinuous (r : ℝ) (hr : r ∈ insert wall I) : ContinuousOn (C₀ t r) I := by
    have hC := continuous_regularAbsorbingRight_C_terminal W F
      (fun j => by obtain ⟨J,_,_⟩ := hJ j; exact ⟨J⟩) ht' hr
      (fun s hs => W.strict_side_of_mem R.ordConnected D.endpoint_outside hs)
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert hC using 1
    funext s
    have h := (hF s t ht' r hr).deriv
    unfold absorbingRightBlockC
    exact h
  exact integral_regularAbsorbingRight_greaterYDensity_terminal X R hNull hc hk (C₀ t) (D₀ t u v) ht
    hContinuous (fun r hr s hs => hDer r hr ⟨s,hs⟩) x y z hy hz hOrder

end InterlacingDiffusions.Stochastic.ScalarStartLaw
