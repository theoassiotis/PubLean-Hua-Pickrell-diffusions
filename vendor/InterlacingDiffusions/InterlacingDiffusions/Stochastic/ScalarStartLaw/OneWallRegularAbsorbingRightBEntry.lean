module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularAbsorbingRightBClosedJets

/-! Source-only construction of the genuine closed-wall upper B row
for an absorbing primal right endpoint and a natural/exit left end. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 500000
set_option Elab.async false
set_option quotPrecheck false
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (hWall : wall ∈ closure I) (hSide : ∀ z ∈ I, z < wall)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (q₀ : I) (hN : scalarFellerLowerN a b I c k q₀.val = ⊤)
  (L : ℝ≥0) (hb : LipschitzOnWith L (fun z => deriv a z-b z) I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)

local notation "mhat" => scalarScaleDensity a b c k
local notation "p" => actualLifetimeRegularDensity X R hNull hc hk

include R D hWall hSide hNull hc hk q₀ hN hb hρ hNoise in
/-- Source-only closed-wall B continuation. Its value is the literal
weighted full absorbed primal cumulative on each physical compact chart; its original
backward PDE also holds at the absorbing endpoint. -/
theorem exists_regularAbsorbingRight_actualB_closed_backward_jets :
    ∃ W : ScalarOneWallExhaustion I false wall, ∀ (n : ℕ) (shift : ℝ),
      ∃ A : I → ℝ → ℝ → ℝ,
        (∀ z t, 0 < t → EqOn (A z t)
          (fun x => mhat z.val * (X.absorbedRealCDF t.toNNReal x z.val-shift))
          (Icc (W.lower n) (W.upper n))) ∧
        ∃ J : C12JointFamilyOn
          (Ioi (0 : ℝ) ×ˢ oneWallRegularExtendedInterval false wall (W.cutoff n)) A,
          (∀ z t, 0 < t → ∀ x ∈ Icc (W.lower n) (W.upper n),
            (J.jets z).time t x = a x * (J.jets z).hessian t x 1 1 + b x * (J.jets z).space t x 1) ∧
          (∀ z t, 0 < t → A z t wall = mhat z.val*(0-shift) ∧ (J.jets z).time t wall = 0) := by
  have hside (x : ℝ) (hx : x ∈ I) : if false then wall < x else x < wall := hSide x hx
  let W : ScalarOneWallExhaustion I false wall := ScalarOneWallExhaustion.ofInterior E R.ordConnected hWall hside
  obtain ⟨d,hd,Rd,Dd⟩ := D.exists_dual_extension R
  have hbd : LipschitzOnWith L d I := lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => by
    rw [hd hx,hd hy]
    exact hb.dist_le_mul x hx y hy
  obtain ⟨Y⟩ := exists_oneWallLifetimeKernelFamily_of_bcPlus (E := W)
    (hB := hB) (hBa := hBa) (hind := hind) hNull Rd Dd L hbd hρ hNoise hWall hside
  let G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind :=
    (exists_lifetimeScalarKernelFamily_of_regular hB ℱ hBa hind (fun N _ => hNull N) Rd.dual hc E).some
  obtain ⟨l,r,hl,hr,hI⟩ := scalar_open_interval_margin R.isOpen hc
  let u : I := ⟨c,hc⟩
  let v : I := ⟨r,hI ⟨(hl.trans hr).le,le_rfl⟩⟩
  refine ⟨W,?_⟩
  intro n shift
  exact exists_regularAbsorbingRight_BEntry_closed_backward_jets X Y G R Rd D Dd hd hNull hc hk
    L hbd hρ hNoise q₀ u v hr hN n shift

end InterlacingDiffusions.Stochastic.ScalarStartLaw
