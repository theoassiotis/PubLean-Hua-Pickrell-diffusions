module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularAbsorbingRightBlockContact

/-! Source-only construction of the genuine closed-wall C and D scalar
rows and both incident determinant contact cancellations for an absorbing primal right endpoint and a natural/exit left end.
The same reflected-dual kernel supplies the normalized C flux and D row. -/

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

include D hWall hSide q₀ hN hb hρ hNoise in
/-- All auxiliary duals are constructed from (R), (BC+) and YW. Both
actual lower rows have genuine joint C¹,² wall charts, their actual dual
backward equation, and zero physical reflection derivative. Both incident upper/lower contacts
have zero genuine inward determinant derivative, including physical-wall contacts. -/
theorem exists_regularAbsorbingRight_local_rows_and_contacts :
    ∃ d : ℝ → ℝ, EqOn d (fun z => deriv a z-b z) I ∧
      ∃ (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I wall)
        (hbd : LipschitzOnWith L d I) (W : ScalarOneWallExhaustion I false wall)
        (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
        (A : OneWallReflectedDEntry a d W (Y.realTimeKernel hNull Rd Dd L hbd hρ hNoise)),
        EqOn (scalarSpeedDensity a d c (1/(a c*k))) mhat I ∧
          ∃ F : I → ℝ → ℝ → ℝ,
            (∀ z t, 0 < t → EqOn (F z t)
              (fun y => diffusionTerminalC (p t.toNNReal) mhat y z.val) I) ∧
            (∀ z t, 0 < t → ∀ y ∈ insert wall I,
              HasDerivAt (fun w => A.density t.toNNReal y w / mhat w) (F z t y) z.val) ∧
            (∀ n : ℕ, ∃ J : C12JointFamilyOn
              (Ioi (0 : ℝ) ×ˢ oneWallRegularExtendedInterval false wall (W.cutoff n))
              (fun z t x => F z t (oneWallRegularArgument false wall x)),
              (∀ z t, 0 < t → ∀ x ∈ Icc (W.lower n) (W.upper n),
                (J.jets z).time t x = a x * (J.jets z).hessian t x 1 1 + d x * (J.jets z).space t x 1) ∧
              (∀ z t, 0 < t → (J.jets z).space t wall 1 = 0)) ∧
            ∀ (nx ny : ℕ) (rank : Matrix (Fin nx) (Fin ny) ℝ) (xp : Fin nx → I) (yp : Fin ny → I)
              (x : Fin nx → ℝ) (y : Fin ny → ℝ) (i : Fin nx) (j : Fin ny), x i = y j →
              y j ∈ insert wall I → ∀ (t : ℝ≥0), 0 < t →
              let K (x : Fin nx → ℝ) : Matrix (Fin nx ⊕ Fin ny) (Fin nx ⊕ Fin ny) ℝ :=
                Matrix.fromBlocks (fun i k => p t (x i) (xp k).val)
                  (fun i k => mhat (yp k).val * (X.absorbedRealCDF t (x i) (yp k).val-rank i k))
                  (fun j k => F (xp k) t (y j)) (fun j k => A.density t (y j) (yp k).val)
              HasDerivWithinAt (fun r => (K (Function.update x i r)).det) 0 (Iic wall) (x i) := by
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
  have hkd : 0 < 1/(a c*k) := one_div_pos.mpr (mul_pos (R.positive c hc) hk)
  have hEndD := regularAbsorbingRight_dual_opposite_nonregular R Rd hd hc hk q₀ hN
  obtain ⟨l,r,hl,hr,hI⟩ := scalar_open_interval_margin R.isOpen hc
  let u : I := ⟨c,hc⟩
  let v : I := ⟨r,hI ⟨(hl.trans hr).le,le_rfl⟩⟩
  let A := oneWallReflectedDEntry Y G Rd Dd hNull hc hkd L hbd hρ hNoise q₀ u v hr hEndD
  obtain ⟨F,hC,hCD,hJ⟩ := exists_regularAbsorbingRight_CEntry_closed_jets_of_normalized_D
    X Y G R Rd Dd hd hNull hc hk L hbd hρ hNoise q₀ u v hr hN D
  refine ⟨d,hd,Rd,Dd,hbd,W,Y,A,regularAbsorbingRight_dual_speedDensity_eq_scaleDensity R hd hc hk,F,hC,hCD,hJ,?_⟩
  intro nx ny rank xp yp x y i j hxy hy t ht
  exact regularAbsorbingRight_block_contact_neumann X Y G R Rd D Dd hd hNull hc hk L hbd hρ hNoise
    q₀ u v hr hN F hC (fun z t ht => hCD z t ht wall (mem_insert wall I)) rank xp yp x y i j hxy hy ht

end InterlacingDiffusions.Stochastic.ScalarStartLaw
