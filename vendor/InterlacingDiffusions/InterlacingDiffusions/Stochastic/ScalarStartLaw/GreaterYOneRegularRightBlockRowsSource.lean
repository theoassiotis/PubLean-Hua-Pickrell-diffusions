module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightBlockRows

/-! Source-only producer for the right-regular opposite unequal scalar block.
The full absorbed CDF, opposite lower N infinity condition and original
scale normalization are retained throughout the constructed row family. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

open Set Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw
open OneWallLifetimeKernelFamily

/-- A single common open chart for literal rows on the whole physical
closed compact interval, with the original PDE and reflection identities. -/
def RightAbsorbingBlockJointJets {nx ny : ℕ} (I : Set ℝ)
    (a b d m : ℝ → ℝ) (r wall : ℝ)
    (rows : ((Fin nx ⊕ Fin ny) → I) → (Fin nx ⊕ Fin ny) → ℝ → ℝ →
      (Fin nx ⊕ Fin ny) → ℝ) : Prop :=
    ∃ O : Set ℝ, IsOpen O ∧ Icc r wall ⊆ O ∧
      ∃ K : ((Fin nx ⊕ Fin ny) → I) → (Fin nx ⊕ Fin ny) → ℝ → ℝ → (Fin nx ⊕ Fin ny) → ℝ,
        (∀ z i j t x, 0 < t → x ∈ Icc r wall →
          K z i t x j = rows z i t x j) ∧
        ∃ J : ∀ i j, C12JointFamilyOn (Ioi (0 : ℝ) ×ˢ O) (fun z t x => K z i t x j),
          (∀ z i j t x, 0 < t → x ∈ Icc r wall →
            ((J i j).jets z).time t x =
              a x * ((J i j).jets z).hessian t x 1 1 +
              (Sum.elim (fun _ : Fin nx => b) (fun _ : Fin ny => d) i) x *
                ((J i j).jets z).space t x 1) ∧
          (∀ z (i : Fin nx) (j : Fin ny) k t x, 0 < t → x ∈ Icc r wall →
            ((J (.inl i) k).jets z).space t x 1 = -(m x) * K z (.inr j) t x k) ∧
          (∀ z (j : Fin ny) k t, 0 < t → ((J (.inr j) k).jets z).space t wall 1 = 0)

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
/-- Construct the actual dual families and every compact four-row chart
from primal regularity, BC+ and the opposite natural/exit N condition. -/
theorem exists_absorbingRightBlock_source_joint_rows :
    ∃ d : ℝ → ℝ, EqOn d (fun z => deriv a z-b z) I ∧
      ∃ (Rd : ScalarDiffusionRegularOn a d I) (Dd : ScalarRegularEndpointLimits a d I wall)
        (hbd : LipschitzOnWith L d I) (W : ScalarOneWallExhaustion I false wall)
        (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
        (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
        (u v : I), u.val < v.val ∧
        EqOn (scalarSpeedDensity a d c (1/(a c*k))) mhat I ∧
        ∀ (nx ny : ℕ) (rank : Matrix (Fin nx) (Fin ny) ℝ) (n : ℕ),
          RightAbsorbingBlockJointJets I a b d mhat (W.cutoff n) wall
            (absorbingRightBlockRows X Y G R Rd Dd hNull hc hk L hbd hρ hNoise u v rank) := by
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
  refine ⟨d,hd,Rd,Dd,hbd,W,Y,G,u,v,hr,
    regularAbsorbingRight_dual_speedDensity_eq_scaleDensity R hd hc hk,?_⟩
  intro nx ny rank n
  exact exists_absorbingRightBlock_joint_row_jets X Y G R Rd D Dd hd hNull hc hk L hbd hρ hNoise
    q₀ u v hr hN rank n

end InterlacingDiffusions.Stochastic.ScalarStartLaw
