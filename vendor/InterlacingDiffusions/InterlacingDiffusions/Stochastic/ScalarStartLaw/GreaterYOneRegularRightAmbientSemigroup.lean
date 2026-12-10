module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GreaterYOneRegularRightAmbientBlockKernel

/-! Joint elapsed-time measurability and Chapman–Kolmogorov assembly
for the literal absorbing-right ambient block. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Set Matrix Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Measurable positive-time densities extend to a jointly measurable
kernel row by using the identity at time zero. -/
theorem measurable_timeDensityKernel {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [SFinite μ] (f : ScalarPositiveTime → S → S → ℝ≥0∞)
    (hf : Measurable (fun p : ScalarPositiveTime × S × S => f p.1 p.2.1 p.2.2)) :
    Measurable (fun p : S × ℝ≥0 => if h : 0 < p.2 then densityKernel μ (f ⟨p.2,h⟩) p.1
      else (Kernel.id : Kernel S S) p.1) := by
  let A := S × ScalarPositiveTime
  let Positive : Set (S × ℝ≥0) := {p | 0 < p.2}
  have hPositive : MeasurableSet Positive := measurableSet_lt measurable_const measurable_snd
  let fp (p : A) (z : S) := f p.2 p.1 z
  have hm : Measurable (Function.uncurry fp) :=
    hf.comp (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))
  let Kpos : Kernel A S := densityKernel μ fp
  let j (p : Positive) : A := (p.val.1,⟨p.val.2,p.property⟩)
  have hj : Measurable j := ((measurable_fst.comp measurable_subtype_coe).prodMk
    (measurable_snd.comp measurable_subtype_coe).subtype_mk)
  have hPos : Measurable (fun p : Positive => Kpos (j p)) := Kpos.measurable.comp hj
  have hZero : Measurable (fun p : (Positiveᶜ : Set (S × ℝ≥0)) => (Kernel.id : Kernel S S) p.val.1) :=
    Kernel.id.measurable.comp (measurable_fst.comp measurable_subtype_coe)
  have he : (fun p : S × ℝ≥0 => if h : 0 < p.2 then densityKernel μ (f ⟨p.2,h⟩) p.1
      else (Kernel.id : Kernel S S) p.1) =
      (fun p => if h : p ∈ Positive then Kpos (j ⟨p,h⟩) else (Kernel.id : Kernel S S) p.1) := by
    funext p
    by_cases hp : 0 < p.2
    · have hp' : p ∈ Positive := hp
      rw [dite_eq_left hp,dite_eq_left hp']
      have hF : Measurable (Function.uncurry (f ⟨p.2,hp⟩)) :=
        Measurable.of_uncurry_left (f := fun r (q : S × S) => f r q.1 q.2) hf
      rw [show Kpos (j ⟨p,hp'⟩) = densityKernel μ fp (j ⟨p,hp'⟩) from rfl,
        densityKernel_apply _ hm,densityKernel_apply _ hF]
    · have hp' : p ∉ Positive := hp
      rw [dite_eq_right hp,dite_eq_right hp']
  rw [he]
  exact hPos.dite hZero hPositive

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I false wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall) (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerLowerN a b I c k q₀.val = ⊤)

variable {n : ℕ}
local notation "Idx" => Fin n ⊕ Fin (n+1)
local notation "State" => (Idx → ℝ)
local notation "Live" => greaterYOneRegularRightLiveState n I wall
local notation "O" => rankedInteriorTerminal (greaterYFlowRankEquiv n) I
local notation "K" => actualGreaterYOneRegularRightAmbientBlockKernel (n := n) X Y G R R' D' hNull hc hk
  L hbd hρ hNoise u v
local notation "weight" => actualGreaterYOneRegularRightAmbientBlockWeight (n := n) X Y G R R' D' hNull hc hk
  L hbd hρ hNoise u v

/-- One Borel kernel over the physical starts and all elapsed times. At
elapsed time zero its row is the Dirac measure at the supplied start. -/
def actualGreaterYOneRegularRightAmbientAllTimeKernel : Kernel (State × ℝ≥0) State := by
  refine ⟨fun p => K p.2 p.1, ?_⟩
  have hm := measurable_timeDensityKernel (volume.restrict O) weight
    (measurable_actualGreaterYOneRegularRightAmbientBlockWeight_joint (n := n) X Y G R R' D D' hd hNull
      hc hk L hbd hρ hNoise q₀ u v huv hEnd)
  have he : (fun p : State × ℝ≥0 => K p.2 p.1) =
      (fun p => if h : 0 < p.2 then densityKernel (volume.restrict O) (weight ⟨p.2,h⟩) p.1
        else (Kernel.id : Kernel State State) p.1) := by
    funext p
    rw [actualGreaterYOneRegularRightAmbientBlockKernel]
    split <;> rfl
  rw [he]
  exact hm

@[simp] theorem actualGreaterYOneRegularRightAmbientAllTimeKernel_apply (w : State) (t : ℝ≥0) :
    actualGreaterYOneRegularRightAmbientAllTimeKernel (n := n) X Y G R R' D D' hd hNull hc hk
      L hbd hρ hNoise q₀ u v huv hEnd (w,t) = K t w := rfl

include D hd q₀ huv hEnd in
/-- A family of actual fixed-start killed laws with their conditional
transitions yields Chapman–Kolmogorov for the same Borel block. Illegal
ambient starts have zero rows at positive times. -/
theorem actualGreaterYOneRegularRightAmbientBlockKernel_add_of_killed_laws
    (hLaws : ∀ w ∈ Live, ∃ law : ℝ≥0 → Measure State,
      (∀ r > 0, law r = K r w) ∧
        (∀ ⦃s t : ℝ≥0⦄, s < t → law t = (law s).bind (K (t-s))))
    (s t : ℝ≥0) : K (s+t) = K t ∘ₖ K s := by
  have hK0 : K 0 = Kernel.id := actualGreaterYOneRegularRightAmbientBlockKernel_zero (n := n)
    X Y G R R' D' hNull hc hk L hbd hρ hNoise u v
  rcases eq_zero_or_pos s with rfl | hs
  · rw [zero_add,hK0,Kernel.comp_id]
  rcases eq_zero_or_pos t with rfl | ht
  · rw [add_zero,hK0,Kernel.id_comp]
  ext1 w
  by_cases hw : w ∈ Live
  · obtain ⟨law,hLaw,hStep⟩ := hLaws w hw
    have h := hStep (lt_add_of_pos_right s ht)
    rw [hLaw _ (add_pos hs ht),hLaw _ hs,add_tsub_cancel_left] at h
    rw [Kernel.comp_apply]
    exact h
  · have hn (r : ℝ≥0) (hr : 0 < r) : K r w = 0 :=
      actualGreaterYOneRegularRightAmbientBlockKernel_apply_of_notMem X Y G R R' D D' hd hNull hc hk
        L hbd hρ hNoise q₀ u v huv hEnd hr hw
    rw [Kernel.comp_apply,hn (s+t) (add_pos hs ht),hn s hs,Measure.bind_zero_left]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
