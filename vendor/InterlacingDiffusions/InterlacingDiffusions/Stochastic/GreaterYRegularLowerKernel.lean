module

public import InterlacingDiffusions.Stochastic.GreaterYRegularLowerRow
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUpperRestart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularUpperSemigroup

/-! The actual physical reflected lower row has the two-wall
Karlin--McGregor kernel, with collision as its only death. The lower
Lipschitz drift premise is precisely the dual Yamada--Watanabe premise;
the raw lower construction itself does not require this strengthening. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.PhysicalReflectedLowerRow
open ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P}
  {a d : ℝ → ℝ} {l u : ℝ} {y : Fin (n+1) → ℝ}
  (G : PhysicalReflectedLowerRow P n B hB ℱ hBa hind a d l u y)

/-- Literal lower collision-killed observation on the original basis. -/
def killedLaw (t : ℝ≥0) : Measure (Fin (n+1) → ℝ) :=
  Measure.map (G.path t) (P.restrict {ω | (t : WithTop ℝ≥0) < G.collisionTime ω})

theorem killedLaw_eq_reflectedCollisionKilledLaw (t : ℝ≥0) :
    G.killedLaw t = reflectedCollisionKilledLaw P G.path t := by
  unfold killedLaw reflectedCollisionKilledLaw
  congr 2
  ext ω
  exact G.lt_collisionTime_iff ω t

theorem killedLaw_zero (hy : StrictMono y) : G.killedLaw 0 = Measure.dirac y := by
  rw [killedLaw_eq_reflectedCollisionKilledLaw,reflectedCollisionKilledLaw]
  have hLive : (collisionEvent G.path 0)ᶜ = univ := by
    apply eq_univ_of_forall
    rintro ω ⟨s,hs,hbad⟩
    have hs0 : s = 0 := le_antisymm hs bot_le
    rw [hs0,G.initial] at hbad
    exact hbad hy.injective
  rw [hLive,Measure.restrict_univ,show G.path 0 = fun _ => y from funext G.initial,
    Measure.map_const,measure_univ,one_smul]

/-- The actual lower equations agree with the genuine reflected scalar
families on the same drivers, simultaneously for every time. -/
theorem ae_path_eq_scalarFamilies {E : ScalarTwoRegularExtension a d l u}
    (V : ∀ i, ScalarTwoRegularSiegmundFamily P (B i) (hB i) ℱ (hBa i) (hind i) E)
    (hlu : l < u) (hyD : ∀ i, y i ∈ Icc l u)
    (L : ℝ≥0) (hd : LipschitzOnWith L d (Ioo l u))
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N) :
    ∀ᵐ ω ∂P, ∀ t, G.path t ω = twoRegularUpperPath V (fun i => ⟨y i,hyD i⟩) t ω := by
  obtain ⟨Lσ,hσ,hdc⟩ := ScalarTwoRegularSiegmundFamily.noise_and_drift_lipschitz hlu L hd E
  have hN := fixedWall_noise_linearModulus hlu.le Lσ hσ
  have h (j : ℕ) (i : Fin (n+1)) : ∀ᵐ ω ∂P, ∀ t ≤ scalarInteriorHorizon j,
      G.path t ω i = ((V i).reflected ⟨y i,hyD i⟩).path t ω := by
    let T := scalarInteriorHorizon j
    obtain ⟨S,hS,_,_,_,_⟩ := (V i).exists_sourceReflectedPrefix hlu
      (fun N _ hN => hNull N hN) ⟨y i,hyD i⟩ T
    have hGD : ∀ᵐ ω ∂P, ∀ t ≤ T, (G.equation T i).path t ω ∈ Icc l u := by
      rw [G.equation_path]
      exact Eventually.of_forall fun ω t _ => G.domain ω t i
    have hSD : ∀ᵐ ω ∂P, ∀ t ≤ T, S.path t ω ∈ Icc l u := by
      filter_upwards [S.lower_bound,S.upper_bound] with ω hl hu t ht
      exact ⟨hl t ht,hu t ht⟩
    have h0 : (G.equation T i).path 0 =ᵐ[P] S.path 0 := by
      rw [G.equation_path,hS]
      exact Eventually.of_forall fun ω =>
        (congrFun (G.initial ω) i).trans
          (congrFun (twoRegularUpperPath_initial V (fun i => ⟨y i,hyD i⟩) ω) i).symm
    have he := (G.equation T i).finite_prefix_pathwise_unique_of_modulus S scalarLinearYWModulus
      (Lσ^2*(u-l).toNNReal) (fun z hz v hv _ => hN z hz v hv) hGD hSD L hdc h0
    rwa [G.equation_path,hS] at he
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (h j)] with ω hω t
  obtain ⟨j,hj⟩ := exists_nat_ge t
  exact funext fun i => hω j i t (hj.trans (le_add_of_nonneg_right zero_le))

section Kernel

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {B₀ : ℝ≥0 → Ω₀ → ℝ} {hB₀ : IsBrownianReal B₀ P₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀}
  {hBa₀ : StronglyAdapted ℱ₀ B₀}
  {hind₀ : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B₀ t ω-B₀ s ω) inferInstance) (ℱ₀ s) P₀}
  {E : ScalarTwoRegularExtension a d l u}
  (F : ScalarTwoRegularSiegmundFamily P₀ B₀ hB₀ ℱ₀ hBa₀ hind₀ E)
  (hlu : l < u) (hNull₀ : ∀ N : Set Ω₀, P₀ N=0 → MeasurableSet[ℱ₀ 0] N)
  (L : ℝ≥0) (hd : LipschitzOnWith L d (Ioo l u))
  (R : ScalarDiffusionRegularOn a d (Ioo l u))

local notation "Row" => (Fin (n+1) → ℝ)
local notation "Physical" => interiorStrictChamber (Icc l u) (n+1)
local notation "Interior" => interiorStrictChamber (Ioo l u) (n+1)
local notation "Ka" => F.actualTwoRegularUpperAmbientKernel (m := n+1) hlu hNull₀ L hd R

omit G in
/-- A Borel ambient lower transition, using the literal determinant at
positive time and the identity at zero. Invalid positive-time starts die. -/
def killedKernel (t : ℝ≥0) : Kernel Row Row := by
  classical
  exact if 0 < t then
    ⟨(interiorStrictChamber (Icc l u) (n+1)).piecewise (Ka t) (fun _ => 0),
      (Ka t).measurable.piecewise ScalarTwoRegularSiegmundFamily.measurableSet_twoRegularUpperState measurable_const⟩
  else Kernel.id

local notation "K" => killedKernel (n := n) F hlu hNull₀ L hd R

omit G in
@[simp] theorem killedKernel_zero : K 0 = Kernel.id := by simp [killedKernel]

variable (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hPaths : iIndepFun (fun i ω t => B i t ω) P)
  (hVector : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω i => B i t ω-B i s ω) inferInstance) (ℱ s) P)
  (V : ∀ i, ScalarTwoRegularSiegmundFamily P (B i) (hB i) ℱ (hBa i) (hind i) E)
  (hy : StrictMono y) (hyD : ∀ i, y i ∈ Icc l u)

include hNull hPaths hVector V hy hyD

/-- Exact lower Karlin--McGregor kernel on the constructed original
paths, including physical reflecting starts and time zero. -/
theorem killedLaw_eq_kernel (t : ℝ≥0) : G.killedLaw t = K t y := by
  classical
  rcases eq_zero_or_pos t with rfl | ht
  · rw [G.killedLaw_zero hy,killedKernel_zero,Kernel.id_apply]
  have hG := G.ae_path_eq_scalarFamilies V hlu hyD L hd hNull
  have hEq := reflectedCollisionKilledLaw_congr_prefix P G.path
    (twoRegularUpperPath V (fun i => ⟨y i,hyD i⟩)) t
    (hG.mono fun _ h s _ => h s)
  rw [G.killedLaw_eq_reflectedCollisionKilledLaw t,hEq]
  let z : Physical := ⟨y,hy,hyD⟩
  have hK := F.map_actualTwoRegularUpperKernel_eq_collisionKilledLaw hlu hNull₀ L hd R
    hNull hPaths hVector V ht z
  rw [killedKernel,ite_eq_left ht,Kernel.coe_mk,Set.piecewise_eq_of_mem _ _ _ (show y ∈ Physical from z.property)]
  exact hK.symm.trans (F.map_actualTwoRegularUpperKernel_eq_ambient hlu hNull₀ L hd R ht z)

/-- The positive-time lower law has the literal reflected density
determinant on the open strict terminal chamber. -/
theorem killedLaw_eq_density {t : ℝ≥0} (ht : 0 < t) :
    G.killedLaw t = ((volume : Measure Row).restrict Interior).withDensity
      (fun z => ENNReal.ofReal (determinantKernel
        (F.reflectedLebesgueDensity hlu hNull₀ L hd R t) y z)) := by
  classical
  rw [killedLaw_eq_kernel G F hlu hNull₀ L hd R hNull hPaths hVector V hy hyD t]
  let z : Physical := ⟨y,hy,hyD⟩
  rw [killedKernel,ite_eq_left ht,Kernel.coe_mk,Set.piecewise_eq_of_mem _ _ _ (show y ∈ Physical from z.property)]
  exact (F.map_actualTwoRegularUpperKernel_eq_ambient hlu hNull₀ L hd R ht z).symm.trans
    (F.map_actualTwoRegularUpperKernel_pos hlu hNull₀ L hd R ht z)

/-- Conditional lower killed law on every event in the original earlier
filtration. Both physical reflections remain part of the live paths. -/
theorem conditional_killedLaw_eq_bind (s t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    Measure.map (G.path (s+t))
        (P.restrict (A ∩ {ω | ((s+t : ℝ≥0) : WithTop ℝ≥0) < G.collisionTime ω})) =
      (Measure.map (G.path s)
        (P.restrict (A ∩ {ω | (s : WithTop ℝ≥0) < G.collisionTime ω}))).bind (K t) := by
  classical
  rcases eq_zero_or_pos t with rfl | ht
  · simp only [add_zero,killedKernel_zero,Measure.id_comp]
  let X := twoRegularUpperPath V (fun i => ⟨y i,hyD i⟩)
  have hG := G.ae_path_eq_scalarFamilies V hlu hyD L hd hNull
  have hEvt (r : ℝ≥0) :
      A ∩ {ω | (r : WithTop ℝ≥0) < G.collisionTime ω} =ᵐ[P] A ∩ (collisionEvent X r)ᶜ := by
    have he := ae_collisionEvent_congr_prefix P G.path X r (hG.mono fun _ h s _ => h s)
    filter_upwards [he] with ω hω
    apply propext
    exact and_congr_right fun _ => (G.lt_collisionTime_iff ω r).trans (not_congr (iff_of_eq hω))
  have hMap (r : ℝ≥0) :
      Measure.map (G.path r) (P.restrict (A ∩ {ω | (r : WithTop ℝ≥0) < G.collisionTime ω})) =
        Measure.map (X r) (P.restrict (A ∩ (collisionEvent X r)ᶜ)) := by
    rw [Measure.restrict_congr_set (hEvt r)]
    exact Measure.map_congr (ae_restrict_of_ae (hG.mono fun _ h => h r))
  rw [hMap (s+t),hMap s]
  let z : Physical := ⟨y,hy,hyD⟩
  have h := F.twoRegularUpperCollisionKilledLaw_eq_bind V hlu hNull₀ L hd R hNull hPaths hVector z s ht A hA
  simpa only [killedKernel,ite_eq_left ht,Kernel.coe_mk] using h

omit V in
/-- The source scalar families needed in the kernel comparison are
constructed on the lower Brownian basis; no supplied family is needed. -/
theorem killedLaw_eq_kernel_constructed (t : ℝ≥0) : G.killedLaw t = K t y := by
  let V (i : Fin (n+1)) := (exists_scalarTwoRegularSiegmundFamily (hB i) ℱ (hBa i) (hind i)
    (fun N _ hN => hNull N hN) E hlu).some
  exact killedLaw_eq_kernel G F hlu hNull₀ L hd R hNull hPaths hVector V hy hyD t

omit V in
/-- The actual lower density identity without a supplied scalar-family
premise. Its lower death is the physical reflected first collision. -/
theorem killedLaw_eq_density_constructed {t : ℝ≥0} (ht : 0 < t) :
    G.killedLaw t = ((volume : Measure Row).restrict Interior).withDensity
      (fun z => ENNReal.ofReal (determinantKernel
        (F.reflectedLebesgueDensity hlu hNull₀ L hd R t) y z)) := by
  let V (i : Fin (n+1)) := (exists_scalarTwoRegularSiegmundFamily (hB i) ℱ (hBa i) (hind i)
    (fun N _ hN => hNull N hN) E hlu).some
  exact killedLaw_eq_density G F hlu hNull₀ L hd R hNull hPaths hVector V hy hyD ht

omit V in
/-- The actual lower conditional killed law with all scalar families
constructed, on every original earlier event and including zero delay. -/
theorem conditional_killedLaw_eq_bind_constructed (s t : ℝ≥0)
    (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    Measure.map (G.path (s+t))
        (P.restrict (A ∩ {ω | ((s+t : ℝ≥0) : WithTop ℝ≥0) < G.collisionTime ω})) =
      (Measure.map (G.path s)
        (P.restrict (A ∩ {ω | (s : WithTop ℝ≥0) < G.collisionTime ω}))).bind (K t) := by
  let V (i : Fin (n+1)) := (exists_scalarTwoRegularSiegmundFamily (hB i) ℱ (hBa i) (hind i)
    (fun N _ hN => hNull N hN) E hlu).some
  exact conditional_killedLaw_eq_bind G F hlu hNull₀ L hd R hNull hPaths hVector V hy hyD s t A hA

end Kernel
end InterlacingDiffusions.Stochastic.PhysicalReflectedLowerRow
