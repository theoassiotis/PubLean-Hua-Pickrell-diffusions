module

public import InterlacingDiffusions.Analysis.TwoWallLeftSlopeJets
public import InterlacingDiffusions.Stochastic.C12RegularBlockRowFamily
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedCDFDualDerivative
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.TwoRegularMixedCDFJointTime

/-! Closed physical CDF and B jets for a regular absorbing left
endpoint and regular reflecting right endpoint. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
open ScalarStartLaw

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

local notation "mid" => (l+u)/2
local notation "I" => Ioo l u
local notation "J" => Icc l u
local notation "Pos" => Ioi (0 : ℝ)
local notation "O" => Ioo (2*l-u) (2*u-l)
local notation "Q" => X.actualFiniteMixedFullCDF hNull R Dᵤ L hb hρ hNoise
local notation "pY" => Y.actualFiniteMixedDensity Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "dY" => Y.actualFiniteMixedRelativeDensity Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
local notation "mY" => scalarSpeedDensity a A.dualDrift mid 1
local notation "s'" => scalarScaleDensity a b mid 1

include F Dₗ hlu X₀ in
/-- The actual full mixed CDF has an open continuation through both
physical endpoints, with the original primal generator on the
closed interval and its true left slope. -/
theorem exists_actualFiniteMixedFullCDF_closed_backward_jets :
    ∃ V : I → ℝ → ℝ → ℝ,
      (∀ y t, 0 < t → EqOn (V y t) (fun x => Q t.toNNReal x y) J) ∧
      ∃ K : C12JointFamilyOn (Pos ×ˢ O) V,
        (∀ y t, 0 < t → ∀ x ∈ J, (K.jets y).time t x =
          a x * (K.jets y).hessian t x 1 1 + b x * (K.jets y).space t x 1) ∧
        (∀ y t, 0 < t → V y t l = 1 ∧ (K.jets y).time t l = 0 ∧
          (K.jets y).space t l 1 = -pY t.toNNReal y.val l) ∧
        (∀ y t, 0 < t → (K.jets y).space t u 1 = 0) := by
  let v (y : I) (t x : ℝ) := Q t.toNNReal x y
  let vt (y : I) (t x : ℝ) := deriv (fun s : ℝ => v y s x) t
  let vx (y : I) (t x : ℝ) := -pY t.toNNReal y.val x
  let vxx (y : I) (t x : ℝ) := (vt y t x-b x * vx y t x)/a x
  let βt (y : I) (t : ℝ) := -mY l * deriv (fun s : ℝ => dY s.toNNReal y.val l) t
  let Dom := (Pos ×ˢ J) ×ˢ (univ : Set I)
  let U := Pos ×ˢ (J ×ˢ J)
  have hlJ : l ∈ J := ⟨le_rfl,hlu.le⟩
  have huJ : u ∈ J := ⟨hlu.le,le_rfl⟩
  have hcJ : mid ∈ J := ⟨by linarith,by linarith⟩
  have hBig : J ⊆ Ioo (l-1) (u+1) := fun _ hz => ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hA : ContinuousOn a J :=
    (A.regular.diffusion.continuousOn.mono (subset_univ J)).congr (fun _ hz => (A.diffusion_eq hz).symm)
  have hB : ContinuousOn b J :=
    (A.regular.drift.mono (subset_univ J)).congr (fun _ hz => (A.drift_eq hz).symm)
  have hPos (x : ℝ) (hx : x ∈ J) : a x ≠ 0 := by
    rw [← A.diffusion_eq hx]
    exact (A.regular.positive x (mem_univ _)).ne'
  have hm : ContinuousOn mY J := by
    let A' := A.swap Dₗ Dᵤ hlu
    refine ((A'.regular.speedDensity_continuousOn (mem_univ mid) one_pos).mono (subset_univ J)).congr ?_
    intro z hz
    simp only [scalarSpeedDensity,A'.diffusion_eq hz,A'.scaleDensity_eq hcJ hz]
  obtain ⟨hV,hVT⟩ := X.actualFiniteMixedFullCDF_value_time_continuousOn
    X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise
  let e (z : (ℝ × ℝ) × I) : ℝ × ℝ × ℝ := (z.1.1,z.2.val,z.1.2)
  have he : Continuous e := continuous_fst.fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst.snd)
  have heM : MapsTo e Dom U := fun z hz => ⟨hz.1.1,Ioo_subset_Icc_self z.2.property,hz.1.2⟩
  have hD := Y.actualFiniteMixedRelativeDensity_value_timeJets_continuousOn
    Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise
  have hVS : ContinuousOn (fun z : (ℝ × ℝ) × I => vx z.2 z.1.1 z.1.2) Dom :=
    ((hm.neg.comp continuous_fst.snd.continuousOn (fun _ hz => hz.1.2)).mul
      (hD.1.comp he.continuousOn heM)).congr (fun z _ => by
        change -(mY z.1.2 * dY z.1.1.toNNReal z.2.val z.1.2) =
          -mY z.1.2 * dY z.1.1.toNNReal z.2.val z.1.2
        ring)
  have hB₀ : ContinuousOn (fun z : (ℝ × ℝ) × I => b z.1.2) Dom :=
    hB.comp continuous_fst.snd.continuousOn (fun _ hz => hz.1.2)
  have hA₀ : ContinuousOn (fun z : (ℝ × ℝ) × I => a z.1.2) Dom :=
    hA.comp continuous_fst.snd.continuousOn (fun _ hz => hz.1.2)
  have hVSS : ContinuousOn (fun z : (ℝ × ℝ) × I => vxx z.2 z.1.1 z.1.2) Dom :=
    ((hVT.sub (hB₀.mul hVS)).div hA₀ (fun z hz => hPos z.1.2 hz.1.2)).congr (fun _ _ => rfl)
  let f (z : ℝ × I) : ℝ × ℝ × ℝ := (z.1,z.2.val,l)
  have hf : Continuous f := continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const)
  have hfM : MapsTo f (Pos ×ˢ univ) U := fun z hz => ⟨hz.1,Ioo_subset_Icc_self z.2.property,hlJ⟩
  have hβt : ContinuousOn (fun z : ℝ × I => βt z.2 z.1) (Pos ×ˢ univ) :=
    (continuousOn_const.mul (hD.2.1.comp hf.continuousOn hfM)).congr (fun _ _ => rfl)
  have hT (y : I) (t : ℝ) (ht : t ∈ Pos) (x : ℝ) (hx : x ∈ J) :
      HasDerivAt (fun s => v y s x) (vt y t x) t := by
    obtain ⟨w,_,_,_,_,h⟩ := X.actualFiniteMixedFullCDF_exists_neumann X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise ht y
    exact (h x hx).differentiableAt.hasDerivAt
  have hX (y : I) (t : ℝ) (ht : t ∈ Pos) (x : ℝ) (hx : x ∈ J) :
      HasDerivWithinAt (v y t) (vx y t x) J x :=
    F.actualMixedFullCDF_start_hasDerivWithinAt_closed X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise
      X₀ (Real.toNNReal_pos.mpr ht) hx y
  have hXX (y : I) (t : ℝ) (ht : t ∈ Pos) (x : ℝ) (hx : x ∈ J) :
      HasDerivWithinAt (vx y t) (vxx y t x) J x := by
    obtain ⟨w,hw,hMatch,_,_,hBack⟩ :=
      X.actualFiniteMixedFullCDF_exists_neumann X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise ht y
    have hxEq (z : ℝ) (hz : z ∈ J) : vx y t z = deriv w z := by
      have h := (hw.contDiffAt (isOpen_Ioo.mem_nhds (hBig hz))).differentiableAt (by norm_num)
      have hEq := h.hasDerivAt.hasDerivWithinAt.congr_of_mem hMatch hz
      have hUk := uniqueDiffOn_Icc hlu z hz
      exact ((hX y t ht z hz).derivWithin hUk).symm.trans (hEq.derivWithin hUk)
    have hw₁ : ContDiffOn ℝ 1 (deriv w) (Ioo (l-1) (u+1)) :=
      hw.deriv_of_isOpen isOpen_Ioo (by norm_num)
    have hD₂ := ((hw₁.contDiffAt (isOpen_Ioo.mem_nhds (hBig hx))).differentiableAt one_ne_zero).hasDerivAt
    have hh := hD₂.hasDerivWithinAt.congr_of_mem hxEq hx
    have htEq : vt y t x = scalarDiffusionGenerator a b w x := (hBack x hx).deriv
    apply hh.congr_deriv
    rw [show vxx y t x = (vt y t x-b x*vx y t x)/a x from rfl,htEq,hxEq x hx,scalarDiffusionGenerator]
    field_simp [hPos x hx]
    ring
  have hSlope (y : I) (t : ℝ) (ht : t ∈ Pos) :
      HasDerivAt (fun s => vx y s l) (βt y t) t := by
    have hh := ((Y.actualFiniteMixedRelativeDensity_differentiableAt_time
      Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise ht y.val l).hasDerivAt.const_mul (-mY l))
    apply hh.congr_of_eventuallyEq
    exact Eventually.of_forall fun s => by unfold vx OneWallLifetimeKernelFamily.actualFiniteMixedDensity; ring
  have hUp (y : I) (t : ℝ) (ht : t ∈ Pos) : vx y t u = 0 := by
    obtain ⟨w,_,hw,hNeu,_,_⟩ := X.actualFiniteMixedFullCDF_exists_neumann X₀ rfl hlu hNull R Dᵤ L hb hρ hNoise ht y
    have hNeu' : HasDerivWithinAt (v y t) 0 J u := hNeu.hasDerivWithinAt.congr_of_mem hw huJ
    have hUk := uniqueDiffOn_Icc hlu u huJ
    exact ((hX y t ht u huJ).derivWithin hUk).symm.trans (hNeu'.derivWithin hUk)
  let V (y : I) (t x : ℝ) := twoWallLeftSlopeContinuation l u (v y) (fun s => vx y s l) t x
  have hEq (y : I) (t : ℝ) (_ : 0 < t) : EqOn (V y t) (v y t) J :=
    fun _ hx => twoWallLeftSlopeContinuation_eq_of_mem _ _ hx
  obtain ⟨K⟩ : Nonempty (C12JointFamilyOn (Pos ×ˢ O) V) :=
    exists_twoWallLeftSlopeContinuation_jointJets isOpen_Ioi hlu v vt vx vxx βt
      hV hVT hVS hVSS hβt hT hX hXX hSlope hUp
  have hJO : J ⊆ O := fun _ hz => ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hRead (y : I) (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ J) :=
    (K.jets y).scalar_closed_readout_of_eq hlu hJO (hEq y) isOpen_Ioi (hT y) (hX y) (hXX y) ht hx
  have hAbs (y : I) (s : ℝ) : v y s l = 1 :=
    X.actualFiniteMixedFullCDF_absorbing rfl hlu hNull R Dᵤ L hb hρ hNoise s.toNNReal y
  refine ⟨V,hEq,K,?_,?_,?_⟩
  · intro y t ht x hx
    obtain ⟨h1,h2,h3⟩ := hRead y t ht x hx
    rw [h1,h2,h3,show vxx y t x = (vt y t x-b x*vx y t x)/a x from rfl]
    field_simp [hPos x hx]
    ring
  · intro y t ht
    obtain ⟨h1,h2,_⟩ := hRead y t ht l hlJ
    refine ⟨(hEq y t ht hlJ).trans (hAbs y t),?_,h2⟩
    have hZero : HasDerivAt (fun s => v y s l) 0 t :=
      (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall (hAbs y))
    exact h1.trans ((hT y t ht l hlJ).unique hZero)
  · intro y t ht
    exact (hRead y t ht u huJ).2.1.trans (hUp y t ht)


/-- The actual mixed dual Lebesgue density is symmetric against the
primal scale weight through the closed interval. The unit dual
midpoint normalization cancels from the comparison. -/
theorem actualMixedDualDensity_sourceScale_symmetry
    (t : ℝ≥0) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    s' y * pY t y x = s' x * pY t x y := by
  let A' := A.swap Dₗ Dᵤ hlu
  have hcJ : mid ∈ J := ⟨by linarith,by linarith⟩
  have hac : A.diffusion mid ≠ 0 := (A.regular.positive mid (mem_univ _)).ne'
  have hM (z : ℝ) (hz : z ∈ J) : mY z = s' z / A.diffusion mid := by
    have h₁ : mY z = scalarSpeedDensity A.diffusion A.dualDrift mid 1 z := by
      change mY z = scalarSpeedDensity A'.diffusion A'.drift mid 1 z
      simp only [scalarSpeedDensity,A'.diffusion_eq hz,A'.scaleDensity_eq hcJ hz]
    have h₂ := A.regular.dual_speedDensity (mem_univ mid) (mem_univ z) (show (0 : ℝ) < 1 by norm_num)
    change scalarSpeedDensity A.diffusion A.dualDrift mid (1/(A.diffusion mid * 1)) z =
      scalarScaleDensity A.diffusion A.drift mid 1 z at h₂
    rw [A.scaleDensity_eq hcJ hz 1] at h₂
    rw [h₁,← h₂]
    unfold scalarSpeedDensity scalarScaleDensity
    field_simp [hac,(A.regular.positive z (mem_univ _)).ne',Real.exp_ne_zero]
  let ν := scalarSpeedMeasure a A.dualDrift I mid 1
  let _ : IsFiniteMeasure ν := ScalarTwoRegularSiegmundFamily.twoRegular_speed_measure_isFinite hlu A'
  let C := (Y.exists_mixedKernelSpeedEnvelope Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise).choose
  let hC := (Y.exists_mixedKernelSpeedEnvelope Y₀ rfl hlu hNull RY DY LY hbY hρ hNoise).choose_spec
  let q := Y.dominatedRieszRow RY DY hNull LY hbY hρ hNoise C hC
  have hSym : dY t y x = dY t x y := halfTimeRieszDensity_symm ν (q (t/2)) y x
  change s' y * (mY x * dY t y x) = s' x * (mY y * dY t x y)
  rw [hM x hx,hM y hy,hSym]
  ring

include F Dₗ hlu X₀ in
/-- The actual weighted B entry, with its fixed rank subtraction, has
the primal backward equation on the closed chart. -/
theorem exists_actualFiniteMixedBEntry_closed_backward_jets (shift : ℝ) :
    ∃ V : I → ℝ → ℝ → ℝ,
      (∀ y t, 0 < t → EqOn (V y t)
        (fun x => s' y.val * (Q t.toNNReal x y-shift)) J) ∧
      ∃ K : C12JointFamilyOn (Pos ×ˢ O) V,
        (∀ y t, 0 < t → ∀ x ∈ J, (K.jets y).time t x =
          a x * (K.jets y).hessian t x 1 1 + b x * (K.jets y).space t x 1) ∧
        (∀ y t, 0 < t → V y t l = s' y.val*(1-shift) ∧ (K.jets y).time t l = 0 ∧
          (K.jets y).space t l 1 = -(s' l)*pY t.toNNReal l y.val) ∧
        (∀ y t, 0 < t → (K.jets y).space t u 1 = 0) := by
  obtain ⟨U,hU,J₀,hBack,hL,hR⟩ := F.exists_actualFiniteMixedFullCDF_closed_backward_jets
    X Y hlu Dₗ Dᵤ Y₀ hNull R RY DY L hb LY hbY hρ hNoise X₀
  let V (y : I) (t x : ℝ) := s' y.val * (U y t x-shift)
  have hc : mid ∈ I := ⟨by linarith,by linarith⟩
  have hm : Continuous (fun y : I => s' y.val) :=
    (R.scaleDensity_continuousOn hc 1).comp_continuous continuous_subtype_val (fun y => y.property)
  let K := J₀.scalarAffine_terminal (fun y => s' y.val) hm shift
  refine ⟨V,?_,K,?_,?_,?_⟩
  · intro y t ht x hx
    unfold V
    rw [hU y t ht hx]
  · intro y t ht x hx
    simp only [K,C12JointFamilyOn.scalarAffine_terminal,C12JetsOn.scalarAffine,
      _root_.smul_apply,smul_eq_mul]
    rw [hBack y t ht x hx]
    ring
  · intro y t ht
    obtain ⟨hVal,hT,hX⟩ := hL y t ht
    have hSym := actualMixedDualDensity_sourceScale_symmetry Y hlu Dₗ Dᵤ Y₀ hNull RY DY LY hbY hρ hNoise
      t.toNNReal (show l ∈ J from ⟨le_rfl,hlu.le⟩) (Ioo_subset_Icc_self y.property)
    simp only [V,K,C12JointFamilyOn.scalarAffine_terminal,C12JetsOn.scalarAffine,
      _root_.smul_apply,smul_eq_mul,hVal,hT,hX,mul_zero,mul_neg,neg_mul,hSym,and_self]
  · intro y t ht
    simp only [K,C12JointFamilyOn.scalarAffine_terminal,C12JetsOn.scalarAffine,
      _root_.smul_apply,smul_eq_mul,hR y t ht,mul_zero]

end InterlacingDiffusions.Stochastic.ScalarTwoRegularMixedSiegmundFamily
