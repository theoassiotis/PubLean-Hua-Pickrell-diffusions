module

public import InterlacingDiffusions.Analysis.C12IntegralOn
public import InterlacingDiffusions.Analysis.C12JointScalarJets

/-! Local gluing and compact integration of joint scalar backward jets. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Function MeasureTheory
open scoped Topology

namespace InterlacingDiffusions.Analysis.C12JointFamilyOn

variable {Z W : Type*} [TopologicalSpace Z] [MetricSpace W] [CompactSpace W]
  [MeasurableSpace W] [BorelSpace W]
  {D : Set (ℝ × ℝ)} {F : (Z × W) → ℝ → ℝ → ℝ}

/-- Integrating a compact terminal coordinate preserves joint continuity
in the remaining terminal parameter as well as all actual source jets. -/
def compactTerminalIntegral (μ : Measure W) [IsFiniteMeasure μ]
    (K : C12JointFamilyOn D F) (hD : IsOpen D) :
    C12JointFamilyOn D (fun z t x => ∫ w, F (z,w) t x ∂μ) := by
  let e (q : ((ℝ × ℝ) × Z) × W) : (ℝ × ℝ) × (Z × W) := (q.1.1,(q.1.2,q.2))
  have he : Continuous e := continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  have hm : MapsTo e ((D ×ˢ (univ : Set Z)) ×ˢ (univ : Set W)) (D ×ˢ univ) :=
    fun _ h => ⟨h.1.1,mem_univ _⟩
  let Kz (z : Z) : C12JointFamilyOn D (fun w : W => F (z,w)) :=
    K.comp_terminal (fun w => (z,w)) (continuous_const.prodMk continuous_id)
  let L (z : Z) := C12JetsOn.integral μ (Kz z).jets hD
    (Kz z).value (Kz z).time (Kz z).space (Kz z).hessian
  exact {
    jets := L
    value := continuousOn_integral_of_compact_support isCompact_univ
      (K.value.comp he.continuousOn hm) (by simp)
    time := continuousOn_integral_of_compact_support isCompact_univ
      (K.time.comp he.continuousOn hm) (by simp)
    space := continuousOn_integral_of_compact_support isCompact_univ
      (K.space.comp he.continuousOn hm) (by simp)
    hessian := continuousOn_integral_of_compact_support isCompact_univ
      (K.hessian.comp he.continuousOn hm) (by simp) }

/-- Scalar first derivatives commute with the compact terminal integral. -/
theorem compactTerminalIntegral_space (μ : Measure W) [IsFiniteMeasure μ]
    (K : C12JointFamilyOn D F) (hD : IsOpen D) (z : Z) {t x : ℝ} (hp : (t,x) ∈ D) :
    ((K.compactTerminalIntegral μ hD).jets z).space t x 1 =
      ∫ w, (K.jets (z,w)).space t x 1 ∂μ := by
  let Kz := K.comp_terminal (fun w : W => (z,w)) (continuous_const.prodMk continuous_id)
  have hi := CompactParametricIntegral.integrable_slice μ
    (f := fun p w => (K.jets (z,w)).space p.1 p.2) Kz.space hp
  change (∫ w, (K.jets (z,w)).space t x ∂μ) 1 = _
  exact ContinuousLinearMap.integral_apply hi 1

/-- Both scalar Hessian evaluations commute with compact integration. -/
theorem compactTerminalIntegral_hessian (μ : Measure W) [IsFiniteMeasure μ]
    (K : C12JointFamilyOn D F) (hD : IsOpen D) (z : Z) {t x : ℝ} (hp : (t,x) ∈ D) :
    ((K.compactTerminalIntegral μ hD).jets z).hessian t x 1 1 =
      ∫ w, (K.jets (z,w)).hessian t x 1 1 ∂μ := by
  let Kz := K.comp_terminal (fun w : W => (z,w)) (continuous_const.prodMk continuous_id)
  have hi := CompactParametricIntegral.integrable_slice μ
    (f := fun p w => (K.jets (z,w)).hessian p.1 p.2) Kz.hessian hp
  change (∫ w, (K.jets (z,w)).hessian t x ∂μ) 1 1 = _
  rw [ContinuousLinearMap.integral_apply hi 1,
    ContinuousLinearMap.integral_apply (hi.apply_continuousLinearMap 1) 1]

/-- A common scalar backward equation is preserved by compact integration. -/
theorem compactTerminalIntegral_backward (μ : Measure W) [IsFiniteMeasure μ]
    (K : C12JointFamilyOn D F) (hD : IsOpen D) (z : Z) {t x : ℝ} (hp : (t,x) ∈ D)
    (a b : ℝ)
    (hPDE : ∀ w, (K.jets (z,w)).time t x =
      a * (K.jets (z,w)).hessian t x 1 1 + b * (K.jets (z,w)).space t x 1) :
    ((K.compactTerminalIntegral μ hD).jets z).time t x =
      a * ((K.compactTerminalIntegral μ hD).jets z).hessian t x 1 1 +
      b * ((K.compactTerminalIntegral μ hD).jets z).space t x 1 := by
  let Kz := K.comp_terminal (fun w : W => (z,w)) (continuous_const.prodMk continuous_id)
  have hi := CompactParametricIntegral.integrable_slice μ
    (f := fun p w => (K.jets (z,w)).space p.1 p.2) Kz.space hp
  have hj := CompactParametricIntegral.integrable_slice μ
    (f := fun p w => (K.jets (z,w)).hessian p.1 p.2) Kz.hessian hp
  rw [compactTerminalIntegral_space μ K hD z hp,compactTerminalIntegral_hessian μ K hD z hp,
    ← integral_const_mul,← integral_const_mul,
    ← integral_add (((hj.apply_continuousLinearMap 1).apply_continuousLinearMap 1).const_mul a)
      ((hi.apply_continuousLinearMap 1).const_mul b)]
  change (∫ w, (K.jets (z,w)).time t x ∂μ) = _
  exact integral_congr_ae (ae_of_all _ hPDE)

/-- A zero scalar first jet survives compact integration. -/
theorem compactTerminalIntegral_space_zero (μ : Measure W) [IsFiniteMeasure μ]
    (K : C12JointFamilyOn D F) (hD : IsOpen D) (z : Z) {t x : ℝ} (hp : (t,x) ∈ D)
    (hZero : ∀ w, (K.jets (z,w)).space t x 1 = 0) :
    ((K.compactTerminalIntegral μ hD).jets z).space t x 1 = 0 := by
  rw [compactTerminalIntegral_space μ K hD z hp]
  simp only [hZero,integral_zero]

variable {H : Z → ℝ → ℝ → ℝ}

/-- An affine source-time change preserves all joint jets. -/
def timeAffine (K : C12JointFamilyOn D H) (α β : ℝ) :
    C12JointFamilyOn ((fun p : ℝ × ℝ => (α*p.1+β,p.2)) ⁻¹' D)
      (fun z t x => H z (α*t+β) x) := by
  let e (q : (ℝ × ℝ) × Z) : (ℝ × ℝ) × Z := ((α*q.1.1+β,q.1.2),q.2)
  have he : Continuous e :=
    (((continuous_const.mul continuous_fst.fst).add continuous_const).prodMk continuous_fst.snd).prodMk continuous_snd
  have hm : MapsTo e (((fun p : ℝ × ℝ => (α*p.1+β,p.2)) ⁻¹' D) ×ˢ univ) (D ×ˢ univ) := fun _ h => h
  exact {
    jets := fun z => (K.jets z).comp_time_affine α β
    value := K.value.comp he.continuousOn hm
    time := continuousOn_const.mul (K.time.comp he.continuousOn hm)
    space := K.space.comp he.continuousOn hm
    hessian := K.hessian.comp he.continuousOn hm }

/-- Actual canonical derivatives glue local joint families on any open
source domain. Local charts are uniform in the terminal parameter. -/
def of_localFamilies (_hD : IsOpen D)
    (h : ∀ p ∈ D, ∃ V : Set (ℝ × ℝ), IsOpen V ∧ p ∈ V ∧
      V ⊆ D ∧ Nonempty (C12JointFamilyOn V H)) : C12JointFamilyOn D H := by
  let vt (z : Z) (t x : ℝ) := deriv (fun s => H z s x) t
  let vx (z : Z) (t x : ℝ) := fderiv ℝ (H z t) x
  let vxx (z : Z) (t x : ℝ) := fderiv ℝ (vx z t) x
  have hT {V : Set (ℝ × ℝ)} (K : C12JointFamilyOn V H) (z : Z) {q : ℝ × ℝ} (hq : q ∈ V) :
      (K.jets z).time q.1 q.2 = vt z q.1 q.2 := (K.jets z).time_eq_deriv hq
  have hX {V : Set (ℝ × ℝ)} (K : C12JointFamilyOn V H) (z : Z) {q : ℝ × ℝ} (hq : q ∈ V) :
      (K.jets z).space q.1 q.2 = vx z q.1 q.2 := (K.jets z).space_eq_fderiv hq
  have hXX {V : Set (ℝ × ℝ)} (K : C12JointFamilyOn V H) (hV : IsOpen V) (z : Z)
      {q : ℝ × ℝ} (hq : q ∈ V) :
      (K.jets z).hessian q.1 q.2 = vxx z q.1 q.2 := (K.jets z).hessian_eq_fderiv hV hq
  have ht : ContinuousOn (fun q : (ℝ × ℝ) × Z => vt q.2 q.1.1 q.1.2) (D ×ˢ univ) := by
    intro q hq
    obtain ⟨V,hV,hqV,_,⟨K⟩⟩ := h q.1 hq.1
    have hn : V ×ˢ (univ : Set Z) ∈ 𝓝 q := (hV.prod isOpen_univ).mem_nhds ⟨hqV,mem_univ _⟩
    exact (((K.time q ⟨hqV,mem_univ _⟩).continuousAt hn).congr_of_eventuallyEq
      ((show ∀ᶠ p in 𝓝 q, p ∈ V ×ˢ (univ : Set Z) from hn).mono fun p hp => (hT K p.2 hp.1).symm)).continuousWithinAt
  have hx : ContinuousOn (fun q : (ℝ × ℝ) × Z => vx q.2 q.1.1 q.1.2) (D ×ˢ univ) := by
    intro q hq
    obtain ⟨V,hV,hqV,_,⟨K⟩⟩ := h q.1 hq.1
    have hn : V ×ˢ (univ : Set Z) ∈ 𝓝 q := (hV.prod isOpen_univ).mem_nhds ⟨hqV,mem_univ _⟩
    exact (((K.space q ⟨hqV,mem_univ _⟩).continuousAt hn).congr_of_eventuallyEq
      ((show ∀ᶠ p in 𝓝 q, p ∈ V ×ˢ (univ : Set Z) from hn).mono fun p hp => (hX K p.2 hp.1).symm)).continuousWithinAt
  have hxx : ContinuousOn (fun q : (ℝ × ℝ) × Z => vxx q.2 q.1.1 q.1.2) (D ×ˢ univ) := by
    intro q hq
    obtain ⟨V,hV,hqV,_,⟨K⟩⟩ := h q.1 hq.1
    have hn : V ×ˢ (univ : Set Z) ∈ 𝓝 q := (hV.prod isOpen_univ).mem_nhds ⟨hqV,mem_univ _⟩
    exact (((K.hessian q ⟨hqV,mem_univ _⟩).continuousAt hn).congr_of_eventuallyEq
      ((show ∀ᶠ p in 𝓝 q, p ∈ V ×ˢ (univ : Set Z) from hn).mono fun p hp => (hXX K hV p.2 hp.1).symm)).continuousWithinAt
  refine {
    jets := fun z => {
      time := vt z
      space := vx z
      hessian := vxx z
      continuous_value := ?_
      continuous_time := ?_
      continuous_space := ?_
      continuous_hessian := ?_
      hasDerivAt_time := ?_
      hasFDerivAt_space := ?_
      hasFDerivAt_hessian := ?_ }
    value := ?_
    time := ht
    space := hx
    hessian := hxx }
  · intro q hq
    obtain ⟨V,hV,hqV,_,⟨K⟩⟩ := h q hq
    exact ((K.jets z).continuous_value q hqV).continuousAt (hV.mem_nhds hqV) |>.continuousWithinAt
  · exact ht.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hq => ⟨hq,mem_univ _⟩)
  · exact hx.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hq => ⟨hq,mem_univ _⟩)
  · exact hxx.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hq => ⟨hq,mem_univ _⟩)
  · intro t x hq
    obtain ⟨V,_,hqV,_,⟨K⟩⟩ := h (t,x) hq
    exact ((K.jets z).hasDerivAt_time t x hqV).congr_deriv (hT K z hqV)
  · intro t x hq
    obtain ⟨V,_,hqV,_,⟨K⟩⟩ := h (t,x) hq
    rw [← hX K z hqV]
    exact (K.jets z).hasFDerivAt_space t x hqV
  · intro t x hq
    obtain ⟨V,hV,hqV,_,⟨K⟩⟩ := h (t,x) hq
    rw [← hXX K hV z hqV]
    apply ((K.jets z).hasFDerivAt_hessian t x hqV).congr_of_eventuallyEq
    have hn : ∀ᶠ y in 𝓝 x, (t,y) ∈ V :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hV.mem_nhds hqV)
    exact hn.mono fun y hy => (hX K z hy).symm
  · intro q hq
    obtain ⟨V,hV,hqV,_,⟨K⟩⟩ := h q.1 hq.1
    exact (K.value q ⟨hqV,mem_univ _⟩).continuousAt
      ((hV.prod isOpen_univ).mem_nhds ⟨hqV,mem_univ _⟩) |>.continuousWithinAt

end InterlacingDiffusions.Analysis.C12JointFamilyOn
