module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.EqualRegularLeftProductTests
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LeftReflectingUpperTail
public import InterlacingDiffusions.Analysis.BlockCollisionRowBound
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallRegularBlockCutoffEstimate

/-! The collision and right-endpoint limits for the actual absorbing-left
equal-size product tests at positive remaining time. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1900000

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology BigOperators
open InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ (s t : ℝ≥0), s ≤ t →
    Indep (MeasurableSpace.comap (fun sample => B t sample-B s sample) inferInstance) (ℱ s) P}
  {a b d : ℝ → ℝ} {I : Set ℝ} {c wall : ℝ} {E : ScalarInteriorExhaustion I c}
  {W : ScalarOneWallExhaustion I true wall}
  (X : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (Y : OneWallLifetimeKernelFamily a d W hB ℱ hBa hind)
  (G : LifetimeScalarKernelFamily a (fun z => deriv a z-d z) E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (R' : ScalarDiffusionRegularOn a d I)
  (D : ScalarRegularEndpointLimits a b I wall)
  (D' : ScalarRegularEndpointLimits a d I wall)
  (hd : EqOn d (fun z => deriv a z-b z) I)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
  (L : ℝ≥0) (hbd : LipschitzOnWith L d I) {ρ : ℝ → ℝ} (hρ : YWModulusData ρ)
  (hNoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x)-Real.sqrt (a y))^2 ≤ ρ |x-y|)
  (q₀ u v : I) (huv : u.val < v.val)
  (hEnd : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
    scalarFellerUpperN a b I c k q₀.val = ⊤)

local notation "mhat" => scalarScaleDensity a b c k
local notation "kd" => 1/(a c*k)
local notation "hkd" => one_div_pos.mpr (mul_pos (R.positive c hc) hk)
local notation "p" => actualLifetimeRegularDensity X R hNull hc hk
local notation "pd" => Y.averagedDensity G hNull R' D' L hbd hρ hNoise hc hkd

local notation "C₀" => absorbingLeftBlockC Y G R R' D' hNull hc hk L hbd hρ hNoise u v
local notation "D₀" => fun (t x z : ℝ) => pd t.toNNReal u v x z
local notation "P₀" => fun (t x z : ℝ) => p t.toNNReal x z
local notation "F₀" => absorbingLeftBlockCDF (wall := wall) X
local notation "Q₀" => absorbingLeftProductBlockTest X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

variable {nx ny : ℕ}
local notation "ι" => Fin nx ⊕ Fin ny

local notation "entry" => absorbingLeftBlockEntry X Y G R R' D' hNull hc hk L hbd hρ hNoise u v

include D hd q₀ huv hEnd in
/-- A tested scalar entry is jointly continuous in time and the closed
start chart. The terminal interval remains compact and interior. -/
theorem absorbingLeftBlock_testedEntry_continuousOn_chart
    {l r : ℝ} (hJ : Icc l r ⊆ I) (rank : Matrix (Fin nx) (Fin ny) ℝ) (i j : ι)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc l r)) (n : ℕ) :
    ContinuousOn (fun q : ℝ × ℝ => ∫ z in Icc l r, f z * entry rank i j q.1 q.2 z)
      (Ioi (0 : ℝ) ×ˢ Icc wall (W.cutoff n)) := by
  obtain ⟨O,hO,hChart,K,hK,J,_⟩ :=
    exists_absorbingLeftBlock_joint_row_jets X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
      q₀ u v huv hEnd rank n
  let H := Icc l r
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp isCompact_Icc
  let ν : Measure H := volume.comap Subtype.val
  let _ : IsFiniteMeasure ν := isFiniteMeasure_compactSubtype volume isCompact_Icc
  let zI (z : H) : I := ⟨z.val,hJ z.property⟩
  have hzI : Continuous zI := continuous_subtype_val.subtype_mk _
  let S := Ioi (0 : ℝ) ×ˢ Icc wall (W.cutoff n)
  let g (q : ℝ × ℝ) (z : H) := f z.val * K (fun _ => zI z) i q.1 q.2 j
  have hval : ContinuousOn (fun q : (ℝ × ℝ) × H => K (fun _ => zI q.2) i q.1.1 q.1.2 j)
      (S ×ˢ univ) := by
    let e (q : (ℝ × ℝ) × H) : (ℝ × ℝ) × (ι → I) := (q.1,fun _ => zI q.2)
    have he : Continuous e := continuous_fst.prodMk (continuous_pi fun _ => hzI.comp continuous_snd)
    exact (J i j).value.comp he.continuousOn (fun q hq => ⟨⟨hq.1.1,hChart hq.1.2⟩,mem_univ _⟩)
  have hfH : Continuous (fun z : H => f z.val) := continuousOn_iff_continuous_domRestrict.mp hf
  have hCont : ContinuousOn (Function.uncurry g) (S ×ˢ univ) :=
    (hfH.comp continuous_snd).continuousOn.mul hval
  refine (CompactParametricIntegral.continuousOn_integral ν hCont).congr (fun q hq => ?_)
  rw [← integral_subtype_comap measurableSet_Icc]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    apply congrArg (f z.val * ·)
    exact (hK (fun _ => zI z) i j _ _ hq.1 hq.2).symm

include X D hd q₀ huv in
/-- Both tested lower entries vanish uniformly at the physical right
no-entrance endpoint. The hypothesis is the source nonarrival of X at
the right, equivalently the upper no-entrance test of the reflecting dual. -/
theorem eventually_absorbingLeft_C_D_tested_norm_lt_physUpper
    (U : LifetimeScalarKernelFamily a d E hB ℱ hBa hind)
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    {l r : ℝ} (hlr : l ≤ r) (hJ : Icc l r ⊆ I)
    (f f' : ℝ → ℝ) (hf : ContinuousOn f (Icc l r))
    (hfD : ∀ z ∈ Icc l r, HasDerivAt f (f' z) z)
    (hf' : ContinuousOn f' (Icc l r)) (hl : f l = 0) (hr : f r = 0)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : I in scalarEndpointStartFilter I (scalarAbsorbingUpper I),
      ∀ t > (0 : ℝ), t ≤ (T : ℝ) →
        ‖∫ z in Icc l r, f z * C₀ t x.val z‖ < ε ∧
        ‖∫ z in Icc l r, f z * D₀ t x.val z‖ < ε := by
  have hFeller := R'.fellerTests_eq_of_eqOn_drift hd (k := kd) hc q₀.property
  have hN := hFeller.2.2.2.trans ((R.dual_fellerUpperN_eq_upperSigma hc hk q₀.property).trans hSigma)
  have hEnd' : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
      scalarFellerUpperN a b I c k q₀.val = ⊤ := Or.inl hSigma
  have hm : ContinuousOn mhat (Icc l r) := (R.scaleDensity_continuousOn hc k).mono hJ
  have hg : ContinuousOn (fun z => f' z/mhat z) (Icc l r) :=
    hf'.div hm (fun z _ => (scalarScaleDensity_pos a b c hk z).ne')
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let M := max (max A B) 0 + 1
  have hM : 0 < M := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  let δ := ε/M
  have hδ : 0 < δ := div_pos hε hM
  have hBound := Y.eventually_leftReflecting_kernel_compact_lt_of_upperN U R' D' hNull L hbd hρ hNoise
    hc hkd q₀ hN isCompact_Icc hJ T (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  filter_upwards [hBound] with x hx t ht hT
  have ht' := Real.toNNReal_mono hT
  rw [Real.toNNReal_coe] at ht'
  have hs : (∫ z in Icc l r, |D₀ t x.val z|) < δ := by
    rw [(absorbingLeftBlockD_absMass_eq Y G R R' D' hd hNull hc hk L hbd hρ hNoise
      q₀ u v huv hEnd' hJ ht (mem_insert_of_mem wall x.property)).2,measureReal_def]
    have h := hx t.toNNReal ht'
    exact (ENNReal.toReal_lt_toReal (h.trans ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top).mpr h |>.trans_eq
      (ENNReal.toReal_ofReal hδ.le)
  have hi := (absorbingLeftBlockD_absMass_eq Y G R R' D' hd hNull hc hk L hbd hρ hNoise
    q₀ u v huv hEnd' hJ ht (mem_insert_of_mem wall x.property)).1
  have hA' (z : ℝ) (hz : z ∈ Icc l r) : ‖f z‖ ≤ M :=
    ((hA z hz).trans (le_max_left _ _)).trans ((le_max_left _ _).trans (lt_add_one _).le)
  have hB' (z : ℝ) (hz : z ∈ Icc l r) : ‖f' z / mhat z‖ ≤ M :=
    ((hB z hz).trans (le_max_right _ _)).trans ((le_max_left _ _).trans (lt_add_one _).le)
  have hsmall : M * (∫ z in Icc l r, |D₀ t x.val z|) < ε := calc
    _ < M * δ := mul_lt_mul_of_pos_left hs hM
    _ = ε := by dsimp [δ]; field_simp
  refine ⟨?_,(norm_setIntegral_mul_le_mul_absMass f (D₀ t x.val) hA' hi).trans_lt hsmall⟩
  rw [absorbingLeftBlockC_setIntegral_eq X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
    q₀ u v huv hEnd' hlr hJ ht (mem_insert_of_mem wall x.property) f f' hfD hf' hl hr,norm_neg]
  exact (norm_setIntegral_mul_le_mul_absMass _ (D₀ t x.val) hB' hi).trans_lt hsmall


include D hd q₀ huv in
/-- At a finite lower death the compact product action tends to zero.
Only the dying or colliding lower rows need to converge. -/
theorem tendsto_absorbingLeftProductBlockTest_zero_of_lower_death
    (U : LifetimeScalarKernelFamily a d E hB ℱ hBa hind)
    (hSigma : scalarFellerUpperSigma a b I c k q₀.val = ⊤)
    {l r : ℝ} (hlr : l ≤ r) (hJ : Icc l r ⊆ I)
    (rank : Matrix (Fin nx) (Fin ny) ℝ) (f f' : ι → ℝ → ℝ)
    (hf : ∀ j, ContinuousOn (f j) (Icc l r))
    (hfD : ∀ j z, z ∈ Icc l r → HasDerivAt (f j) (f' j z) z)
    (hfC : ∀ j, ContinuousOn (f' j) (Icc l r))
    (hl : ∀ j, f j l = 0) (hr : ∀ j, f j r = 0)
    {ε : ℝ} (hε : 0 < ε) (T : ℝ≥0) (t : ℕ → ℝ) (w : ℕ → ι → ℝ)
    (ht : ∀ n, t n ∈ Icc ε (T : ℝ)) (hw : ∀ n i, w n i ∈ insert wall I)
    (hDeath : (∃ J : Set ℝ, IsCompact J ∧ J ⊆ insert wall I ∧
      (∀ᶠ n in atTop, ∀ i : Fin ny, w n (.inr i) ∈ J) ∧
      ∃ i k : Fin ny, i ≠ k ∧
        Tendsto (fun n => dist (w n (.inr i)) (w n (.inr k))) atTop (𝓝 0)) ∨
      (∃ i : Fin ny, Tendsto (fun n => (w n (.inr i) : EReal))
        atTop (𝓝 (scalarAbsorbingUpper I)) ∧ ∀ᶠ n in atTop, w n (.inr i) ∈ I)) :
    Tendsto (fun n => Q₀ (Measure.pi (fun _ : ι => volume.restrict (Icc l r))) rank
      (fun z => ∏ j, f j (z j)) (t n) (w n)) atTop (𝓝 0) := by
  classical
  have hEnd' : scalarFellerUpperSigma a b I c k q₀.val = ⊤ ∨
    scalarFellerUpperN a b I c k q₀.val = ⊤ := Or.inl hSigma
  have hpos (n : ℕ) : 0 < t n := hε.trans_le (ht n).1
  obtain ⟨M,hM,hB⟩ := exists_absorbingLeftProductBlockEntry_uniform_bound
    X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv hEnd' hlr hJ rank
    f f' hf hfD hfC hl hr
  let A (n : ℕ) : Matrix ι ι ℝ :=
    Matrix.of fun i j => ∫ z in Icc l r, f j z * entry rank i j (t n) (w n i) z
  have hA (n : ℕ) (i j : ι) : |A n i j| ≤ M := hB _ (hpos n) _ (hw n i) i j
  have hN : 0 ≤ determinantEnvelope (Fintype.card ι) M :=
    determinantEnvelope_nonneg (zero_le_one.trans hM)
  have hlim : Tendsto (fun n => (A n).det) atTop (𝓝 0) := by
    apply OneWallLifetimeKernelFamily.tendsto_zero_of_eventually_norm_le_mul hN
    intro δ hδ
    rcases hDeath with ⟨K,hK,hKI,hTrace,i,k,hik,hDist⟩ | ⟨i,hLim,hI⟩
    · have hK₀ : K.Nonempty := by
        obtain ⟨n,hn⟩ := hTrace.exists
        exact ⟨w n (.inr i),hn i⟩
      have hsK := hK.sSup_mem hK₀
      have hs := hKI hsK
      obtain ⟨b,hb⟩ : ∃ b : ℕ, sSup K ≤ W.cutoff b := by
        rcases mem_insert_iff.mp hs with hs | hs
        · exact ⟨0,hs ▸ (W.wall_gap 0).le⟩
        · obtain ⟨b,hb⟩ := W.covers _ hs
          exact ⟨b,hb.le⟩
      have hKchart : K ⊆ Icc wall (W.cutoff b) := fun x hx =>
        ⟨(mem_insert_iff.mp (hKI hx)).elim (·.ge)
           (fun h => (W.strict_side_of_mem R.ordConnected D.endpoint_outside h).le),
          (le_csSup hK.bddAbove hx).trans hb⟩
      have hClose (j : ι) : ∀ᶠ n in atTop, |A n (.inr i) j - A n (.inr k) j| ≤ δ := by
        let F (q : ℝ × ℝ) := ∫ z in Icc l r, f j z * entry rank (.inr i) j q.1 q.2 z
        let Q := Icc ε (T : ℝ) ×ˢ Icc wall (W.cutoff b)
        have hF : ContinuousOn F Q :=
          (absorbingLeftBlock_testedEntry_continuousOn_chart X Y G R R' D D' hd hNull hc hk
            L hbd hρ hNoise q₀ u v huv hEnd' hJ rank (.inr i) j (f j) (hf j) b).mono
              (prod_mono (fun _ h => hε.trans_le h.1) Subset.rfl)
        obtain ⟨η,hη,hmod⟩ := Metric.uniformContinuousOn_iff.mp
          ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF) δ hδ
        filter_upwards [hTrace,hDist.eventually (Iio_mem_nhds hη)] with n hn hd'
        have hi : (t n,w n (.inr i)) ∈ Q := ⟨ht n,hKchart (hn i)⟩
        have hk : (t n,w n (.inr k)) ∈ Q := ⟨ht n,hKchart (hn k)⟩
        have hd'' : dist (t n,w n (.inr i)) (t n,w n (.inr k)) < η := by
          rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
          exact hd'
        have h := (hmod _ hi _ hk hd'').le
        have he : F (t n,w n (.inr k)) = A n (.inr k) j := by
          cases j <;> rfl
        rw [Real.dist_eq,he] at h
        exact h
      filter_upwards [eventually_all.mpr hClose] with n hn
      exact abs_det_le_of_close_rows (A n) (fun he => hik (Sum.inr.inj he)) hM hδ (hA n) hn
    · let z (n : ℕ) : I := if h : w n (.inr i) ∈ I then ⟨_,h⟩ else q₀
      have hz : Tendsto z atTop (scalarEndpointStartFilter I (scalarAbsorbingUpper I)) :=
        tendsto_comap_iff.mpr (hLim.congr' (hI.mono fun n hn => by simp [z,hn]))
      have hSmall (j : ι) : ∀ᶠ n in atTop, |A n (.inr i) j| ≤ δ := by
        have hTr := eventually_absorbingLeft_C_D_tested_norm_lt_physUpper
          X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise q₀ u v huv U hSigma hlr hJ
            (f j) (f' j) (hf j) (hfD j) (hfC j) (hl j) (hr j) T hδ
        filter_upwards [hz.eventually hTr,hI] with n hn hnI
        have he : (z n).val = w n (.inr i) := by simp [z,hnI]
        have hh := hn (t n) (hpos n) (ht n).2
        rw [he] at hh
        cases j with
        | inl j => exact hh.1.le
        | inr j => exact hh.2.le
      filter_upwards [eventually_all.mpr hSmall] with n hn
      exact abs_det_le_of_small_row (A n) (.inr i) hM hδ (fun k _ => hA n k) hn
  exact hlim.congr' (Eventually.of_forall fun n =>
    (absorbingLeftProductBlockTest_eq_det X Y G R R' D D' hd hNull hc hk L hbd hρ hNoise
      q₀ u v huv hEnd' hJ (hpos n) rank (w n) (hw n) f hf).symm)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
