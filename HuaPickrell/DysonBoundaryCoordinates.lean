module

public import HuaPickrell.BoundaryMatrixRealisation

/-! Dilation and Gaussian smoothing in the topology coordinates of the
signed Olshanski–Vershik boundary. -/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology NNReal

namespace HuaPickrell.Dyson

/-- Scaling by `a` followed by adding Gaussian variance `q`. The last
topological coordinate is the total quadratic parameter, not the residual. -/
def affineBoundaryPoint (a q : Time) (w : Boundary) : Boundary :=
  ⟨(fun i => (a : ℝ) * w.val.1 i, fun i => (a : ℝ) * w.val.2.1 i,
      (a : ℝ) * w.val.2.2.1, (a : ℝ)^2 * w.val.2.2.2 + q), by
    rcases w.property with ⟨hp, hm, hpn, hmn, hpS, hmS, hbound⟩
    refine ⟨fun _ _ hij => mul_le_mul_of_nonneg_left (hp hij) a.coe_nonneg,
      fun _ _ hij => mul_le_mul_of_nonneg_left (hm hij) a.coe_nonneg,
      fun i => mul_nonneg a.coe_nonneg (hpn i), fun i => mul_nonneg a.coe_nonneg (hmn i),
      ?_, ?_, ?_⟩
    · simpa only [mul_pow] using hpS.mul_left ((a : ℝ)^2)
    · simpa only [mul_pow] using hmS.mul_left ((a : ℝ)^2)
    · simp only [mul_pow, tsum_mul_left, ← mul_add]
      exact (mul_le_mul_of_nonneg_left hbound (sq_nonneg (a : ℝ))).trans
        (le_add_of_nonneg_right q.coe_nonneg)⟩

/-- The pure Gaussian boundary point of variance `q`. -/
def gaussianPoint (q : Time) : Boundary :=
  ⟨(fun _ => 0, fun _ => 0, 0, q), by simp [Antitone]⟩

@[simp] theorem gamma2_affineBoundaryPoint (a q : Time) (w : Boundary) :
    (affineBoundaryPoint a q w).gamma2 = (a : ℝ)^2 * w.gamma2 + q := by
  simp only [Boundary.gamma2, affineBoundaryPoint, mul_pow, tsum_mul_left]
  ring

@[simp] theorem gamma2_gaussianPoint (q : Time) : (gaussianPoint q).gamma2 = q := by
  simp [Boundary.gamma2, gaussianPoint]

theorem continuous_affineBoundaryPoint :
    Continuous (fun z : Time × Time × Boundary => affineBoundaryPoint z.1 z.2.1 z.2.2) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun z : Time × Time × Boundary =>
    (fun i => (z.1 : ℝ) * z.2.2.val.1 i, fun i => (z.1 : ℝ) * z.2.2.val.2.1 i,
      (z.1 : ℝ) * z.2.2.val.2.2.1, (z.1 : ℝ)^2 * z.2.2.val.2.2.2 + (z.2.1 : ℝ)))
  fun_prop

@[simp] theorem affineBoundaryPoint_one_zero (w : Boundary) : affineBoundaryPoint 1 0 w = w := by
  rcases w with ⟨⟨x, y, g, d⟩, h⟩
  apply Subtype.ext
  change (_, _, _, _) = (x, y, g, d)
  simp

theorem affineBoundaryPoint_comp (a q b r : Time) (w : Boundary) :
    affineBoundaryPoint b r (affineBoundaryPoint a q w) =
      affineBoundaryPoint (b*a) (b^2*q+r) w := by
  apply Subtype.ext
  change (_, _, _, _) = (_, _, _, _)
  simp only [Prod.mk.injEq, affineBoundaryPoint, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_pow]
  refine ⟨funext fun i => ?_, funext fun i => ?_, ?_, ?_⟩ <;> ring

@[simp] theorem affineBoundaryPoint_gaussianPoint (a q v : Time) :
    affineBoundaryPoint a q (gaussianPoint v) = gaussianPoint (a^2*v+q) := by
  apply Subtype.ext
  change (_, _, _, _) = (_, _, _, _)
  simp [gaussianPoint]

/-- Diagonal characteristic factor for the pure Gaussian point. -/
theorem characteristic_gaussianPoint (q : Time) (u : ℝ) :
    (gaussianPoint q).characteristic u = Complex.exp (-((q : ℝ) : ℂ) * (u : ℂ)^2 / 2) := by
  simp [Boundary.characteristic, Boundary.gamma2, gaussianPoint, neg_div]

/-- Dilation and Gaussian smoothing multiply the diagonal characteristic
function by the factor of a centred Gaussian with variance `q`. -/
theorem characteristic_affineBoundaryPoint (a q : Time) (w : Boundary) (u : ℝ) :
    (affineBoundaryPoint a q w).characteristic u =
      w.characteristic ((a : ℝ) * u) * Complex.exp (-((q : ℝ) : ℂ) * (u : ℂ)^2 / 2) := by
  have hp (i : ℕ) : (-(Complex.I) * ((affineBoundaryPoint a q w).val.1 i : ℂ) * (u : ℂ)) =
      -Complex.I * (w.val.1 i : ℂ) * (((a : ℝ) * u : ℝ) : ℂ) := by
    dsimp [affineBoundaryPoint]
    push_cast
    ring
  have hpD (i : ℕ) : Complex.I * ((affineBoundaryPoint a q w).val.1 i : ℂ) * (u : ℂ) =
      Complex.I * (w.val.1 i : ℂ) * (((a : ℝ) * u : ℝ) : ℂ) := by
    simpa only [neg_mul, neg_inj] using hp i
  have hm (i : ℕ) : Complex.I * ((affineBoundaryPoint a q w).val.2.1 i : ℂ) * (u : ℂ) =
      Complex.I * (w.val.2.1 i : ℂ) * (((a : ℝ) * u : ℝ) : ℂ) := by
    dsimp [affineBoundaryPoint]
    push_cast
    ring
  have hphase : Complex.I * ((affineBoundaryPoint a q w).val.2.2.1 : ℂ) * (u : ℂ) -
      (((affineBoundaryPoint a q w).gamma2 : ℝ) : ℂ) * (u : ℂ)^2 / 2 =
      (Complex.I * (w.val.2.2.1 : ℂ) * (((a : ℝ) * u : ℝ) : ℂ) -
        (w.gamma2 : ℂ) * (((a : ℝ) * u : ℝ) : ℂ)^2 / 2) +
      (-((q : ℝ) : ℂ) * (u : ℂ)^2 / 2) := by
    rw [gamma2_affineBoundaryPoint]
    dsimp only [affineBoundaryPoint]
    push_cast
    ring
  unfold Boundary.characteristic
  simp_rw [hp, hpD, hm]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat] at hphase ⊢
  rw [hphase, Complex.exp_add]
  ac_rfl

end HuaPickrell.Dyson
