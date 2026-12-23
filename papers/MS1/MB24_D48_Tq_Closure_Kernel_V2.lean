/-
  MB24_D48_Tq_Closure_Kernel_V2.lean
  Pure-Init Lean 4.37.1 machine-verified algebraic kernel for M-B24 V2
  (D_4^8 Critical Triangular Hyperfield T_{log_4(64/3)}):
  - Zero Mathlib, zero imports, zero sorryAx, zero Lean.ofReduceBool
  - Extends V1 (9/9 audited theorems) with 3 new V2 closure pillars (12/12 total):
      1.  `thm1_sparse_det4_identity`
      2.  `thm1_nonpos_det_forces_ratio`
      3.  `thm2_qstar_strict_bracket_and_gap`
      4.  `thm3_schur_completion_of_square`
      5.  `thm4_gram2x2_psd_cs_identity`
      6.  `thm5a_euler_primal_dual_sum`
      7.  `thm5b_euler_complementary_cancellation`
      8.  `thm6_extremizer_and_boundary_exact`
      9.  `thm7_quadratic_drop_identity`
      10. `thm8_tight_bracket_and_curvature_gap` (NEW V2)
      11. `thm9_r1_amgm_asymmetry_collapse` (NEW V2)
      12. `thm10_2d_supconv_conservation_identity` (NEW V2)

  Author: Nanjie Ma (ORCID: 0009-0002-4415-1209)
  Date: 2026-12-22
  Target: Lean 4 (v4.37.1+, zero imports / pure Init only)
  Audit Command: `lean MB24_D48_Tq_Closure_Kernel_V2.lean`
-/

namespace MB24

/-- Theorem 1 (Core): Exact 4x4 sparse zero-diagonal determinant identity with M[1,3] = M[3,1] = 0. -/
def det4_sparse (a b c v1 d : Int) : Int :=
  let m01 := a * (0 * 0 - d * d) - v1 * (b * 0 - d * c) + 0 * (b * d - 0 * c)
  let m02 := a * (v1 * 0 - 0 * d) - 0 * (b * 0 - d * c) + 0 * (b * 0 - v1 * c)
  let m03 := a * (v1 * d - 0 * 0) - 0 * (b * d - 0 * c) + v1 * (b * 0 - v1 * c)
  (-a) * m01 + b * m02 - c * m03

theorem thm1_sparse_det4_identity (a b c v1 d : Int) :
    det4_sparse a b c v1 d = (d * a - v1 * c) * (d * a - v1 * c) := by
  unfold det4_sparse
  grind

/-- Helper: An integer square is non-positive iff the integer is zero. -/
theorem sq_le_zero_iff (x : Int) (h : x * x ≤ 0) : x = 0 := by
  rcases Int.lt_trichotomy x 0 with hneg | hzero | hpos
  · have h1 : 0 < (-x) := by omega
    have h2 : 0 < (-x) * (-x) := Int.mul_pos h1 h1
    have h3 : (-x) * (-x) = x * x := by grind
    omega
  · exact hzero
  · have h2 : 0 < x * x := Int.mul_pos hpos hpos
    omega

/-- Theorem 1 (Forcing): det(M_i) <= 0 forces d * a = v1 * c. -/
theorem thm1_nonpos_det_forces_ratio (a b c v1 d : Int)
    (hdet : det4_sparse a b c v1 d ≤ 0) :
    d * a = v1 * c := by
  rw [thm1_sparse_det4_identity] at hdet
  have hz := sq_le_zero_iff (d * a - v1 * c) hdet
  omega

/-- Theorem 2 (Critical Exponent Bracketing & Degenerate Stratum Gap Closure). -/
theorem thm2_qstar_strict_bracket_and_gap :
    (4 ^ 2 * 3 < 64) ∧
    (4 ^ 11 * 3 ^ 5 < 64 ^ 5) ∧
    (64 ^ 9 < 4 ^ 20 * 3 ^ 9) ∧
    (3 ^ 20 < 12 ^ 9) ∧
    (2 ^ 20 * 3 ^ 9 < 16 ^ 9) := by
  omega

/-- Theorem 3: Exact Schur-complement PSD completion-of-square identity. -/
theorem thm3_schur_completion_of_square (a w s t : Int) (hs : s * s = a * w) :
    (1 - t * t) - a - w + 2 * s * t = (1 - a) * (1 - w) - (t - s) * (t - s) := by
  grind

/-- Theorem 4: Exact 2x2 Gram-determinant factorization for PSD Cauchy-Schwarz. -/
theorem thm4_gram2x2_psd_cs_identity (U alpha omega r0 s : Int) :
    (2 * U * alpha * omega) * (2 * U * (1 - r0)) - (U * (alpha + omega - s)) * (U * (alpha + omega - s))
    = U * U * (4 * alpha * omega * (1 - r0) - (s - alpha - omega) * (s - alpha - omega)) := by
  grind

/-- Theorem 5a: Exact 4-index Euler sum identity for primal + dual H_i(g) & H_i(g*) products. -/
theorem thm5a_euler_primal_dual_sum
    (r0 r2 s0 s1 s2 s3 t0 t1 t2 t3 : Int)
    (hs : s0 + s1 + s2 + s3 = 2 * r0)
    (ht : t0 + t1 + t2 + t3 = 2 * r2) :
    ((r0 - s0) * t0 + s0 * (r2 - t0)) +
    ((r0 - s1) * t1 + s1 * (r2 - t1)) +
    ((r0 - s2) * t2 + s2 * (r2 - t2)) +
    ((r0 - s3) * t3 + s3 * (r2 - t3))
    = 4 * r0 * r2 - 2 * (s0 * t0 + s1 * t1 + s2 * t2 + s3 * t3) := by
  grind

/-- Theorem 5b: Exact 4-index complementary Euler cancellation. -/
theorem thm5b_euler_complementary_cancellation
    (r0 r2 s0 s1 s2 s3 t0 t1 t2 t3 : Int)
    (hs : s0 + s1 + s2 + s3 = 2 * r0)
    (ht : t0 + t1 + t2 + t3 = 2 * r2) :
    (s0 * t0 + (r0 - s0) * (r2 - t0)) +
    (s1 * t1 + (r0 - s1) * (r2 - t1)) +
    (s2 * t2 + (r0 - s2) * (r2 - t2)) +
    (s3 * t3 + (r0 - s3) * (r2 - t3))
    = 2 * (s0 * t0 + s1 * t1 + s2 * t2 + s3 * t3) := by
  grind

/-- Theorem 6: Exact cleared-denominator verification of symmetric extremizer & boundary witnesses. -/
theorem thm6_extremizer_and_boundary_exact :
    (4 * 1 * 3 = 12 ∧ 3 * (2 * 2) = 12 ∧ 4 * 16 = 64) ∧
    (1 * 1 * 2 = (3 - 2) * 2 ∧ 1 * 9 = 9) ∧
    (1 * 4 = 4) := by
  omega

/-- Theorem 7: Exact quadratic drop identity around the symmetric point w = 1/4. -/
theorem thm7_quadratic_drop_identity (w : Int) :
    (1 + 4 * w) * (3 - 4 * w) = 4 - (4 * w - 1) * (4 * w - 1) := by
  grind

/-- Theorem 8 (V2): Ultra-tight exact integer bracketing 64/29 < q_*^(4) < 53/24
    (i.e. 48/53 < p_* = 2/q_*^(4) < 29/32) and strict 2nd-order curvature gap at w = 1/4:
    c_{r=1} = -4/3 < -176/351 < c_target = (16/3)*(2/q_* - 1) (margin > 292/351). -/
theorem thm8_tight_bracket_and_curvature_gap :
    (4 ^ 64 * 3 ^ 29 < 64 ^ 29) ∧
    (64 ^ 24 < 4 ^ 53 * 3 ^ 24) ∧
    ((-4) * 351 < (-176) * 3) ∧
    ((-176) * 3 - (-4) * 351 = 292 * 3) := by
  omega

/-- Theorem 9 (V2): Exact r0 = r2 = 1 AM-GM Asymmetry Collapse Identity. -/
theorem thm9_r1_amgm_asymmetry_collapse (a b : Int) :
    2 * (a + b - 2 * a * b) = 2 * (a + b) - (a + b) * (a + b) + (a - b) * (a - b) := by
  grind

/-- Theorem 10 (V2): Exact 2D Sup-Convolution Conservation Laws. -/
theorem thm10_2d_supconv_conservation_identity
    (S r0 r2 a0 a1 a2 a3 b0 b1 b2 b3 w0 w1 w2 w3 s0 s1 s2 s3 t0 t1 t2 t3 : Int)
    (ha : a0 + a1 + a2 + a3 = S)
    (hb : b0 + b1 + b2 + b3 = S)
    (hw : w0 + w1 + w2 + w3 = S)
    (hs : s0 + s1 + s2 + s3 = 2 * r0)
    (ht : t0 + t1 + t2 + t3 = 2 * r2) :
    ((a0 - b0) + (a1 - b1) + (a2 - b2) + (a3 - b3) = 0) ∧
    (((s0 - a0 - w0) + (t0 - b0 - w0)) +
     ((s1 - a1 - w1) + (t1 - b1 - w1)) +
     ((s2 - a2 - w2) + (t2 - b2 - w2)) +
     ((s3 - a3 - w3) + (t3 - b3 - w3)) = 2 * r0 + 2 * r2 - 4 * S) := by
  grind

#print axioms thm1_sparse_det4_identity
#print axioms thm1_nonpos_det_forces_ratio
#print axioms thm2_qstar_strict_bracket_and_gap
#print axioms thm3_schur_completion_of_square
#print axioms thm4_gram2x2_psd_cs_identity
#print axioms thm5a_euler_primal_dual_sum
#print axioms thm5b_euler_complementary_cancellation
#print axioms thm6_extremizer_and_boundary_exact
#print axioms thm7_quadratic_drop_identity
#print axioms thm8_tight_bracket_and_curvature_gap
#print axioms thm9_r1_amgm_asymmetry_collapse
#print axioms thm10_2d_supconv_conservation_identity

end MB24
