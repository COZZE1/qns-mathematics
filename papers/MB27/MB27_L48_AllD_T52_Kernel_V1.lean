/-
  M-B27 (v1.0.0) Formal Algebraic & Integer Certification Kernel
  All-Dimensional Sharp Triangular Hyperfield Representation of One-Sided Multiaffine
  Lorentzian Polynomials: P L_d^{2d,ma} <= Union_M Gr_M^{str}(T_{1+(d-1)log_d 2}) for all d >= 2
  (Exact Rational Climax d = 4: T_{5/2}, Strict-Interior Supremum Family -> D = 32)

  Strict Purity Contract:
    - ZERO imports (pure Lean 4.37.1 `Init` prelude only; zero Mathlib)
    - ZERO warnings, ZERO `sorryAx`, ZERO `Lean.ofReduceBool` (no `native_decide`)
    - 14 machine-checked public theorems covering every algebraic factorization,
      linear-weight identity, Descartes cubic positivity identity, d = 4 strict-interior
      supremum family positivity (all t >= 4), naive telescoping gaps, rational brackets,
      and analytic tail integer thresholds.
-/

namespace MB27_L48_AllD_T52_Kernel_V1

/-! ## Helper: Concrete 4x4 and 3x3 Determinants over Int -/

def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

def det4SparseZeroDiag (u a w c v1 d : Int) : Int :=
  u * det3 0 v1 0 v1 0 d 0 d 0 -
  a * det3 a v1 0 w 0 d c d 0 +
  w * det3 a 0 0 w v1 d c 0 0 -
  c * det3 a 0 v1 w v1 0 c 0 d

def det3DirectionalGram (W V C D : Int) : Int :=
  det3 (2 * W) V C V 0 D C D 0

/-! ## Theorem 1: 4x4 Sparse Zero-Diagonal Gram Determinant Exact Square (Degenerate Drop) -/
theorem det4_sparse_zero_diag_square (u a w c v1 d : Int) :
    det4SparseZeroDiag u a w c v1 d = (d * a - v1 * c) * (d * a - v1 * c) := by
  unfold det4SparseZeroDiag det3
  grind

/-! ## Theorem 2: 3x3 Directional Gram Determinant Exact Factorization -/
theorem det3_directional_gram_factor (W V C D : Int) :
    det3DirectionalGram W V C D = 2 * D * (V * C - W * D) := by
  unfold det3DirectionalGram det3
  grind

/-! ## Theorem 3: Linear-Weight Hölder Row-Sum Exact Collapse Identity (d = 4 and General d) -/
theorem linear_weight_row_sum_collapse_alld
    (d : Int) (t_i sum_other k lam : Int)
    (h_simplex : t_i + sum_other = 1)
    (h_lam : lam = 1 - (d - 1) * k) :
    sum_other + (d - 1) * k * t_i = 1 - lam * t_i := by
  grind

/-! ## Theorem 4: Descartes Cubic Coefficient p2 Exact Algebraic Factorization -/
theorem descartes_cubic_p2_identity (alpha b Q k : Int) (hQ : Q = b + alpha) :
    let n11 := (Q + alpha) * k
    let n10 := 2 * (alpha + Q * k * k)
    let d22 := alpha * Q * k * k
    let d21 := k * (alpha + Q) * (alpha + Q * k * k)
    let n21 := b * k * (alpha + Q * k * k)
    n11 * d21 + n10 * d22 - n21 * k =
      k * k * (alpha + Q * k * k) * (b * (b - 1) + 6 * alpha * b + 6 * alpha * alpha) := by
  grind

/-! ## Theorem 5: Descartes Cubic p2 Strict Positivity (Scaled Positive Integers, b >= scale) -/
theorem descartes_cubic_p2_pos (alpha b Q k scale : Int)
    (h_scale : scale > 0) (h_alpha : alpha > 0) (h_b : b ≥ scale)
    (h_Q : Q = b + alpha) (h_k : k > 0) :
    k * k * (alpha * scale * scale + Q * k * k) *
      (b * (b - scale) + 6 * alpha * b + 6 * alpha * alpha) > 0 := by
  have hk2 : k * k > 0 := Int.mul_pos h_k h_k
  have hs2 : scale * scale > 0 := Int.mul_pos h_scale h_scale
  have hQpos : Q > 0 := by omega
  have h1 : alpha * scale * scale > 0 := Int.mul_pos (Int.mul_pos h_alpha h_scale) h_scale
  have h2 : Q * k * k > 0 := Int.mul_pos (Int.mul_pos hQpos h_k) h_k
  have hfac2 : alpha * scale * scale + Q * k * k > 0 := by omega
  have hbm : b - scale ≥ 0 := by omega
  have hbpos : b > 0 := by omega
  have hbbm : b * (b - scale) ≥ 0 := Int.mul_nonneg (by omega) hbm
  have h6ab : 6 * alpha * b > 0 := Int.mul_pos (by omega) hbpos
  have h6aa : 6 * alpha * alpha > 0 := Int.mul_pos (by omega) h_alpha
  have hfac3 : b * (b - scale) + 6 * alpha * b + 6 * alpha * alpha > 0 := by omega
  exact Int.mul_pos (Int.mul_pos hk2 hfac2) hfac3

/-! ## Theorem 6: Descartes Cubic Leading Coefficient p3 Strict Positivity -/
theorem descartes_cubic_p3_pos (alpha Q k : Int)
    (h_alpha : alpha > 0) (h_Q : Q > 0) (h_k : k > 0) :
    (Q + alpha) * alpha * Q * k * k * k > 0 := by
  have h1 : Q + alpha > 0 := by omega
  have h2 : (Q + alpha) * alpha > 0 := Int.mul_pos h1 h_alpha
  have h3 : (Q + alpha) * alpha * Q > 0 := Int.mul_pos h2 h_Q
  have h4 : (Q + alpha) * alpha * Q * k > 0 := Int.mul_pos h3 h_k
  have h5 : (Q + alpha) * alpha * Q * k * k > 0 := Int.mul_pos h4 h_k
  exact Int.mul_pos h5 h_k

/-! ## Theorem 7: d = 4 Naive M-B19 Telescoping Gaps vs T_{5/2} and Degenerate Ceilings -/
theorem d4_naive_telescoping_gaps :
    (12 * 12 < 3 * 3 * 3 * 3 * 3 ∧ 3 * 3 * 3 * 3 * 3 < 16 * 16) ∧
    (4 * 4 < 2 * 2 * 2 * 2 * 2 ∧ 2 * 2 * 2 * 2 * 2 < 8 * 8) := by
  decide

/-! ## Theorem 8: Exact Integer Power Brackets on log_3(4) and q_*(3) = log_3(12) -/
theorem d4_log3_4_and_q3_exact_brackets :
    (3 ^ 29 < 4 ^ 23 ∧ 4 ^ 61 < 3 ^ 77) ∧
    (3 ^ 52 < 12 ^ 23 ∧ 12 ^ 61 < 3 ^ 138) := by
  decide

/-! ## Theorem 9: d = 4 Strict-Interior Family Orbit H_01 (XX) Positivity for All t >= 1 -/
theorem d4_interior_family_H01_pos (t : Int) (ht : t ≥ 1) :
    let u := t * t
    let V := 4 * t * t - t
    let W := 3 * t * t * t - t * t
    12 * u * V - 3 * V * V - 4 * W > 0 := by
  have h_id :
      12 * (t * t) * (4 * t * t - t) - 3 * (4 * t * t - t) * (4 * t * t - t) -
      4 * (3 * t * t * t - t * t) = t * t := by
    grind
  have ht2 : t * t > 0 := Int.mul_pos (by omega) (by omega)
  simpa [h_id] using ht2

/-! ## Theorem 10: d = 4 Strict-Interior Family Orbit H_04 (X4) Positivity for All t >= 1 -/
theorem d4_interior_family_H04_pos (t : Int) (ht : t ≥ 1) :
    let V := 4 * t * t - t
    let vt := 36 * t * t * t - 24 * t * t
    9 * V * V - 4 * vt > 0 := by
  let s := t - 1
  have hs : s ≥ 0 := by omega
  have hs2 : s * s ≥ 0 := Int.mul_nonneg hs hs
  have h_id :
      9 * (4 * t * t - t) * (4 * t * t - t) - 4 * (36 * t * t * t - 24 * t * t) =
      (t * t) * (144 * (s * s) + 72 * s + 33) := by
    grind
  have ht2 : t * t > 0 := Int.mul_pos (by omega) (by omega)
  have hfac : 144 * (s * s) + 72 * s + 33 > 0 := by omega
  have hprod : (t * t) * (144 * (s * s) + 72 * s + 33) > 0 := Int.mul_pos ht2 hfac
  simpa [h_id] using hprod

/-! ## Theorem 11: d = 4 Strict-Interior Family Orbit H_05 (XZ) Positivity for All t >= 1 -/
theorem d4_interior_family_H05_pos (t : Int) (ht : t ≥ 1) :
    let u := t * t
    let V := 4 * t * t - t
    let W := 3 * t * t * t - t * t
    let vt := 36 * t * t * t - 24 * t * t
    12 * V * W * vt - 4 * u * vt * vt - 3 * V * V > 0 := by
  let s := t - 1
  have hs1 : s ≥ 0 := by omega
  have hs2 : s * s ≥ 0 := Int.mul_nonneg hs1 hs1
  have hs3 : (s * s) * s ≥ 0 := Int.mul_nonneg hs2 hs1
  have hs4 : ((s * s) * s) * s ≥ 0 := Int.mul_nonneg hs3 hs1
  have hs5 : (((s * s) * s) * s) * s ≥ 0 := Int.mul_nonneg hs4 hs1
  have hs6 : ((((s * s) * s) * s) * s) * s ≥ 0 := Int.mul_nonneg hs5 hs1
  have hs7 : (((((s * s) * s) * s) * s) * s) * s ≥ 0 := Int.mul_nonneg hs6 hs1
  have h_id :
      12 * (4 * t * t - t) * (3 * t * t * t - t * t) * (36 * t * t * t - 24 * t * t) -
      4 * (t * t) * (36 * t * t * t - 24 * t * t) * (36 * t * t * t - 24 * t * t) -
      3 * (4 * t * t - t) * (4 * t * t - t) =
      432 * ((((((s * s) * s) * s) * s) * s) * s)
      + 3168 * (((((s * s) * s) * s) * s) * s)
      + 9648 * ((((s * s) * s) * s) * s)
      + 15792 * (((s * s) * s) * s)
      + 14952 * ((s * s) * s)
      + 8133 * (s * s)
      + 2322 * s + 261 := by
    grind
  have hpos :
      432 * ((((((s * s) * s) * s) * s) * s) * s)
      + 3168 * (((((s * s) * s) * s) * s) * s)
      + 9648 * ((((s * s) * s) * s) * s)
      + 15792 * (((s * s) * s) * s)
      + 14952 * ((s * s) * s)
      + 8133 * (s * s)
      + 2322 * s + 261 > 0 := by omega
  simpa [h_id] using hpos

/-! ## Theorem 12: d = 4 Strict-Interior Family Orbit H_56 (ZZ) Positivity for All t >= 4 -/
theorem d4_interior_family_H56_pos (t : Int) (ht : t ≥ 4) :
    let W := 3 * t * t * t - t * t
    let vt := 36 * t * t * t - 24 * t * t
    let tD := 32 * t - 12
    8 * t * vt - 3 * W * tD > 0 := by
  have h_id :
      8 * t * (36 * t * t * t - 24 * t * t) - 3 * (3 * t * t * t - t * t) * (32 * t - 12) =
      (12 * (t * t)) * (t - 3) := by
    grind
  have ht2 : t * t > 0 := Int.mul_pos (by omega) (by omega)
  have h12 : 12 * (t * t) > 0 := by omega
  have hm : t - 3 > 0 := by omega
  have hprod : (12 * (t * t)) * (t - 3) > 0 := Int.mul_pos h12 hm
  simpa [h_id] using hprod

/-! ## Theorem 13: d = 4 Strict-Interior Family Orbit H_45 (4Z) Positivity for All t >= 1 -/
theorem d4_interior_family_H45_pos (t : Int) (ht : t ≥ 1) :
    let V := 4 * t * t - t
    let vt := 36 * t * t * t - 24 * t * t
    let tD := 32 * t - 12
    8 * t * vt * vt - 3 * V * tD > 0 := by
  let s := t - 1
  have hs1 : s ≥ 0 := by omega
  have hs2 : s * s ≥ 0 := Int.mul_nonneg hs1 hs1
  have hs3 : (s * s) * s ≥ 0 := Int.mul_nonneg hs2 hs1
  have hs4 : ((s * s) * s) * s ≥ 0 := Int.mul_nonneg hs3 hs1
  have hs5 : (((s * s) * s) * s) * s ≥ 0 := Int.mul_nonneg hs4 hs1
  have hs6 : ((((s * s) * s) * s) * s) * s ≥ 0 := Int.mul_nonneg hs5 hs1
  have hs7 : (((((s * s) * s) * s) * s) * s) * s ≥ 0 := Int.mul_nonneg hs6 hs1
  have h_id :
      8 * t * (36 * t * t * t - 24 * t * t) * (36 * t * t * t - 24 * t * t) -
      3 * (4 * t * t - t) * (32 * t - 12) =
      10368 * ((((((s * s) * s) * s) * s) * s) * s)
      + 58752 * (((((s * s) * s) * s) * s) * s)
      + 139392 * ((((s * s) * s) * s) * s)
      + 178560 * (((s * s) * s) * s)
      + 132096 * ((s * s) * s)
      + 55536 * (s * s)
      + 11964 * s + 972 := by
    grind
  have hpos :
      10368 * ((((((s * s) * s) * s) * s) * s) * s)
      + 58752 * (((((s * s) * s) * s) * s) * s)
      + 139392 * ((((s * s) * s) * s) * s)
      + 178560 * (((s * s) * s) * s)
      + 132096 * ((s * s) * s)
      + 55536 * (s * s)
      + 11964 * s + 972 > 0 := by omega
  simpa [h_id] using hpos

/-! ## Theorem 14: Analytic Tail Integer Thresholds (d >= 7 Descartes, d >= 24 Mono, d >= 30 Tail) -/
theorem analytic_tail_integer_thresholds :
    -- (1) d = 7 Descartes c0 < 0 threshold: e > 27/10 => (27/10)^11 > 224^2 => 11/2 > 5 ln 2 + ln 7
    (27 ^ 11 > 224 ^ 2 * 10 ^ 11) ∧
    -- (2) d = 24 monotonicity threshold using ln 2 > 693/1000 and ln 24 < 318/100:
    (24 * 693 * 10000 > 318 * 318 * 1000 + 1694 * 318 * 100 + 3 * 694 * 5000) ∧
    -- (3) d = 30 derivative threshold using C_fac*ln 2 > 498/1000 and ln 30 in (340/100, 341/100):
    (498 * 30 * 140 * 10 > 341 * 341 * 100) := by
  decide

end MB27_L48_AllD_T52_Kernel_V1

#print axioms MB27_L48_AllD_T52_Kernel_V1.det4_sparse_zero_diag_square
#print axioms MB27_L48_AllD_T52_Kernel_V1.det3_directional_gram_factor
#print axioms MB27_L48_AllD_T52_Kernel_V1.linear_weight_row_sum_collapse_alld
#print axioms MB27_L48_AllD_T52_Kernel_V1.descartes_cubic_p2_identity
#print axioms MB27_L48_AllD_T52_Kernel_V1.descartes_cubic_p2_pos
#print axioms MB27_L48_AllD_T52_Kernel_V1.descartes_cubic_p3_pos
#print axioms MB27_L48_AllD_T52_Kernel_V1.d4_naive_telescoping_gaps
#print axioms MB27_L48_AllD_T52_Kernel_V1.d4_log3_4_and_q3_exact_brackets
#print axioms MB27_L48_AllD_T52_Kernel_V1.d4_interior_family_H01_pos
#print axioms MB27_L48_AllD_T52_Kernel_V1.d4_interior_family_H04_pos
#print axioms MB27_L48_AllD_T52_Kernel_V1.d4_interior_family_H05_pos
#print axioms MB27_L48_AllD_T52_Kernel_V1.d4_interior_family_H56_pos
#print axioms MB27_L48_AllD_T52_Kernel_V1.d4_interior_family_H45_pos
#print axioms MB27_L48_AllD_T52_Kernel_V1.analytic_tail_integer_thresholds
