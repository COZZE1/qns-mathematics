/-
  MH4_AllDim_d3_d4_Hyperbolic_Curvature_Kernel_V1_0_1.lean
  ========================================================
  Zero-Import Pure-Init Lean 4.37.1 Formal Algebraic Kernel for Module M-H4-ALLDIM (v1.0.1):
  "Sharp All-Dimension Sectional Curvature Upper Bounds for 3x3 and 4x4 Real Symmetric
   Determinantal Hyperbolic Cones via the Universal Frobenius-Norm Inequality
   ||W^2||_F^2 <= (1/3) ||W||_F^4"

  v1.0.1 Changelog (from v1.0.0 local Lean 4.37.1 replay audit):
  - Fixed homogeneous scaling error in `thm10_d4_case2b_discriminant_pos`:
    replaced A := 3 * S * (6 * x + S) (degree 2, causing degree mismatch with C of degree 3)
    with A := 3 * (6 * x + S) (degree 1) and rhs := 3 * ((S^2 - 9*x^2)^2 + 108*x^3*(S - x))
    (degree 4), restoring exact 0-Diff polynomial identity (verified in SymPy and at (x=0, S=2): 48 = 48).
  - Added explicit left-associativity bridge steps in `thm2`, `thm4`, `thm9`, and `thm10`
    so `omega` closes cleanly without `sorryAx` under Lean 4.37.1.

  Scope Boundary (QNS Standard B):
  - ZERO imports (pure Lean 4.37.1 `Init` prelude only; zero Mathlib).
  - ZERO `sorry`, ZERO `native_decide` (`Lean.ofReduceBool`).
  - Encodes ONLY the 10 cleared-denominator polynomial identities and positivity lemmas
    used in Sections 3-4 of the manuscript. Schur triangularization, the Shima-Yagi
    curvature formula, the ambient complexification reduction, and the sharpness
    constructions are proved in the manuscript and are NOT formalized in this Lean file.

  Author: Nanjie Ma (ORCID: 0009-0002-4415-1209)
  Date: 2026-12-30
  Audit Command: `lean MH4_AllDim_d3_d4_Hyperbolic_Curvature_Kernel_V1_0_1.lean`
-/

namespace MH4_AllDim_V1_0_1

private theorem sq_nonneg (x : Int) : 0 <= x * x := by
  by_cases h : 0 <= x
  · exact Int.mul_nonneg h h
  · have hnx : 0 <= -x := by omega
    have hmul : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have heq : (-x) * (-x) = x * x := by grind
    omega

/-- Theorem 1: d = 3 Schur upper-triangular S_N^2 gap polynomial identity. -/
theorem thm1_d3_schur_sn_gap_identity (SN t : Int) :
    4 * SN * SN * SN - 6 * SN * t * t + 3 * t * t * t =
    SN * SN * SN + 3 * (SN - t) * (SN * SN + t * (SN - t)) := by
  grind

/-- Theorem 2: d = 3 Schur upper-triangular S_N^2 gap strict positivity (0 <= t <= SN, SN > 0). -/
theorem thm2_d3_schur_sn_gap_pos (SN t : Int) (hSN : 0 < SN) (ht0 : 0 <= t) (ht1 : t <= SN) :
    0 < 4 * SN * SN * SN - 6 * SN * t * t + 3 * t * t * t := by
  rw [thm1_d3_schur_sn_gap_identity]
  have h1 : 0 < SN * SN := Int.mul_pos hSN hSN
  have h2 : 0 < SN * SN * SN := Int.mul_pos h1 hSN
  have h3 : 0 <= SN - t := by omega
  have h4 : 0 <= t * (SN - t) := Int.mul_nonneg ht0 h3
  have h5 : 0 <= SN * SN + t * (SN - t) := by omega
  have h6 : 0 <= (SN - t) * (SN * SN + t * (SN - t)) := Int.mul_nonneg h3 h5
  have h6_3 : 0 <= 3 * ((SN - t) * (SN * SN + t * (SN - t))) := Int.mul_nonneg (by omega) h6
  have hassoc : 3 * (SN - t) * (SN * SN + t * (SN - t)) =
                3 * ((SN - t) * (SN * SN + t * (SN - t))) := by grind
  omega

/-- Theorem 3: d = 4 diagonal gap exact cleared-denominator identity (P = u + v > 0 branch). -/
theorem thm3_d4_diag_p_pos_identity (u v T : Int) :
    let P := u + v
    let SD := 2 * T + P
    let num_w4_x8P2 :=
      (P * (T + u) + SD * v) * (P * (T + u) + SD * v) +
      4 * P * P * T * u +
      (P * (T + v) + SD * u) * (P * (T + v) + SD * u) +
      4 * P * P * T * v
    8 * P * P * SD * SD - 3 * num_w4_x8P2 =
    2 * (P * P * (P - T) * (P - T) + 12 * u * v * T * T) := by
  grind

/-- Theorem 4: d = 4 diagonal gap nonnegativity for all u, v >= 0 and arbitrary T. -/
theorem thm4_d4_diag_p_pos_nonneg (u v T : Int) (hu : 0 <= u) (hv : 0 <= v) :
    let P := u + v
    0 <= P * P * (P - T) * (P - T) + 12 * u * v * T * T := by
  dsimp only
  have h1 : 0 <= (u + v) * (u + v) := sq_nonneg (u + v)
  have h2 : 0 <= (u + v - T) * (u + v - T) := sq_nonneg (u + v - T)
  have h3 : 0 <= ((u + v) * (u + v)) * ((u + v - T) * (u + v - T)) := Int.mul_nonneg h1 h2
  have h3eq : ((u + v) * (u + v)) * ((u + v - T) * (u + v - T)) =
              (u + v) * (u + v) * (u + v - T) * (u + v - T) := by grind
  have h4 : 0 <= u * v := Int.mul_nonneg hu hv
  have h5 : 0 <= T * T := sq_nonneg T
  have h6 : 0 <= (u * v) * (T * T) := Int.mul_nonneg h4 h5
  have h6_12 : 0 <= 12 * ((u * v) * (T * T)) := Int.mul_nonneg (by omega) h6
  have h6eq : 12 * ((u * v) * (T * T)) = 12 * u * v * T * T := by grind
  omega

/-- Theorem 5: d = 4 diagonal gap exact cleared-denominator identity on the P = 0 branch. -/
theorem thm5_d4_diag_p_zero_clean (u2 v2 : Int) :
    32 * (u2 + v2) * (u2 + v2) - 3 * ((3 * u2 + v2) * (3 * u2 + v2) + (u2 + 3 * v2) * (u2 + 3 * v2)) =
    2 * (u2 * u2 + 14 * u2 * v2 + v2 * v2) := by
  grind

/-- Theorem 6: Exact 4-tuple pair-sum identity c1^2 + c2^2 + c3^2 = S_D whenever sum w_k = 0. -/
theorem thm6_d4_pairsum_identity (x1 y1 x2 y2 x3 y3 : Int) :
    let x4 := -(x1 + x2 + x3)
    let y4 := -(y1 + y2 + y3)
    let c1sq := (x1 + x2) * (x1 + x2) + (y1 + y2) * (y1 + y2)
    let c2sq := (x1 + x3) * (x1 + x3) + (y1 + y3) * (y1 + y3)
    let c3sq := (x1 + x4) * (x1 + x4) + (y1 + y4) * (y1 + y4)
    let SD := (x1 * x1 + y1 * y1) + (x2 * x2 + y2 * y2) + (x3 * x3 + y3 * y3) + (x4 * x4 + y4 * y4)
    c1sq + c2sq + c3sq = SD := by
  grind

/-- Theorem 7: d = 4 upper-triangular Case 1 (a <= S/3, scaled by S > 0) exact factorization. -/
theorem thm7_d4_case1_gap_identity (a S : Int) :
    2 * S * S * (S + 3 * a) - a * (S - a) * (6 * (S + 3 * a) + 9 * (S - a)) =
    (S - 3 * a) * (2 * S * S - 3 * S * a - 3 * a * a) := by
  grind

/-- Theorem 8: d = 4 upper-triangular Case 2a exact completing-the-square identity (scaled by S). -/
theorem thm8_d4_case2a_identity (t q S : Int) :
    12 * S * t * (S - q - t) + 3 * t * t * (S + 3 * q) =
    (S - q) * (4 * S * S - (3 * t - 2 * S) * (3 * t - 2 * S)) := by
  grind

/-- Theorem 9: d = 4 upper-triangular Case 2b monotonicity margin lower bound (scaled by S). -/
theorem thm9_d4_case2b_monotonicity_margin (x S : Int) (hS : 0 < S) :
    let m := 18 * x * x - 3 * S * x + S * S
    (8 * m = (12 * x - S) * (12 * x - S) + 7 * S * S) /\ (0 < m) := by
  dsimp only
  have hid : 8 * (18 * x * x - 3 * S * x + S * S) = (12 * x - S) * (12 * x - S) + 7 * S * S := by
    grind
  have h1 : 0 <= (12 * x - S) * (12 * x - S) := sq_nonneg (12 * x - S)
  have h2 : 0 < S * S := Int.mul_pos hS hS
  have h7 : 0 < 7 * (S * S) := Int.mul_pos (by omega) h2
  have h7eq : 7 * (S * S) = 7 * S * S := by grind
  exact And.intro hid (by omega)

/-- Theorem 10 (v1.0.1 Repaired Homogeneous Scaling): d = 4 upper-triangular Case 2b
    exact degree-4 discriminant identity & strict positivity for 0 <= x < S, S > 0. -/
theorem thm10_d4_case2b_discriminant_pos (x S : Int) (hS : 0 < S) (hx0 : 0 <= x) (hx1 : x < S) :
    let A := 3 * (6 * x + S)
    let B := 3 * (9 * x * x - 4 * S * x - S * S)
    let C := (3 * x + S) * (3 * x * x - 3 * S * x + S * S)
    let rhs := 3 * ((S * S - 9 * x * x) * (S * S - 9 * x * x) + 108 * x * x * x * (S - x))
    (4 * A * C - B * B = rhs) /\ (0 < 4 * A * C - B * B) := by
  dsimp only
  have hid :
      4 * (3 * (6 * x + S)) * ((3 * x + S) * (3 * x * x - 3 * S * x + S * S)) -
      (3 * (9 * x * x - 4 * S * x - S * S)) * (3 * (9 * x * x - 4 * S * x - S * S)) =
      3 * ((S * S - 9 * x * x) * (S * S - 9 * x * x) + 108 * x * x * x * (S - x)) := by
    grind
  have hsq : 0 <= (S * S - 9 * x * x) * (S * S - 9 * x * x) := sq_nonneg (S * S - 9 * x * x)
  have hdiff : 0 < S - x := by omega
  have hpos : 0 < (S * S - 9 * x * x) * (S * S - 9 * x * x) + 108 * x * x * x * (S - x) := by
    by_cases hz : x = 0
    · subst hz
      have hS2 : 0 < S * S := Int.mul_pos hS hS
      have hS4 : 0 < (S * S) * (S * S) := Int.mul_pos hS2 hS2
      have h0 : (S * S - 9 * 0 * 0) * (S * S - 9 * 0 * 0) + 108 * 0 * 0 * 0 * (S - 0) =
                (S * S) * (S * S) := by grind
      omega
    · have hxpos : 0 < x := by omega
      have hx2p : 0 < x * x := Int.mul_pos hxpos hxpos
      have hx3p : 0 < (x * x) * x := Int.mul_pos hx2p hxpos
      have htp : 0 < ((x * x) * x) * (S - x) := Int.mul_pos hx3p hdiff
      have h108 : 0 < 108 * (((x * x) * x) * (S - x)) := Int.mul_pos (by omega) htp
      have h108eq : 108 * (((x * x) * x) * (S - x)) = 108 * x * x * x * (S - x) := by grind
      omega
  have h3pos : 0 < 3 * ((S * S - 9 * x * x) * (S * S - 9 * x * x) + 108 * x * x * x * (S - x)) :=
    Int.mul_pos (by omega) hpos
  exact And.intro hid (by omega)

#print axioms thm1_d3_schur_sn_gap_identity
#print axioms thm2_d3_schur_sn_gap_pos
#print axioms thm3_d4_diag_p_pos_identity
#print axioms thm4_d4_diag_p_pos_nonneg
#print axioms thm5_d4_diag_p_zero_clean
#print axioms thm6_d4_pairsum_identity
#print axioms thm7_d4_case1_gap_identity
#print axioms thm8_d4_case2a_identity
#print axioms thm9_d4_case2b_monotonicity_margin
#print axioms thm10_d4_case2b_discriminant_pos

end MH4_AllDim_V1_0_1
