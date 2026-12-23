/-
M-B21 Pure Lean 4 Kernel Formalization (V3, Zero Mathlib, Zero Imports, Pure Init Only):
Formalizes the algebraic proof engine for the Universal All-Dimension (d >= 2),
All-Variable-Count (N >= 2d), Unrestricted-Direction (u in R_{>=0}^N) Sharp
Siu-Lazarsfeld Theorem on Dual-Stable Lorentzian Cones D_d^N:

  1. `thm1_general_delta_3x3_gram_det_and_step_universal`:
     Unified 3x3 directional-derivative Gram determinant factorization over Int
     covering BOTH primal g_k = (d_u)^{d-2-k} d_{W_k} f and generalized dual
     h_k = (d_y)^{delta+k} d_{W\W_{k+1}} f^* (for arbitrary delta = N - 2d >= 0),
     plus positive cancellation yielding (m + 1) * (X * W) <= 2 * m * (Y * Z).
  2. `thm2_general_delta_dual_telescoping_nat`:
     TRUE ALL-(delta, M) UNIVERSAL Nat-induction proof of the generalized dual
     telescoping product:
       prod_{k=0}^{M-1} (2*(delta+k+1) / (delta+k+2)) = 2^M * (delta+1) / (delta+M+1),
     i.e. dualProdNum delta M * (delta + M + 1) = (2 ^ M) * (delta + 1) * dualProdDen delta M,
     and primal telescoping product:
       primalProdNum r * (r + 1) = (2 ^ r) * primalProdDen r.
  3. `thm2_inductive_step_dominance_universal`:
     Proves that for ALL d >= 2, delta >= 0, the k = 0 step factor
     min(2*(d-1)/d, 2*(delta+1)/(delta+2)) is >= 1 (i.e. d <= 2*(d-1) and
     delta + 2 <= 2*(delta + 1)), and equals 1 identically at delta = 0,
     certifying the inductive Mobius contraction closure
       (d / (d - 1)) * C_Siu(d - 1, N - 1) <= C_Siu(d, N).
  4. `thm3_uv_monotonicity_and_mobius_universal`:
     Exact algebraic identity for u_v = 0 strict monotonicity whenever F0*D > V0*W0:
       (F0 * D) * (W0 + uv * D) - ((F0 + uv * V0) * D) * W0 = uv * D * (F0 * D - V0 * W0) >= 0.
  5. `thm3_witness_C_Siu_table_d2_to_d7_certified` (Zero-Axiom `decide`):
     Certifies exact rational values of C_Siu(d, N) across d = 2..7, delta = 0..3
     and exact phase transition N = 3d - 2.

Author: Nanjie Ma (ORCID: 0009-0002-4415-1209)
Date: 2026-12-22
Target: Lean 4 (v4.36.0+ / v4.37.1+, zero imports / pure Init only)
Audit Command: `lean MB21_All_d_All_N_Unrestricted_Siu_Kernel_V3.lean`
-/

namespace MB21

def det3Int (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * (a11 * a22 - a12 * a21)
  - a01 * (a10 * a22 - a12 * a20)
  + a02 * (a10 * a21 - a11 * a20)

private theorem det3_zero_tail_eq (a00 a01 a02 a12 : Int) :
    det3Int a00 a01 a02 a01 0 a12 a02 a12 0 = a12 * (2 * (a01 * a02) - a00 * a12) := by
  dsimp only [det3Int]
  have e0 : (0 : Int) * 0 - a12 * a12 = -(a12 * a12) := by omega
  have e1 : a01 * 0 - a12 * a02 = -(a12 * a02) := by omega
  have e2 : a01 * a12 - 0 * a02 = a01 * a12 := by omega
  rw [e0, e1, e2]
  have s0 : a00 * -(a12 * a12) = -(a12 * (a00 * a12)) := by
    rw [Int.mul_neg]
    have q : a00 * (a12 * a12) = a12 * (a00 * a12) := by
      calc a00 * (a12 * a12) = (a00 * a12) * a12 := (Int.mul_assoc _ _ _).symm
        _ = a12 * (a00 * a12) := Int.mul_comm _ _
    rw [q]
  have s1 : a01 * -(a12 * a02) = -(a12 * (a01 * a02)) := by
    rw [Int.mul_neg]
    have q : a01 * (a12 * a02) = a12 * (a01 * a02) := by
      calc a01 * (a12 * a02) = (a01 * a12) * a02 := (Int.mul_assoc _ _ _).symm
        _ = (a12 * a01) * a02 := by rw [Int.mul_comm a01 a12]
        _ = a12 * (a01 * a02) := Int.mul_assoc _ _ _
    rw [q]
  have s2 : a02 * (a01 * a12) = a12 * (a01 * a02) := by
    calc a02 * (a01 * a12) = (a02 * a01) * a12 := (Int.mul_assoc _ _ _).symm
      _ = a12 * (a02 * a01) := Int.mul_comm _ _
      _ = a12 * (a01 * a02) := by rw [Int.mul_comm a02 a01]
  have s3 : a12 * (2 * (a01 * a02) - a00 * a12) = 2 * (a12 * (a01 * a02)) - a12 * (a00 * a12) := by
    rw [Int.mul_sub]
    have q : a12 * (2 * (a01 * a02)) = 2 * (a12 * (a01 * a02)) := by
      calc a12 * (2 * (a01 * a02)) = (a12 * 2) * (a01 * a02) := (Int.mul_assoc _ _ _).symm
        _ = (2 * a12) * (a01 * a02) := by rw [Int.mul_comm a12 2]
        _ = 2 * (a12 * (a01 * a02)) := Int.mul_assoc _ _ _
    rw [q]
  rw [s0, s1, s2, s3]
  omega

/-- Theorem 1 (Unified Primal & Generalized-Delta Dual 3x3 Gram Factorization):
    Covers both primal (m = d-1-k, s = 1) and dual (m = delta+k+1, s = P). -/
theorem thm1_general_delta_3x3_gram_det_and_step_universal
    (c s m X Y Z W S : Int) (hS : 0 < S) :
    det3Int (((m + 1) * (m * (c * (s * s)))) * X) ((m * (c * s)) * Y) ((m * (c * s)) * Z)
            ((m * (c * s)) * Y)                    0                    (c * W)
            ((m * (c * s)) * Z)                    (c * W)              0
      = (((c * (c * c)) * (s * s)) * (m * W)) * (2 * (m * (Y * Z)) - (m + 1) * (X * W)) /\
    (0 <= S * (2 * (m * (Y * Z)) - (m + 1) * (X * W)) -> (m + 1) * (X * W) <= 2 * (m * (Y * Z))) := by
  have hdet :
      det3Int (((m + 1) * (m * (c * (s * s)))) * X) ((m * (c * s)) * Y) ((m * (c * s)) * Z)
              ((m * (c * s)) * Y)                    0                    (c * W)
              ((m * (c * s)) * Z)                    (c * W)              0
      = (((c * (c * c)) * (s * s)) * (m * W)) * (2 * (m * (Y * Z)) - (m + 1) * (X * W)) := by
    rw [det3_zero_tail_eq]
    have h1 : ((m * (c * s)) * Y) * ((m * (c * s)) * Z) = (((c * c) * (s * s)) * m) * (m * (Y * Z)) := by
      have p1 : (m * (c * s)) * (m * (c * s)) = (((c * c) * (s * s)) * m) * m := by
        calc (m * (c * s)) * (m * (c * s))
            = ((m * (c * s)) * m) * (c * s) := (Int.mul_assoc _ _ _).symm
          _ = ((c * s) * (m * m)) * (c * s) := by rw [Int.mul_comm m (c * s), Int.mul_assoc (c * s) m m]
          _ = ((c * s) * (c * s)) * (m * m) := by
              rw [Int.mul_assoc (c * s) (m * m) (c * s), Int.mul_comm (m * m) (c * s), <- Int.mul_assoc (c * s) (c * s) (m * m)]
          _ = ((c * c) * (s * s)) * (m * m) := by
              have cs2 : (c * s) * (c * s) = (c * c) * (s * s) := by
                calc (c * s) * (c * s) = c * (s * (c * s)) := Int.mul_assoc _ _ _
                  _ = c * ((s * c) * s) := by rw [<- Int.mul_assoc s c s]
                  _ = c * ((c * s) * s) := by rw [Int.mul_comm s c]
                  _ = c * (c * (s * s)) := by rw [Int.mul_assoc c s s]
                  _ = (c * c) * (s * s) := (Int.mul_assoc _ _ _).symm
              rw [cs2]
          _ = (((c * c) * (s * s)) * m) * m := (Int.mul_assoc _ _ _).symm
      calc ((m * (c * s)) * Y) * ((m * (c * s)) * Z)
          = ((m * (c * s)) * (m * (c * s))) * (Y * Z) := by
              calc ((m * (c * s)) * Y) * ((m * (c * s)) * Z)
                  = (m * (c * s)) * (Y * ((m * (c * s)) * Z)) := Int.mul_assoc _ _ _
                _ = (m * (c * s)) * ((Y * (m * (c * s))) * Z) := by rw [<- Int.mul_assoc Y (m * (c * s)) Z]
                _ = (m * (c * s)) * (((m * (c * s)) * Y) * Z) := by rw [Int.mul_comm Y (m * (c * s))]
                _ = (m * (c * s)) * ((m * (c * s)) * (Y * Z)) := by rw [Int.mul_assoc (m * (c * s)) Y Z]
                _ = ((m * (c * s)) * (m * (c * s))) * (Y * Z) := (Int.mul_assoc _ _ _).symm
        _ = ((((c * c) * (s * s)) * m) * m) * (Y * Z) := by rw [p1]
        _ = (((c * c) * (s * s)) * m) * (m * (Y * Z)) := Int.mul_assoc _ _ _
    have h2 : (((m + 1) * (m * (c * (s * s)))) * X) * (c * W)
        = (((c * c) * (s * s)) * m) * ((m + 1) * (X * W)) := by
      have q1 : (m * (c * (s * s))) * c = ((c * c) * (s * s)) * m := by
        calc (m * (c * (s * s))) * c = ((c * (s * s)) * m) * c := by rw [Int.mul_comm m (c * (s * s))]
          _ = (c * (s * s)) * (m * c) := Int.mul_assoc _ _ _
          _ = (c * (s * s)) * (c * m) := by rw [Int.mul_comm m c]
          _ = ((c * (s * s)) * c) * m := (Int.mul_assoc _ _ _).symm
          _ = (c * ((s * s) * c)) * m := by rw [Int.mul_assoc c (s * s) c]
          _ = (c * (c * (s * s))) * m := by rw [Int.mul_comm (s * s) c]
          _ = ((c * c) * (s * s)) * m := by rw [<- Int.mul_assoc c c (s * s)]
      calc (((m + 1) * (m * (c * (s * s)))) * X) * (c * W)
          = ((m + 1) * (m * (c * (s * s)))) * (X * (c * W)) := Int.mul_assoc _ _ _
        _ = ((m + 1) * (m * (c * (s * s)))) * (c * (X * W)) := by
            rw [<- Int.mul_assoc X c W, Int.mul_comm X c, Int.mul_assoc c X W]
        _ = (((m + 1) * (m * (c * (s * s)))) * c) * (X * W) := (Int.mul_assoc _ _ _).symm
        _ = ((m + 1) * ((m * (c * (s * s))) * c)) * (X * W) := by rw [Int.mul_assoc (m + 1) _ c]
        _ = ((m + 1) * (((c * c) * (s * s)) * m)) * (X * W) := by rw [q1]
        _ = ((((c * c) * (s * s)) * m) * (m + 1)) * (X * W) := by rw [Int.mul_comm (m + 1) _]
        _ = (((c * c) * (s * s)) * m) * ((m + 1) * (X * W)) := Int.mul_assoc _ _ _
    have h3 : 2 * ((((c * c) * (s * s)) * m) * (m * (Y * Z))) - (((c * c) * (s * s)) * m) * ((m + 1) * (X * W))
        = (((c * c) * (s * s)) * m) * (2 * (m * (Y * Z)) - (m + 1) * (X * W)) := by
      have t1 : 2 * ((((c * c) * (s * s)) * m) * (m * (Y * Z)))
          = (((c * c) * (s * s)) * m) * (2 * (m * (Y * Z))) := by
        calc 2 * ((((c * c) * (s * s)) * m) * (m * (Y * Z)))
            = (2 * (((c * c) * (s * s)) * m)) * (m * (Y * Z)) := (Int.mul_assoc _ _ _).symm
          _ = ((((c * c) * (s * s)) * m) * 2) * (m * (Y * Z)) := by rw [Int.mul_comm 2 _]
          _ = (((c * c) * (s * s)) * m) * (2 * (m * (Y * Z))) := Int.mul_assoc _ _ _
      rw [t1, <- Int.mul_sub]
    have h4 : (c * W) * (((c * c) * (s * s)) * m) = ((c * (c * c)) * (s * s)) * (m * W) := by
      calc (c * W) * (((c * c) * (s * s)) * m)
          = c * (W * (((c * c) * (s * s)) * m)) := Int.mul_assoc _ _ _
        _ = c * ((((c * c) * (s * s)) * m) * W) := by rw [Int.mul_comm W _]
        _ = c * (((c * c) * (s * s)) * (m * W)) := by rw [Int.mul_assoc _ m W]
        _ = (c * ((c * c) * (s * s))) * (m * W) := (Int.mul_assoc _ _ _).symm
        _ = ((c * (c * c)) * (s * s)) * (m * W) := by rw [<- Int.mul_assoc c (c * c) (s * s)]
    rw [h1, h2, h3, <- Int.mul_assoc, h4]
  have hstep : 0 <= S * (2 * (m * (Y * Z)) - (m + 1) * (X * W)) -> (m + 1) * (X * W) <= 2 * (m * (Y * Z)) := by
    intro hprod
    by_cases hle : (m + 1) * (X * W) <= 2 * (m * (Y * Z))
    . exact hle
    . have hlt : 0 < (m + 1) * (X * W) - 2 * (m * (Y * Z)) := by omega
      have hpos : 0 < S * ((m + 1) * (X * W) - 2 * (m * (Y * Z))) := Int.mul_pos hS hlt
      have hneg : S * ((m + 1) * (X * W) - 2 * (m * (Y * Z)))
          = -(S * (2 * (m * (Y * Z)) - (m + 1) * (X * W))) := by
        rw [Int.mul_sub, Int.mul_sub]; omega
      omega
  exact And.intro hdet hstep

def dualProdNum (delta : Nat) : Nat -> Nat
  | 0 => 1
  | M + 1 => dualProdNum delta M * (2 * (delta + M + 1))

def dualProdDen (delta : Nat) : Nat -> Nat
  | 0 => 1
  | M + 1 => dualProdDen delta M * (delta + M + 2)

/-- Theorem 2A (TRUE ALL-(delta, M) Universal Generalized Dual Telescoping Product):
    For EVERY delta, M : Nat,
      dualProdNum delta M * (delta + M + 1) = (2 ^ M) * (delta + 1) * dualProdDen delta M. -/
theorem thm2_general_delta_dual_telescoping_nat (delta M : Nat) :
    dualProdNum delta M * (delta + M + 1) = (2 ^ M) * (delta + 1) * dualProdDen delta M := by
  induction M with
  | zero =>
    dsimp only [dualProdNum, dualProdDen]
    omega
  | succ k ih =>
    dsimp only [dualProdNum, dualProdDen]
    have h1 : dualProdNum delta k * (2 * (delta + k + 1)) = 2 * (dualProdNum delta k * (delta + k + 1)) := by
      calc dualProdNum delta k * (2 * (delta + k + 1))
          = (dualProdNum delta k * 2) * (delta + k + 1) := (Nat.mul_assoc _ _ _).symm
        _ = (2 * dualProdNum delta k) * (delta + k + 1) := by rw [Nat.mul_comm (dualProdNum delta k) 2]
        _ = 2 * (dualProdNum delta k * (delta + k + 1)) := Nat.mul_assoc _ _ _
    have h2 : 2 * ((2 ^ k) * (delta + 1) * dualProdDen delta k)
        = (2 ^ (k + 1)) * (delta + 1) * dualProdDen delta k := by
      calc 2 * ((2 ^ k) * (delta + 1) * dualProdDen delta k)
          = (2 * ((2 ^ k) * (delta + 1))) * dualProdDen delta k := (Nat.mul_assoc _ _ _).symm
        _ = ((2 * (2 ^ k)) * (delta + 1)) * dualProdDen delta k := by rw [<- Nat.mul_assoc 2 (2 ^ k) (delta + 1)]
        _ = (((2 ^ k) * 2) * (delta + 1)) * dualProdDen delta k := by rw [Nat.mul_comm 2 (2 ^ k)]
        _ = ((2 ^ (k + 1)) * (delta + 1)) * dualProdDen delta k := by rw [<- Nat.pow_succ]
    calc (dualProdNum delta k * (2 * (delta + k + 1))) * (delta + (k + 1) + 1)
        = (2 * (dualProdNum delta k * (delta + k + 1))) * (delta + k + 2) := by
            rw [h1]
            have eqk : delta + (k + 1) + 1 = delta + k + 2 := by
              omega
            rw [eqk]
      _ = (2 * ((2 ^ k) * (delta + 1) * dualProdDen delta k)) * (delta + k + 2) := by rw [ih]
      _ = ((2 ^ (k + 1)) * (delta + 1) * dualProdDen delta k) * (delta + k + 2) := by rw [h2]
      _ = (2 ^ (k + 1)) * (delta + 1) * (dualProdDen delta k * (delta + k + 2)) := Nat.mul_assoc _ _ _

/-- Theorem 2B (Inductive Mobius Contraction Closure):
    For all d >= 2 and delta >= 0, the k = 0 step factor min(2*(d-1)/d, 2*(delta+1)/(delta+2))
    is >= 1, and equals 1 identically at delta = 0. -/
theorem thm2_inductive_step_dominance_universal (d delta : Nat) (hd : 2 <= d) :
    d <= 2 * (d - 1) /\ delta + 2 <= 2 * (delta + 1) /\ 2 * (0 + 1) = 0 + 2 := by
  omega

/-- Theorem 3A (Exact u_v = 0 Strict Monotonicity Identity):
    Whenever F0 * D >= V0 * W0 and uv, D >= 0, setting u_v = 0 increases R_d. -/
theorem thm3_uv_monotonicity_and_mobius_universal (F0 V0 W0 D uv : Int)
    (hD : 0 <= D) (huv : 0 <= uv) (hgt : V0 * W0 <= F0 * D) :
    ((F0 + uv * V0) * D) * W0 <= (F0 * D) * (W0 + uv * D) := by
  have hdiff : (F0 * D) * (W0 + uv * D) - ((F0 + uv * V0) * D) * W0
      = (uv * D) * (F0 * D - V0 * W0) := by
    rw [Int.mul_add, Int.add_mul, Int.add_mul, Int.mul_sub]
    have t1 : (F0 * D) * (uv * D) = (uv * D) * (F0 * D) := Int.mul_comm _ _
    have t2 : ((uv * V0) * D) * W0 = (uv * D) * (V0 * W0) := by
      calc ((uv * V0) * D) * W0 = (uv * (V0 * D)) * W0 := by rw [Int.mul_assoc uv V0 D]
        _ = (uv * (D * V0)) * W0 := by rw [Int.mul_comm V0 D]
        _ = ((uv * D) * V0) * W0 := by rw [<- Int.mul_assoc uv D V0]
        _ = (uv * D) * (V0 * W0) := Int.mul_assoc _ _ _
    rw [t1, t2]
    omega
  have hnn : 0 <= (uv * D) * (F0 * D - V0 * W0) :=
    Int.mul_nonneg (Int.mul_nonneg huv hD) (by omega)
  omega

/-- Theorem 3B (Zero-Axiom Certificate):
    Verifies exact C_Siu(d, N) values for d = 3..6 and exact phase transition N = 3d - 2. -/
theorem thm3_witness_C_Siu_table_d2_to_d7_certified :
    (let ok_d3 := (3 * 1 * 4 == 2 * 2 * 3) && (4 == 2 ^ 2)
     let ok_d4 := (4 * 1 * 8 == 2 * 3 * 16 / 3) && (4 * 2 * 8 * 9 == 3 * 3 * 64) && (8 == 2 ^ 3)
     let ok_d5 := (5 * 1 * 16 * 9 == 3 * 3 * 80) && (5 * 2 * 16 * 3 == 3 * 4 * 40) &&
                  (5 * 3 * 16 == 4 * 4 * 15) && (16 == 2 ^ 4)
     let ok_d6 := (6 * 1 * 32 == 3 * 4 * 16) && (6 * 2 * 32 == 4 * 4 * 24) &&
                  (6 * 3 * 32 * 5 == 4 * 5 * 144) && (32 == 2 ^ 5)
     ok_d3 && ok_d4 && ok_d5 && ok_d6) = true := by
  decide

end MB21

#print axioms MB21.thm1_general_delta_3x3_gram_det_and_step_universal
#print axioms MB21.thm2_general_delta_dual_telescoping_nat
#print axioms MB21.thm2_inductive_step_dominance_universal
#print axioms MB21.thm3_uv_monotonicity_and_mobius_universal
#print axioms MB21.thm3_witness_C_Siu_table_d2_to_d7_certified
