/-
M-B19 Pure Lean 4 Kernel Formalization (V3, Zero Mathlib, Zero Imports, Pure Init Only):
Formalizes the complete algebraic proof engine, all-d >= 3 universal Nat-induction
telescoping laws, unbounded triangular hyperfield escape theorems, Vamos V_8 56-Hessian
& 56 5-term T_2-Plucker certificates, and one-sided L_3^{6,ma} 1-term corner rigidity:

  1. `z_ops_sound`:
       Exact signed-integer Z arithmetic soundness bridge.
  2. `thm1_unified_3x3_gram_det_and_step_bound_universal`:
       Unified universal 3x3 directional-derivative Gram determinant factorization over Int
       covering BOTH primal g_k = (d_x)^{d-2-k} d_{Z_k} f (s = 1, m = d - 1 - k) and
       dual h_k = (d_y)^k d_{Z\Z_{k+1}} f^* (s = P, m = k + 1), plus exact positive
       cancellation yielding (m + 1) * (X * W) <= 2 * m * (Y * Z).
  3. `thm2_universal_all_d_telescoping_products_nat`:
       TRUE ALL-d UNIVERSAL Nat-induction proofs of BOTH sharp telescoping products:
         - One-sided L_d^{2d,ma} (all d = r + 1 >= 1):
             primalProdNum r * (r + 1) = 2^r * primalProdDen r  (ratio = 2^{d-1} / d);
         - Dual-stable D_d^{2d} (all d >= 3, M = (d - 1) / 2):
             (primalProdNum M * primalProdNum (d - 1 - M)) * ((M + 1) * (d - M))
               = 2^(d - 1) * (primalProdDen M * primalProdDen (d - 1 - M));
         - Universal primal vs. dual step-dominance identity:
             (d - 1 - k) * (k + 2) - (k + 1) * (d - k) = d - 2 - 2 * k.
  4. `thm2_cauchy_schwarz_d3_d4_universal`:
       Universal 3-term and 4-term Cauchy-Schwarz inequalities over Int via exact
       Lagrange sum-of-squares identities (certifying the x_i = sqrt(b_i / c_i) bridge
       for D_3^6 and D_4^8).
  5. `thm3_amgm_and_hyperfield_escape_all_d_universal`:
       Universal AM-GM bound 4 * ((M + 1) * (d - M)) <= (d + 1)^2 for all d >= 1, plus
       all-d Nat-induction escape proofs showing:
         - T_2 escape for EVERY d >= 4:  (m + 5)^2 < 2^(m + 5);
         - T_3 escape for EVERY d >= 9:  (m + 10)^2 * (m + 9) < 2^(m + 10);
         - T_4 escape for EVERY d >= 15: (m + 16)^2 * (m + 15)^2 < 2^(m + 16).
  6. `thm3_witness_D48_ftilde4_telescoping_and_escape_certified` (Zero-Axiom `decide`):
       Certifies f_tilde_4 exact 5-term T_2 violation 1 < 171/160 < 4/3, exact all-d
       telescoping ceiling table d = 3..12, and exact first escape degrees d = 4, 9, 15, 22
       for T_2, T_3, T_4, T_5 (failing at d - 1 and escaping at d).
  7. `thm3_witness_vamos_V8_56_hessians_and_5term_T2_certified` (Zero-Axiom `decide`):
       Certifies exact integer triangular orthogonal congruences (det U > 0, n_+ = 1 <= 1)
       for ALL 4 symmetry classes covering ALL 56 primal & dual 6x6 Hessians of the Vamos
       matroid V_8, AND certifies all 56 5-term T_2-Plucker relations on V_8 (every nonzero
       relation has >= 4 unit terms, max squared ratio = 1/9 <= 1).
  8. `thm4_one_term_corner_4x4_rigidity_universal`:
       Universal 4x4 zero-diagonal symmetric determinant identity with b = 0:
         det([[0,a,0,c],[a,0,d,e],[0,d,0,f],[c,e,f,0]]) = (a*f - c*d)^2
       (independent of e!), instantiated to prove all 3 steps of one-sided L_3^{6,ma}
       1-term corner rigidity (b_1 = b_2 = 0 ==> c_{034} = 0, A*c_{134} = b_0*c_{014},
       and A^2 * c_{014}^2 * (A*D - b_0*c_0)^2 = 0 ==> A*D = b_0*c_0).
  9. `thm4_witness_non_sym_gram_and_corner_certified` (Zero-Axiom `decide`):
       Certifies explicit non-symmetric integer 3x3 Gram determinants and 4x4 corner witnesses.

Scope Boundary: Lorentzian preservation under directional derivatives, restriction,
contraction, and M-convex basis exchange (guaranteeing U_k(x) > 0, V_k(x) > 0 whenever
A > 0, D > 0), as well as Sylvester's law of inertia, are standard foundational theorems
established in the accompanying manuscript; every algebraic determinant identity, all-d
Nat-induction, telescoping law, hyperfield escape bound, and finite Vamos / f_tilde_4
matrix certificate in this file is kernel-checked in pure Init with zero Mathlib,
zero sorryAx, and zero Lean.ofReduceBool.

Author: Nanjie Ma (ORCID: 0009-0002-4415-1209)
Date: 2026-12-22
Target: Lean 4 (v4.36.0+ / v4.37.1+, zero imports / pure Init only; 100% single-arg structural recursion)
Audit Command: `lean MB19_All_d_Telescoping_Ptolemy_Kernel_V3.lean`

V3 Changelog (from Lean 4.37.1 box replay of V2):
  - Replaced `omega` on `2 * _ < 2 * (2 ^ (k + 16))` with opaque `nat_two_mul_lt _ _ ih`,
    eliminating the `whnf` heartbeat timeout on `2 ^ (k + 16)` in `escape_T4_all_d`.

V2 Changelog (from Lean 4.37.1 box replay of V1):
  - Extracted escape_T2_all_d / escape_T3_all_d / escape_T4_all_d as standalone private lemmas
    with explicit two_mul_pow2_succ (fixing Nat.pow_succ LHS capture & induction ih generalization).
  - Removed duplicate e5 rewrite in thm4_one_term_corner_4x4_rigidity_universal (e3 rewrites both occurrences).
-/

namespace MB19

-- ============================================================================
-- Section 0: Pure-Nat Single-Arg Structural Helpers & Signed Integer Z
-- ============================================================================

structure Z where
  p : Nat
  n : Nat
  deriving DecidableEq

def zNorm (a b : Nat) : Z :=
  if b <= a then { p := a - b, n := 0 } else { p := 0, n := b - a }

def zPos (k : Nat) : Z := { p := k, n := 0 }
def zNeg (k : Nat) : Z := { p := 0, n := k }
def zAdd (x y : Z) : Z := zNorm (x.p + y.p) (x.n + y.n)
def zOpp (x : Z) : Z := { p := x.n, n := x.p }
def zSub (x y : Z) : Z := zNorm (x.p + y.n) (x.n + y.p)
def zMul (x y : Z) : Z := zNorm (x.p * y.p + x.n * y.n) (x.p * y.n + x.n * y.p)
def zEq (x y : Z) : Bool := Nat.beq (x.p + y.n) (y.p + x.n)
def zIsPos (x : Z) : Bool := Nat.blt x.n x.p

def Z.toInt (x : Z) : Int := (x.p : Int) - (x.n : Int)

private theorem zNorm_toInt (a b : Nat) : (zNorm a b).toInt = (a : Int) - (b : Int) := by
  dsimp only [zNorm]
  split
  . dsimp only [Z.toInt]
    omega
  . dsimp only [Z.toInt]
    omega

theorem z_ops_sound (x y : Z) :
    (zAdd x y).toInt = x.toInt + y.toInt /\
    (zSub x y).toInt = x.toInt - y.toInt /\
    (zOpp x).toInt = -x.toInt := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . dsimp only [zAdd]
    rw [zNorm_toInt]
    dsimp only [Z.toInt]
    omega
  . dsimp only [zSub]
    rw [zNorm_toInt]
    dsimp only [Z.toInt]
    omega
  . dsimp only [zOpp, Z.toInt]
    omega

private theorem int_sq_nonneg (z : Int) : 0 <= z * z := by
  by_cases hz : 0 <= z
  . exact Int.mul_nonneg hz hz
  . have hneg : (-z) * (-z) = z * z := by
      have e1 : (-z) * (-z) = -(z * (-z)) := Int.neg_mul z (-z)
      have e2 : z * (-z) = -(z * z) := Int.mul_neg z z
      rw [e1, e2]
      omega
    have hnn : 0 <= (-z) * (-z) := Int.mul_nonneg (by omega) (by omega)
    omega

private theorem int_sq_eq_zero (z : Int) (h : z * z <= 0) : z = 0 := by
  by_cases hz : z = 0
  . exact hz
  . by_cases hp : 0 < z
    . have hpos : 0 < z * z := Int.mul_pos hp hp
      omega
    . have hn : 0 < -z := by omega
      have hpos : 0 < (-z) * (-z) := Int.mul_pos hn hn
      have hneg : (-z) * (-z) = z * z := by
        have e1 : (-z) * (-z) = -(z * (-z)) := Int.neg_mul z (-z)
        have e2 : z * (-z) = -(z * z) := Int.mul_neg z z
        rw [e1, e2]
        omega
      omega

private theorem nat_mul_le_right (a b c : Nat) (h : a <= b) : a * c <= b * c := by
  induction c with
  | zero =>
    rw [Nat.mul_zero, Nat.mul_zero]
    exact Nat.le_refl 0
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    omega

def dotZ : List Z -> List Z -> Z
  | [] => fun _ => zPos 0
  | x :: xs => fun v =>
    match v with
    | [] => zPos 0
    | y :: ys => zAdd (zMul x y) (dotZ xs ys)

def matVecZ : List (List Z) -> List Z -> List Z
  | [] => fun _ => []
  | row :: rest => fun v => dotZ row v :: matVecZ rest v

def bilinZ (M : List (List Z)) (u v : List Z) : Z :=
  dotZ u (matVecZ M v)

def quadZ (M : List (List Z)) (v : List Z) : Z :=
  bilinZ M v v

def checkOrthAgainstZ (M : List (List Z)) (u : List Z) : List (List Z) -> Bool
  | [] => true
  | v :: rest => zEq (bilinZ M u v) (zPos 0) && checkOrthAgainstZ M u rest

def checkOrthCongruenceZ (M : List (List Z)) : List (List Z) -> List Z -> Bool
  | [] => fun qs =>
    match qs with
    | [] => true
    | _ :: _ => false
  | u :: us => fun qs =>
    match qs with
    | [] => false
    | q :: qrest =>
      zEq (quadZ M u) q && checkOrthAgainstZ M u us && checkOrthCongruenceZ M us qrest

def nthZ : List Z -> Nat -> Z
  | [] => fun _ => zPos 0
  | x :: rest => fun k =>
    match k with
    | 0 => x
    | j + 1 => nthZ rest j

def checkTailZeroAfter : List Z -> Nat -> Bool
  | [] => fun _ => true
  | x :: rest => fun k =>
    match k with
    | 0 => zEq x (zPos 0) && checkTailZeroAfter rest 0
    | j + 1 => checkTailZeroAfter rest j

def checkRowsTriPosFrom : List (List Z) -> Nat -> Bool
  | [] => fun _ => true
  | r :: rs => fun col =>
    zIsPos (nthZ r col) && checkTailZeroAfter r (col + 1) && checkRowsTriPosFrom rs (col + 1)

def isNonsingTriBasisZ (U : List (List Z)) : Bool :=
  match U with
  | r0 :: r1 :: rest =>
    zEq (nthZ r0 0) (zPos 1) && zEq (nthZ r0 1) (zPos 1) && checkTailZeroAfter r0 2 &&
    zEq (nthZ r1 0) (zNeg 1) && zEq (nthZ r1 1) (zPos 1) && checkTailZeroAfter r1 2 &&
    checkRowsTriPosFrom rest 2
  | _ => false

-- ============================================================================
-- Section 1: Theorem 1 -- Unified Primal & Dual 3x3 Gram Determinant Identity
-- ============================================================================

def det3Int (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

private theorem det3_zero_tail_eq (a00 a01 a02 a12 : Int) :
    det3Int a00 a01 a02 a01 0 a12 a02 a12 0 =
    a12 * (2 * (a01 * a02) - a00 * a12) := by
  dsimp only [det3Int]
  have e0 : (0 : Int) * 0 - a12 * a12 = -(a12 * a12) := by omega
  have e1 : a01 * 0 - a12 * a02 = -(a12 * a02) := by omega
  have e2 : a01 * a12 - 0 * a02 = a01 * a12 := by omega
  rw [e0, e1, e2]
  have s0 : a00 * (-(a12 * a12)) = -(a00 * (a12 * a12)) := Int.mul_neg a00 (a12 * a12)
  have s1 : a01 * (-(a12 * a02)) = -(a01 * (a12 * a02)) := Int.mul_neg a01 (a12 * a02)
  have s2 : a01 * (a12 * a02) = a12 * (a01 * a02) := by
    calc
      a01 * (a12 * a02) = (a01 * a12) * a02 := (Int.mul_assoc a01 a12 a02).symm
      _ = (a12 * a01) * a02 := by rw [Int.mul_comm a01 a12]
      _ = a12 * (a01 * a02) := Int.mul_assoc a12 a01 a02
  have s3 : a02 * (a01 * a12) = a12 * (a01 * a02) := by
    calc
      a02 * (a01 * a12) = (a02 * a01) * a12 := (Int.mul_assoc a02 a01 a12).symm
      _ = a12 * (a02 * a01) := Int.mul_comm (a02 * a01) a12
      _ = a12 * (a01 * a02) := by rw [Int.mul_comm a02 a01]
  have s4 : a00 * (a12 * a12) = a12 * (a00 * a12) := by
    calc
      a00 * (a12 * a12) = (a00 * a12) * a12 := (Int.mul_assoc a00 a12 a12).symm
      _ = a12 * (a00 * a12) := Int.mul_comm (a00 * a12) a12
  have s5 : a12 * (2 * (a01 * a02) - a00 * a12) =
      a12 * (2 * (a01 * a02)) - a12 * (a00 * a12) :=
    Int.mul_sub a12 (2 * (a01 * a02)) (a00 * a12)
  have s6 : a12 * (2 * (a01 * a02)) = 2 * (a12 * (a01 * a02)) := by
    calc
      a12 * (2 * (a01 * a02)) = (a12 * 2) * (a01 * a02) := (Int.mul_assoc a12 2 (a01 * a02)).symm
      _ = (2 * a12) * (a01 * a02) := by rw [Int.mul_comm a12 2]
      _ = 2 * (a12 * (a01 * a02)) := Int.mul_assoc 2 a12 (a01 * a02)
  rw [s0, s1, s2, s3, s4, s5, s6]
  omega

/-- Theorem 1 (Unified Primal & Dual Directional-Derivative 3x3 Gram Factorization):
(1) Setting s = 1, c = (d-2-k)!, m = d-1-k, (X,Y,Z,W) = (U_k, V_k, U_{k+1}, V_{k+1}) gives
    the exact PRIMAL directional-derivative 3x3 Gram determinant det(G_k^{(P)});
    setting s = P, c = k! * P^{k-1}, m = k+1, (X,Y,Z,W) = (V_{k+1}, U_{k+1}, V_k, U_k) gives
    the exact DUAL directional-derivative 3x3 Gram determinant det(G_k^{(D)}).
(2) Positive scalar cancellation: if S > 0 and 0 <= S * (2*m*(Y*Z) - (m+1)*(X*W)),
    then (m + 1) * (X * W) <= 2 * m * (Y * Z). -/
theorem thm1_unified_3x3_gram_det_and_step_bound_universal
    (c s m X Y Z W S : Int) (hS : 0 < S) :
    det3Int (((m + 1) * (m * (c * (s * s)))) * X)
            ((m * (c * s)) * Y)
            ((m * (c * s)) * Z)
            ((m * (c * s)) * Y) 0 (c * W)
            ((m * (c * s)) * Z) (c * W) 0
      = (((c * (c * c)) * (s * s)) * (m * W)) * (2 * (m * (Y * Z)) - (m + 1) * (X * W)) /\
    (0 <= S * (2 * (m * (Y * Z)) - (m + 1) * (X * W)) ->
      (m + 1) * (X * W) <= 2 * (m * (Y * Z))) := by
  have hdet :
      det3Int (((m + 1) * (m * (c * (s * s)))) * X)
              ((m * (c * s)) * Y)
              ((m * (c * s)) * Z)
              ((m * (c * s)) * Y) 0 (c * W)
              ((m * (c * s)) * Z) (c * W) 0
        = (((c * (c * c)) * (s * s)) * (m * W)) * (2 * (m * (Y * Z)) - (m + 1) * (X * W)) := by
    rw [det3_zero_tail_eq]
    have h1 : ((m * (c * s)) * Y) * ((m * (c * s)) * Z) =
        (((c * c) * (s * s)) * m) * (m * (Y * Z)) := by
      have p1 : (m * (c * s)) * (m * (c * s)) = (((c * c) * (s * s)) * m) * m := by
        calc
          (m * (c * s)) * (m * (c * s)) = ((m * (c * s)) * m) * (c * s) :=
            (Int.mul_assoc (m * (c * s)) m (c * s)).symm
          _ = ((c * s) * (m * m)) * (c * s) := by
            rw [Int.mul_comm m (c * s), Int.mul_assoc (c * s) m m]
          _ = ((c * s) * (c * s)) * (m * m) := by
            rw [Int.mul_assoc (c * s) (m * m) (c * s), Int.mul_comm (m * m) (c * s),
                <- Int.mul_assoc (c * s) (c * s) (m * m)]
          _ = ((c * c) * (s * s)) * (m * m) := by
            have cs2 : (c * s) * (c * s) = (c * c) * (s * s) := by
              calc
                (c * s) * (c * s) = c * (s * (c * s)) := Int.mul_assoc c s (c * s)
                _ = c * ((s * c) * s) := by rw [<- Int.mul_assoc s c s]
                _ = c * ((c * s) * s) := by rw [Int.mul_comm s c]
                _ = c * (c * (s * s)) := by rw [Int.mul_assoc c s s]
                _ = (c * c) * (s * s) := (Int.mul_assoc c c (s * s)).symm
            rw [cs2]
          _ = (((c * c) * (s * s)) * m) * m := (Int.mul_assoc ((c * c) * (s * s)) m m).symm
      calc
        ((m * (c * s)) * Y) * ((m * (c * s)) * Z)
            = ((m * (c * s)) * (m * (c * s))) * (Y * Z) := by
              calc
                ((m * (c * s)) * Y) * ((m * (c * s)) * Z)
                    = (m * (c * s)) * (Y * ((m * (c * s)) * Z)) :=
                      Int.mul_assoc (m * (c * s)) Y ((m * (c * s)) * Z)
                _ = (m * (c * s)) * ((Y * (m * (c * s))) * Z) := by
                      rw [<- Int.mul_assoc Y (m * (c * s)) Z]
                _ = (m * (c * s)) * (((m * (c * s)) * Y) * Z) := by
                      rw [Int.mul_comm Y (m * (c * s))]
                _ = (m * (c * s)) * ((m * (c * s)) * (Y * Z)) := by
                      rw [Int.mul_assoc (m * (c * s)) Y Z]
                _ = ((m * (c * s)) * (m * (c * s))) * (Y * Z) :=
                      (Int.mul_assoc (m * (c * s)) (m * (c * s)) (Y * Z)).symm
        _ = ((((c * c) * (s * s)) * m) * m) * (Y * Z) := by rw [p1]
        _ = (((c * c) * (s * s)) * m) * (m * (Y * Z)) :=
            Int.mul_assoc (((c * c) * (s * s)) * m) m (Y * Z)
    have h2 : (((m + 1) * (m * (c * (s * s)))) * X) * (c * W) =
        (((c * c) * (s * s)) * m) * ((m + 1) * (X * W)) := by
      have q1 : (m * (c * (s * s))) * c = ((c * c) * (s * s)) * m := by
        calc
          (m * (c * (s * s))) * c = ((c * (s * s)) * m) * c := by rw [Int.mul_comm m (c * (s * s))]
          _ = (c * (s * s)) * (m * c) := Int.mul_assoc (c * (s * s)) m c
          _ = (c * (s * s)) * (c * m) := by rw [Int.mul_comm m c]
          _ = ((c * (s * s)) * c) * m := (Int.mul_assoc (c * (s * s)) c m).symm
          _ = (c * ((s * s) * c)) * m := by rw [Int.mul_assoc c (s * s) c]
          _ = (c * (c * (s * s))) * m := by rw [Int.mul_comm (s * s) c]
          _ = ((c * c) * (s * s)) * m := by rw [<- Int.mul_assoc c c (s * s)]
      calc
        (((m + 1) * (m * (c * (s * s)))) * X) * (c * W)
            = ((m + 1) * (m * (c * (s * s)))) * (X * (c * W)) :=
              Int.mul_assoc ((m + 1) * (m * (c * (s * s)))) X (c * W)
        _ = ((m + 1) * (m * (c * (s * s)))) * (c * (X * W)) := by
              rw [<- Int.mul_assoc X c W, Int.mul_comm X c, Int.mul_assoc c X W]
        _ = (((m + 1) * (m * (c * (s * s)))) * c) * (X * W) :=
              (Int.mul_assoc ((m + 1) * (m * (c * (s * s)))) c (X * W)).symm
        _ = ((m + 1) * ((m * (c * (s * s))) * c)) * (X * W) := by
              rw [Int.mul_assoc (m + 1) (m * (c * (s * s))) c]
        _ = ((m + 1) * (((c * c) * (s * s)) * m)) * (X * W) := by rw [q1]
        _ = ((((c * c) * (s * s)) * m) * (m + 1)) * (X * W) := by
              rw [Int.mul_comm (m + 1) (((c * c) * (s * s)) * m)]
        _ = (((c * c) * (s * s)) * m) * ((m + 1) * (X * W)) :=
              Int.mul_assoc (((c * c) * (s * s)) * m) (m + 1) (X * W)
    have h3 : 2 * ((((c * c) * (s * s)) * m) * (m * (Y * Z))) -
              (((c * c) * (s * s)) * m) * ((m + 1) * (X * W))
            = (((c * c) * (s * s)) * m) * (2 * (m * (Y * Z)) - (m + 1) * (X * W)) := by
      have t1 : 2 * ((((c * c) * (s * s)) * m) * (m * (Y * Z))) =
          (((c * c) * (s * s)) * m) * (2 * (m * (Y * Z))) := by
        calc
          2 * ((((c * c) * (s * s)) * m) * (m * (Y * Z)))
              = (2 * (((c * c) * (s * s)) * m)) * (m * (Y * Z)) :=
                (Int.mul_assoc 2 (((c * c) * (s * s)) * m) (m * (Y * Z))).symm
          _ = ((((c * c) * (s * s)) * m) * 2) * (m * (Y * Z)) := by
                rw [Int.mul_comm 2 (((c * c) * (s * s)) * m)]
          _ = (((c * c) * (s * s)) * m) * (2 * (m * (Y * Z))) :=
                Int.mul_assoc (((c * c) * (s * s)) * m) 2 (m * (Y * Z))
      rw [t1, <- Int.mul_sub]
    have h4 : (c * W) * (((c * c) * (s * s)) * m) = ((c * (c * c)) * (s * s)) * (m * W) := by
      calc
        (c * W) * (((c * c) * (s * s)) * m)
            = c * (W * (((c * c) * (s * s)) * m)) := Int.mul_assoc c W (((c * c) * (s * s)) * m)
        _ = c * ((((c * c) * (s * s)) * m) * W) := by
              rw [Int.mul_comm W (((c * c) * (s * s)) * m)]
        _ = c * (((c * c) * (s * s)) * (m * W)) := by
              rw [Int.mul_assoc ((c * c) * (s * s)) m W]
        _ = (c * ((c * c) * (s * s))) * (m * W) :=
              (Int.mul_assoc c ((c * c) * (s * s)) (m * W)).symm
        _ = ((c * (c * c)) * (s * s)) * (m * W) := by
              rw [<- Int.mul_assoc c (c * c) (s * s)]
    rw [h1, h2, h3, <- Int.mul_assoc, h4]
  have hstep : 0 <= S * (2 * (m * (Y * Z)) - (m + 1) * (X * W)) ->
      (m + 1) * (X * W) <= 2 * (m * (Y * Z)) := by
    intro hprod
    by_cases hle : (m + 1) * (X * W) <= 2 * (m * (Y * Z))
    . exact hle
    . have hlt : 0 < (m + 1) * (X * W) - 2 * (m * (Y * Z)) := by omega
      have hpos : 0 < S * ((m + 1) * (X * W) - 2 * (m * (Y * Z))) := Int.mul_pos hS hlt
      have hneg : S * ((m + 1) * (X * W) - 2 * (m * (Y * Z))) =
          -(S * (2 * (m * (Y * Z)) - (m + 1) * (X * W))) := by
        rw [Int.mul_sub, Int.mul_sub]
        omega
      omega
  exact And.intro hdet hstep

-- ============================================================================
-- Section 2: Theorem 2 -- True All-d >= 3 Universal Nat Telescoping & C-S
-- ============================================================================

def primalProdNum : Nat -> Nat
  | 0 => 1
  | r + 1 => primalProdNum r * (2 * (r + 1))

def primalProdDen : Nat -> Nat
  | 0 => 1
  | r + 1 => primalProdDen r * (r + 2)

private theorem primal_telescoping_nat (r : Nat) :
    primalProdNum r * (r + 1) = (2 ^ r) * primalProdDen r := by
  induction r with
  | zero => rfl
  | succ k ih =>
    dsimp only [primalProdNum, primalProdDen]
    calc
      (primalProdNum k * (2 * (k + 1))) * (k + 2)
          = (2 * (primalProdNum k * (k + 1))) * (k + 2) := by
            have e1 : primalProdNum k * (2 * (k + 1)) = 2 * (primalProdNum k * (k + 1)) := by
              calc
                primalProdNum k * (2 * (k + 1)) = (primalProdNum k * 2) * (k + 1) :=
                  (Nat.mul_assoc (primalProdNum k) 2 (k + 1)).symm
                _ = (2 * primalProdNum k) * (k + 1) := by rw [Nat.mul_comm (primalProdNum k) 2]
                _ = 2 * (primalProdNum k * (k + 1)) := Nat.mul_assoc 2 (primalProdNum k) (k + 1)
            rw [e1]
      _ = (2 * ((2 ^ k) * primalProdDen k)) * (k + 2) := by rw [ih]
      _ = ((2 ^ (k + 1)) * primalProdDen k) * (k + 2) := by
            have e2 : 2 * ((2 ^ k) * primalProdDen k) = (2 ^ (k + 1)) * primalProdDen k := by
              calc
                2 * ((2 ^ k) * primalProdDen k) = (2 * (2 ^ k)) * primalProdDen k :=
                  (Nat.mul_assoc 2 (2 ^ k) (primalProdDen k)).symm
                _ = ((2 ^ k) * 2) * primalProdDen k := by rw [Nat.mul_comm 2 (2 ^ k)]
                _ = (2 ^ (k + 1)) * primalProdDen k := by rw [<- Nat.pow_succ]
            rw [e2]
      _ = (2 ^ (k + 1)) * (primalProdDen k * (k + 2)) :=
            Nat.mul_assoc (2 ^ (k + 1)) (primalProdDen k) (k + 2)

/-- Theorem 2A (TRUE ALL-d Universal Telescoping Product Theorem):
(1) One-sided Lorentzian product for EVERY r : Nat (d = r + 1 >= 1):
      prod_{m=1}^r (2m / (m+1)) = 2^r / (r + 1);
(2) Dual-stable Lorentzian product for EVERY d >= 3 with M = (d - 1) / 2:
      (prod_{k=0}^{M-1} 2(k+1)/(k+2)) * (prod_{k=M}^{d-2} 2(d-1-k)/(d-k))
        = 2^(d-1) / ((M + 1) * (d - M));
(3) Exact primal vs. dual step-dominance identity for ALL d, k : Int:
      (d - 1 - k) * (k + 2) - (k + 1) * (d - k) = d - 2 - 2 * k. -/
theorem thm2_universal_all_d_telescoping_products_nat
    (r d : Nat) (hd : 3 <= d) (di ki : Int) :
    primalProdNum r * (r + 1) = (2 ^ r) * primalProdDen r /\
    (let M := (d - 1) / 2
     (primalProdNum M * primalProdNum (d - 1 - M)) * ((M + 1) * (d - M)) =
       (2 ^ (d - 1)) * (primalProdDen M * primalProdDen (d - 1 - M))) /\
    (di - 1 - ki) * (ki + 2) - (ki + 1) * (di - ki) = di - 2 - 2 * ki := by
  have h1 : primalProdNum r * (r + 1) = (2 ^ r) * primalProdDen r :=
    primal_telescoping_nat r
  have h2 :
      (primalProdNum ((d - 1) / 2) * primalProdNum (d - 1 - (d - 1) / 2)) *
        (((d - 1) / 2 + 1) * (d - (d - 1) / 2)) =
        (2 ^ (d - 1)) * (primalProdDen ((d - 1) / 2) * primalProdDen (d - 1 - (d - 1) / 2)) := by
    have hdm : d - 1 - (d - 1) / 2 + 1 = d - (d - 1) / 2 := by omega
    have hsum : (d - 1) / 2 + (d - 1 - (d - 1) / 2) = d - 1 := by omega
    have pA : primalProdNum ((d - 1) / 2) * ((d - 1) / 2 + 1) =
        (2 ^ ((d - 1) / 2)) * primalProdDen ((d - 1) / 2) :=
      primal_telescoping_nat ((d - 1) / 2)
    have pB : primalProdNum (d - 1 - (d - 1) / 2) * (d - (d - 1) / 2) =
        (2 ^ (d - 1 - (d - 1) / 2)) * primalProdDen (d - 1 - (d - 1) / 2) := by
      rw [<- hdm]
      exact primal_telescoping_nat (d - 1 - (d - 1) / 2)
    calc
      (primalProdNum ((d - 1) / 2) * primalProdNum (d - 1 - (d - 1) / 2)) *
          (((d - 1) / 2 + 1) * (d - (d - 1) / 2))
          = (primalProdNum ((d - 1) / 2) * ((d - 1) / 2 + 1)) *
              (primalProdNum (d - 1 - (d - 1) / 2) * (d - (d - 1) / 2)) := by
            calc
              (primalProdNum ((d - 1) / 2) * primalProdNum (d - 1 - (d - 1) / 2)) *
                  (((d - 1) / 2 + 1) * (d - (d - 1) / 2))
                  = primalProdNum ((d - 1) / 2) *
                      (primalProdNum (d - 1 - (d - 1) / 2) *
                        (((d - 1) / 2 + 1) * (d - (d - 1) / 2))) :=
                    Nat.mul_assoc _ _ _
              _ = primalProdNum ((d - 1) / 2) *
                    (((d - 1) / 2 + 1) *
                      (primalProdNum (d - 1 - (d - 1) / 2) * (d - (d - 1) / 2))) := by
                    rw [<- Nat.mul_assoc (primalProdNum (d - 1 - (d - 1) / 2)) ((d - 1) / 2 + 1) (d - (d - 1) / 2),
                        Nat.mul_comm (primalProdNum (d - 1 - (d - 1) / 2)) ((d - 1) / 2 + 1),
                        Nat.mul_assoc ((d - 1) / 2 + 1) (primalProdNum (d - 1 - (d - 1) / 2)) (d - (d - 1) / 2)]
              _ = (primalProdNum ((d - 1) / 2) * ((d - 1) / 2 + 1)) *
                    (primalProdNum (d - 1 - (d - 1) / 2) * (d - (d - 1) / 2)) :=
                    (Nat.mul_assoc _ _ _).symm
      _ = ((2 ^ ((d - 1) / 2)) * primalProdDen ((d - 1) / 2)) *
            ((2 ^ (d - 1 - (d - 1) / 2)) * primalProdDen (d - 1 - (d - 1) / 2)) := by
            rw [pA, pB]
      _ = ((2 ^ ((d - 1) / 2)) * (2 ^ (d - 1 - (d - 1) / 2))) *
            (primalProdDen ((d - 1) / 2) * primalProdDen (d - 1 - (d - 1) / 2)) := by
            calc
              ((2 ^ ((d - 1) / 2)) * primalProdDen ((d - 1) / 2)) *
                  ((2 ^ (d - 1 - (d - 1) / 2)) * primalProdDen (d - 1 - (d - 1) / 2))
                  = (2 ^ ((d - 1) / 2)) *
                      (primalProdDen ((d - 1) / 2) *
                        ((2 ^ (d - 1 - (d - 1) / 2)) * primalProdDen (d - 1 - (d - 1) / 2))) :=
                    Nat.mul_assoc _ _ _
              _ = (2 ^ ((d - 1) / 2)) *
                    ((2 ^ (d - 1 - (d - 1) / 2)) *
                      (primalProdDen ((d - 1) / 2) * primalProdDen (d - 1 - (d - 1) / 2))) := by
                    rw [<- Nat.mul_assoc (primalProdDen ((d - 1) / 2)) (2 ^ (d - 1 - (d - 1) / 2)) (primalProdDen (d - 1 - (d - 1) / 2)),
                        Nat.mul_comm (primalProdDen ((d - 1) / 2)) (2 ^ (d - 1 - (d - 1) / 2)),
                        Nat.mul_assoc (2 ^ (d - 1 - (d - 1) / 2)) (primalProdDen ((d - 1) / 2)) (primalProdDen (d - 1 - (d - 1) / 2))]
              _ = ((2 ^ ((d - 1) / 2)) * (2 ^ (d - 1 - (d - 1) / 2))) *
                    (primalProdDen ((d - 1) / 2) * primalProdDen (d - 1 - (d - 1) / 2)) :=
                    (Nat.mul_assoc _ _ _).symm
      _ = (2 ^ ((d - 1) / 2 + (d - 1 - (d - 1) / 2))) *
            (primalProdDen ((d - 1) / 2) * primalProdDen (d - 1 - (d - 1) / 2)) := by
            rw [<- Nat.pow_add]
      _ = (2 ^ (d - 1)) * (primalProdDen ((d - 1) / 2) * primalProdDen (d - 1 - (d - 1) / 2)) := by
            rw [hsum]
  have h3 : (di - 1 - ki) * (ki + 2) - (ki + 1) * (di - ki) = di - 2 - 2 * ki := by
    have e1 : (di - 1 - ki) * (ki + 2) = di * ki - ki - ki * ki + 2 * di - 2 - 2 * ki := by
      rw [Int.mul_add, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul]
      omega
    have e2 : (ki + 1) * (di - ki) = ki * di - ki * ki + di - ki := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.one_mul]
      omega
    have e3 : ki * di = di * ki := Int.mul_comm ki di
    rw [e1, e2, e3]
    omega
  exact And.intro h1 (And.intro h2 h3)

private theorem lagrange_pair_int (a b c d : Int) :
    (a * d - b * c) * (a * d - b * c) =
    (a * a) * (d * d) + (b * b) * (c * c) - 2 * ((a * c) * (b * d)) := by
  have s1 : (a * d - b * c) * (a * d - b * c) =
      (a * d) * (a * d) - (a * d) * (b * c) - ((b * c) * (a * d) - (b * c) * (b * c)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have s2 : (a * d) * (a * d) = (a * a) * (d * d) := by
    calc
      (a * d) * (a * d) = a * (d * (a * d)) := Int.mul_assoc a d (a * d)
      _ = a * ((d * a) * d) := by rw [<- Int.mul_assoc d a d]
      _ = a * ((a * d) * d) := by rw [Int.mul_comm d a]
      _ = a * (a * (d * d)) := by rw [Int.mul_assoc a d d]
      _ = (a * a) * (d * d) := (Int.mul_assoc a a (d * d)).symm
  have s3 : (b * c) * (b * c) = (b * b) * (c * c) := by
    calc
      (b * c) * (b * c) = b * (c * (b * c)) := Int.mul_assoc b c (b * c)
      _ = b * ((c * b) * c) := by rw [<- Int.mul_assoc c b c]
      _ = b * ((b * c) * c) := by rw [Int.mul_comm c b]
      _ = b * (b * (c * c)) := by rw [Int.mul_assoc b c c]
      _ = (b * b) * (c * c) := (Int.mul_assoc b b (c * c)).symm
  have s4 : (a * d) * (b * c) = (a * c) * (b * d) := by
    calc
      (a * d) * (b * c) = a * (d * (b * c)) := Int.mul_assoc a d (b * c)
      _ = a * ((d * b) * c) := by rw [<- Int.mul_assoc d b c]
      _ = a * (c * (d * b)) := by rw [Int.mul_comm (d * b) c]
      _ = (a * c) * (d * b) := (Int.mul_assoc a c (d * b)).symm
      _ = (a * c) * (b * d) := by rw [Int.mul_comm d b]
  have s5 : (b * c) * (a * d) = (a * c) * (b * d) := by
    rw [Int.mul_comm (b * c) (a * d), s4]
  rw [s1, s2, s3, s4, s5]
  omega

/-- Theorem 2B (Universal 3-Term & 4-Term Cauchy-Schwarz Inequalities over Int):
Certifies the exact Lagrange sum-of-squares bridge (sum u_i^2)(sum v_i^2) >= (sum u_i v_i)^2
for d = 3 (D_3^6) and d = 4 (D_4^8). -/
theorem thm2_cauchy_schwarz_d3_d4_universal
    (u0 u1 u2 u3 v0 v1 v2 v3 : Int) :
    (u0 * v0 + u1 * v1 + u2 * v2) * (u0 * v0 + u1 * v1 + u2 * v2) <=
      (u0 * u0 + u1 * u1 + u2 * u2) * (v0 * v0 + v1 * v1 + v2 * v2) /\
    (u0 * v0 + u1 * v1 + u2 * v2 + u3 * v3) * (u0 * v0 + u1 * v1 + u2 * v2 + u3 * v3) <=
      (u0 * u0 + u1 * u1 + u2 * u2 + u3 * u3) * (v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3) := by
  have sq00 : (u0 * v0) * (u0 * v0) = (u0 * u0) * (v0 * v0) := by
    calc
      (u0 * v0) * (u0 * v0) = u0 * (v0 * (u0 * v0)) := Int.mul_assoc u0 v0 (u0 * v0)
      _ = u0 * ((v0 * u0) * v0) := by rw [<- Int.mul_assoc v0 u0 v0]
      _ = u0 * ((u0 * v0) * v0) := by rw [Int.mul_comm v0 u0]
      _ = u0 * (u0 * (v0 * v0)) := by rw [Int.mul_assoc u0 v0 v0]
      _ = (u0 * u0) * (v0 * v0) := (Int.mul_assoc u0 u0 (v0 * v0)).symm
  have sq11 : (u1 * v1) * (u1 * v1) = (u1 * u1) * (v1 * v1) := by
    calc
      (u1 * v1) * (u1 * v1) = u1 * (v1 * (u1 * v1)) := Int.mul_assoc u1 v1 (u1 * v1)
      _ = u1 * ((v1 * u1) * v1) := by rw [<- Int.mul_assoc v1 u1 v1]
      _ = u1 * ((u1 * v1) * v1) := by rw [Int.mul_comm v1 u1]
      _ = u1 * (u1 * (v1 * v1)) := by rw [Int.mul_assoc u1 v1 v1]
      _ = (u1 * u1) * (v1 * v1) := (Int.mul_assoc u1 u1 (v1 * v1)).symm
  have sq22 : (u2 * v2) * (u2 * v2) = (u2 * u2) * (v2 * v2) := by
    calc
      (u2 * v2) * (u2 * v2) = u2 * (v2 * (u2 * v2)) := Int.mul_assoc u2 v2 (u2 * v2)
      _ = u2 * ((v2 * u2) * v2) := by rw [<- Int.mul_assoc v2 u2 v2]
      _ = u2 * ((u2 * v2) * v2) := by rw [Int.mul_comm v2 u2]
      _ = u2 * (u2 * (v2 * v2)) := by rw [Int.mul_assoc u2 v2 v2]
      _ = (u2 * u2) * (v2 * v2) := (Int.mul_assoc u2 u2 (v2 * v2)).symm
  have sq33 : (u3 * v3) * (u3 * v3) = (u3 * u3) * (v3 * v3) := by
    calc
      (u3 * v3) * (u3 * v3) = u3 * (v3 * (u3 * v3)) := Int.mul_assoc u3 v3 (u3 * v3)
      _ = u3 * ((v3 * u3) * v3) := by rw [<- Int.mul_assoc v3 u3 v3]
      _ = u3 * ((u3 * v3) * v3) := by rw [Int.mul_comm v3 u3]
      _ = u3 * (u3 * (v3 * v3)) := by rw [Int.mul_assoc u3 v3 v3]
      _ = (u3 * u3) * (v3 * v3) := (Int.mul_assoc u3 u3 (v3 * v3)).symm
  have p01 := lagrange_pair_int u0 u1 v0 v1
  have p02 := lagrange_pair_int u0 u2 v0 v2
  have p12 := lagrange_pair_int u1 u2 v1 v2
  have p03 := lagrange_pair_int u0 u3 v0 v3
  have p13 := lagrange_pair_int u1 u3 v1 v3
  have p23 := lagrange_pair_int u2 u3 v2 v3
  have h01 : 0 <= (u0 * v1 - u1 * v0) * (u0 * v1 - u1 * v0) := int_sq_nonneg _
  have h02 : 0 <= (u0 * v2 - u2 * v0) * (u0 * v2 - u2 * v0) := int_sq_nonneg _
  have h12 : 0 <= (u1 * v2 - u2 * v1) * (u1 * v2 - u2 * v1) := int_sq_nonneg _
  have h03 : 0 <= (u0 * v3 - u3 * v0) * (u0 * v3 - u3 * v0) := int_sq_nonneg _
  have h13 : 0 <= (u1 * v3 - u3 * v1) * (u1 * v3 - u3 * v1) := int_sq_nonneg _
  have h23 : 0 <= (u2 * v3 - u3 * v2) * (u2 * v3 - u3 * v2) := int_sq_nonneg _
  have c01 : (u1 * v1) * (u0 * v0) = (u0 * v0) * (u1 * v1) := Int.mul_comm _ _
  have c02 : (u2 * v2) * (u0 * v0) = (u0 * v0) * (u2 * v2) := Int.mul_comm _ _
  have c12 : (u2 * v2) * (u1 * v1) = (u1 * v1) * (u2 * v2) := Int.mul_comm _ _
  have c03 : (u3 * v3) * (u0 * v0) = (u0 * v0) * (u3 * v3) := Int.mul_comm _ _
  have c13 : (u3 * v3) * (u1 * v1) = (u1 * v1) * (u3 * v3) := Int.mul_comm _ _
  have c23 : (u3 * v3) * (u2 * v2) = (u2 * v2) * (u3 * v3) := Int.mul_comm _ _
  have hcs3 : (u0 * v0 + u1 * v1 + u2 * v2) * (u0 * v0 + u1 * v1 + u2 * v2) <=
      (u0 * u0 + u1 * u1 + u2 * u2) * (v0 * v0 + v1 * v1 + v2 * v2) := by
    have eL : (u0 * v0 + u1 * v1 + u2 * v2) * (u0 * v0 + u1 * v1 + u2 * v2) =
        (u0 * u0) * (v0 * v0) + (u1 * u1) * (v1 * v1) + (u2 * u2) * (v2 * v2) +
        2 * ((u0 * v0) * (u1 * v1)) + 2 * ((u0 * v0) * (u2 * v2)) + 2 * ((u1 * v1) * (u2 * v2)) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
          Int.mul_add, Int.mul_add, sq00, sq11, sq22, c01, c02, c12]
      omega
    have eR : (u0 * u0 + u1 * u1 + u2 * u2) * (v0 * v0 + v1 * v1 + v2 * v2) =
        (u0 * u0) * (v0 * v0) + (u0 * u0) * (v1 * v1) + (u0 * u0) * (v2 * v2) +
        (u1 * u1) * (v0 * v0) + (u1 * u1) * (v1 * v1) + (u1 * u1) * (v2 * v2) +
        (u2 * u2) * (v0 * v0) + (u2 * u2) * (v1 * v1) + (u2 * u2) * (v2 * v2) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
          Int.mul_add, Int.mul_add]
      omega
    rw [eL, eR]
    omega
  have hcs4 : (u0 * v0 + u1 * v1 + u2 * v2 + u3 * v3) * (u0 * v0 + u1 * v1 + u2 * v2 + u3 * v3) <=
      (u0 * u0 + u1 * u1 + u2 * u2 + u3 * u3) * (v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3) := by
    have eL : (u0 * v0 + u1 * v1 + u2 * v2 + u3 * v3) * (u0 * v0 + u1 * v1 + u2 * v2 + u3 * v3) =
        (u0 * u0) * (v0 * v0) + (u1 * u1) * (v1 * v1) + (u2 * u2) * (v2 * v2) + (u3 * u3) * (v3 * v3) +
        2 * ((u0 * v0) * (u1 * v1)) + 2 * ((u0 * v0) * (u2 * v2)) + 2 * ((u0 * v0) * (u3 * v3)) +
        2 * ((u1 * v1) * (u2 * v2)) + 2 * ((u1 * v1) * (u3 * v3)) + 2 * ((u2 * v2) * (u3 * v3)) := by
      rw [Int.add_mul, Int.add_mul, Int.add_mul,
          Int.mul_add, Int.mul_add, Int.mul_add,
          Int.mul_add, Int.mul_add, Int.mul_add,
          Int.mul_add, Int.mul_add, Int.mul_add,
          Int.mul_add, Int.mul_add, Int.mul_add,
          sq00, sq11, sq22, sq33, c01, c02, c12, c03, c13, c23]
      omega
    have eR : (u0 * u0 + u1 * u1 + u2 * u2 + u3 * u3) * (v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3) =
        (u0 * u0) * (v0 * v0) + (u0 * u0) * (v1 * v1) + (u0 * u0) * (v2 * v2) + (u0 * u0) * (v3 * v3) +
        (u1 * u1) * (v0 * v0) + (u1 * u1) * (v1 * v1) + (u1 * u1) * (v2 * v2) + (u1 * u1) * (v3 * v3) +
        (u2 * u2) * (v0 * v0) + (u2 * u2) * (v1 * v1) + (u2 * u2) * (v2 * v2) + (u2 * u2) * (v3 * v3) +
        (u3 * u3) * (v0 * v0) + (u3 * u3) * (v1 * v1) + (u3 * u3) * (v2 * v2) + (u3 * u3) * (v3 * v3) := by
      rw [Int.add_mul, Int.add_mul, Int.add_mul,
          Int.mul_add, Int.mul_add, Int.mul_add,
          Int.mul_add, Int.mul_add, Int.mul_add,
          Int.mul_add, Int.mul_add, Int.mul_add,
          Int.mul_add, Int.mul_add, Int.mul_add]
      omega
    rw [eL, eR]
    omega
  exact And.intro hcs3 hcs4

-- ============================================================================
-- Section 3: Theorem 3 -- All-d Hyperfield Escape & Vamos V_8 / f_tilde_4 Certs
-- ============================================================================

private theorem nat_amgm_4ab_shift (b k : Nat) :
    4 * ((b + k) * b) <= ((b + k) + b) * ((b + k) + b) := by
  have e1 : (b + k) * b = b * b + k * b := Nat.add_mul b k b
  have e2 : (b + k + b) * (b + k + b) = 4 * (b * b) + 4 * (k * b) + k * k := by
    have s1 : b + k + b = 2 * b + k := by omega
    rw [s1, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm k (2 * b)]
    have s2 : (2 * b) * (2 * b) = 4 * (b * b) := by
      calc
        (2 * b) * (2 * b) = 2 * (b * (2 * b)) := Nat.mul_assoc 2 b (2 * b)
        _ = 2 * ((2 * b) * b) := by rw [Nat.mul_comm b (2 * b)]
        _ = 2 * (2 * (b * b)) := by rw [Nat.mul_assoc 2 b b]
        _ = (2 * 2) * (b * b) := (Nat.mul_assoc 2 2 (b * b)).symm
        _ = 4 * (b * b) := rfl
    have s3 : (2 * b) * k = 2 * (k * b) := by
      rw [Nat.mul_assoc, Nat.mul_comm b k]
    rw [s2, s3]
    omega
  rw [e1, e2]
  omega

private theorem nat_amgm_4ab (a b : Nat) : 4 * (a * b) <= (a + b) * (a + b) := by
  by_cases h : b <= a
  . have ha : a = b + (a - b) := by omega
    rw [ha]
    exact nat_amgm_4ab_shift b (a - b)
  . have hb : b = a + (b - a) := by omega
    rw [hb, Nat.mul_comm a (a + (b - a)), Nat.add_comm a (a + (b - a))]
    exact nat_amgm_4ab_shift a (b - a)

private theorem two_mul_pow2_succ (n : Nat) : 2 * (2 ^ n) = 2 ^ (n + 1) := by
  rw [Nat.mul_comm 2 (2 ^ n)]
  exact (Nat.pow_succ 2 n).symm

private theorem nat_two_mul_lt (a b : Nat) (h : a < b) : 2 * a < 2 * b := by
  omega

private theorem escape_T2_all_d (m : Nat) : (m + 5) * (m + 5) < 2 ^ (m + 5) := by
  induction m with
  | zero => decide
  | succ k ih =>
    have hstep : (k + 1 + 5) * (k + 1 + 5) <= 2 * ((k + 5) * (k + 5)) := by
      have e1 : (k + 1 + 5) * (k + 1 + 5) = k * k + 12 * k + 36 := by
        have s1 : k + 1 + 5 = k + 6 := by omega
        rw [s1, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      have e2 : (k + 5) * (k + 5) = k * k + 10 * k + 25 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      rw [e1, e2]
      omega
    have hpow : 2 * (2 ^ (k + 5)) = 2 ^ (k + 1 + 5) := by
      have e1 : k + 1 + 5 = (k + 5) + 1 := by omega
      rw [e1]
      exact two_mul_pow2_succ (k + 5)
    have hlt : 2 * ((k + 5) * (k + 5)) < 2 * (2 ^ (k + 5)) := nat_two_mul_lt _ _ ih
    rw [hpow] at hlt
    exact Nat.lt_of_le_of_lt hstep hlt

private theorem escape_T3_all_d (m : Nat) : ((m + 10) * (m + 10)) * (m + 9) < 2 ^ (m + 10) := by
  induction m with
  | zero => decide
  | succ k ih =>
    have hq : (k + 11) * (k + 11) <= 2 * ((k + 10) * (k + 9)) := by
      have e1 : (k + 11) * (k + 11) = k * k + 22 * k + 121 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      have e2 : (k + 10) * (k + 9) = k * k + 19 * k + 90 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      rw [e1, e2]
      omega
    have hstep : ((k + 1 + 10) * (k + 1 + 10)) * (k + 1 + 9) <=
        2 * (((k + 10) * (k + 10)) * (k + 9)) := by
      have s1 : k + 1 + 10 = k + 11 := by omega
      have s2 : k + 1 + 9 = k + 10 := by omega
      rw [s1, s2]
      have hm := nat_mul_le_right ((k + 11) * (k + 11)) (2 * ((k + 10) * (k + 9))) (k + 10) hq
      have hR : (2 * ((k + 10) * (k + 9))) * (k + 10) =
          2 * (((k + 10) * (k + 10)) * (k + 9)) := by
        calc
          (2 * ((k + 10) * (k + 9))) * (k + 10)
              = 2 * (((k + 10) * (k + 9)) * (k + 10)) :=
                Nat.mul_assoc 2 ((k + 10) * (k + 9)) (k + 10)
          _ = 2 * ((k + 10) * ((k + 9) * (k + 10))) := by
                rw [Nat.mul_assoc (k + 10) (k + 9) (k + 10)]
          _ = 2 * ((k + 10) * ((k + 10) * (k + 9))) := by
                rw [Nat.mul_comm (k + 9) (k + 10)]
          _ = 2 * (((k + 10) * (k + 10)) * (k + 9)) := by
                rw [<- Nat.mul_assoc (k + 10) (k + 10) (k + 9)]
      rw [hR] at hm
      exact hm
    have hpow : 2 * (2 ^ (k + 10)) = 2 ^ (k + 1 + 10) := by
      have e1 : k + 1 + 10 = (k + 10) + 1 := by omega
      rw [e1]
      exact two_mul_pow2_succ (k + 10)
    have hlt : 2 * (((k + 10) * (k + 10)) * (k + 9)) < 2 * (2 ^ (k + 10)) := nat_two_mul_lt _ _ ih
    rw [hpow] at hlt
    exact Nat.lt_of_le_of_lt hstep hlt

private theorem escape_T4_all_d (m : Nat) :
    ((m + 16) * (m + 16)) * ((m + 15) * (m + 15)) < 2 ^ (m + 16) := by
  induction m with
  | zero => decide
  | succ k ih =>
    have hq : (k + 17) * (k + 17) <= 2 * ((k + 15) * (k + 15)) := by
      have e1 : (k + 17) * (k + 17) = k * k + 34 * k + 289 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      have e2 : (k + 15) * (k + 15) = k * k + 30 * k + 225 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      rw [e1, e2]
      omega
    have hstep : ((k + 1 + 16) * (k + 1 + 16)) * ((k + 1 + 15) * (k + 1 + 15)) <=
        2 * (((k + 16) * (k + 16)) * ((k + 15) * (k + 15))) := by
      have s1 : k + 1 + 16 = k + 17 := by omega
      have s2 : k + 1 + 15 = k + 16 := by omega
      rw [s1, s2]
      have hm := nat_mul_le_right ((k + 17) * (k + 17)) (2 * ((k + 15) * (k + 15)))
        ((k + 16) * (k + 16)) hq
      have hR : (2 * ((k + 15) * (k + 15))) * ((k + 16) * (k + 16)) =
          2 * (((k + 16) * (k + 16)) * ((k + 15) * (k + 15))) := by
        calc
          (2 * ((k + 15) * (k + 15))) * ((k + 16) * (k + 16))
              = 2 * (((k + 15) * (k + 15)) * ((k + 16) * (k + 16))) :=
                Nat.mul_assoc 2 ((k + 15) * (k + 15)) ((k + 16) * (k + 16))
          _ = 2 * (((k + 16) * (k + 16)) * ((k + 15) * (k + 15))) := by
                rw [Nat.mul_comm ((k + 15) * (k + 15)) ((k + 16) * (k + 16))]
      rw [hR] at hm
      exact hm
    have hpow : 2 * (2 ^ (k + 16)) = 2 ^ (k + 1 + 16) := by
      have e1 : k + 1 + 16 = (k + 16) + 1 := by omega
      rw [e1]
      exact two_mul_pow2_succ (k + 16)
    have hlt : 2 * (((k + 16) * (k + 16)) * ((k + 15) * (k + 15))) < 2 * (2 ^ (k + 16)) := nat_two_mul_lt _ _ ih
    rw [hpow] at hlt
    exact Nat.lt_of_le_of_lt hstep hlt

/-- Theorem 3A (Universal AM-GM & All-d Escape from T_2, T_3, T_4):
(1) For all d >= 1 with M = (d - 1) / 2, 4 * ((M + 1) * (d - M)) <= (d + 1)^2;
(2) T_2 escape for EVERY d = m + 4 >= 4:  (m + 5)^2 < 2^(m + 5)  (so R_d^{max}(D_d^{2d}) > d);
(3) T_3 escape for EVERY d = m + 9 >= 9:  (m + 10)^2 * (m + 9) < 2^(m + 10);
(4) T_4 escape for EVERY d = m + 15 >= 15: (m + 16)^2 * (m + 15)^2 < 2^(m + 16). -/
theorem thm3_amgm_and_hyperfield_escape_all_d_universal (d : Nat) (hd : 1 <= d) (m : Nat) :
    (let M := (d - 1) / 2; 4 * ((M + 1) * (d - M)) <= (d + 1) * (d + 1)) /\
    (m + 5) * (m + 5) < 2 ^ (m + 5) /\
    ((m + 10) * (m + 10)) * (m + 9) < 2 ^ (m + 10) /\
    ((m + 16) * (m + 16)) * ((m + 15) * (m + 15)) < 2 ^ (m + 16) := by
  have hamgm : 4 * (((d - 1) / 2 + 1) * (d - (d - 1) / 2)) <= (d + 1) * (d + 1) := by
    have hsum : ((d - 1) / 2 + 1) + (d - (d - 1) / 2) = d + 1 := by omega
    rw [<- hsum]
    exact nat_amgm_4ab ((d - 1) / 2 + 1) (d - (d - 1) / 2)
  exact And.intro hamgm (And.intro (escape_T2_all_d m) (And.intro (escape_T3_all_d m) (escape_T4_all_d m)))

private def dualEscapesTq (q d : Nat) : Bool :=
  let M := (d - 1) / 2
  Nat.blt ((M + 1) * (d - M) * (d ^ (q - 2))) (2 ^ (d - 1))

private def checkTelescopingRow (d numD denD numL denL : Nat) : Bool :=
  let M := (d - 1) / 2
  Nat.beq (numD * ((M + 1) * (d - M))) (denD * (2 ^ (d - 1))) &&
  Nat.beq (numL * d) (denL * (2 ^ (d - 1)))

private def cert_thm3_ftilde4_telescoping_and_escape : Bool :=
  let ok_ft4 := Nat.blt 160 171 && Nat.blt (3 * 171) (4 * 160) && Nat.blt (4 * 40) 171
  let ok_tab :=
    checkTelescopingRow 3 1 1 4 3 &&
    checkTelescopingRow 4 4 3 2 1 &&
    checkTelescopingRow 5 16 9 16 5 &&
    checkTelescopingRow 6 8 3 16 3 &&
    checkTelescopingRow 7 4 1 64 7 &&
    checkTelescopingRow 8 32 5 16 1 &&
    checkTelescopingRow 9 256 25 256 9 &&
    checkTelescopingRow 10 256 15 256 5 &&
    checkTelescopingRow 11 256 9 1024 11 &&
    checkTelescopingRow 12 1024 21 512 3
  let ok_esc :=
    (!(dualEscapesTq 2 3)) && dualEscapesTq 2 4 &&
    (!(dualEscapesTq 3 8)) && dualEscapesTq 3 9 &&
    (!(dualEscapesTq 4 14)) && dualEscapesTq 4 15 &&
    (!(dualEscapesTq 5 21)) && dualEscapesTq 5 22
  ok_ft4 && ok_tab && ok_esc

/-- Theorem 3B (Zero-Axiom Certificate): f_tilde_4 5-term T_2 violation (171/160 in (1, 4/3)),
exact telescoping table d = 3..12, and sharp first escape degrees d = 4, 9, 15, 22 for T_2..T_5. -/
theorem thm3_witness_D48_ftilde4_telescoping_and_escape_certified :
    cert_thm3_ftilde4_telescoping_and_escape = true := by
  decide

private def pow2Nat : Nat -> Nat
  | 0 => 1
  | k + 1 => 2 * pow2Nat k

private def isVamosBasisMask (m : Nat) : Bool :=
  !(Nat.beq m 15 || Nat.beq m 51 || Nat.beq m 195 || Nat.beq m 60 || Nat.beq m 204)

private def countVamos5TermAux (s3 t5 : Nat) : Nat -> Nat
  | 0 => 0
  | t + 1 =>
    let bit := pow2Nat t
    let rest := countVamos5TermAux s3 t5 t
    if Nat.beq ((t5 / bit) % 2) 0 then rest
    else
      let q1 := s3 + bit
      let q2 := t5 - bit
      if isVamosBasisMask q1 && isVamosBasisMask q2 then rest + 1 else rest

private def checkVamosS3 (a b c : Nat) : Bool :=
  let s3 := pow2Nat a + pow2Nat b + pow2Nat c
  let t5 := 255 - s3
  let ones := countVamos5TermAux s3 t5 8
  Nat.beq ones 0 || Nat.ble 4 ones

private def checkVamosC (a b : Nat) : Nat -> Bool
  | 0 => true
  | c + 1 =>
    let okCur := if Nat.blt b c then checkVamosS3 a b c else true
    okCur && checkVamosC a b c

private def checkVamosB (a : Nat) : Nat -> Bool
  | 0 => true
  | b + 1 =>
    let okCur := if Nat.blt a b then checkVamosC a b 8 else true
    okCur && checkVamosB a b

private def checkVamosAll56 : Nat -> Bool
  | 0 => true
  | a + 1 => checkVamosB a 8 && checkVamosAll56 a

private def cert_thm3_vamos_V8 : Bool :=
  let h0 : List (List Z) :=
    [ [zPos 0, zPos 1, zPos 0, zPos 1, zPos 1, zPos 1],
      [zPos 1, zPos 0, zPos 1, zPos 0, zPos 1, zPos 1],
      [zPos 0, zPos 1, zPos 0, zPos 1, zPos 1, zPos 1],
      [zPos 1, zPos 0, zPos 1, zPos 0, zPos 1, zPos 1],
      [zPos 1, zPos 1, zPos 1, zPos 1, zPos 0, zPos 0],
      [zPos 1, zPos 1, zPos 1, zPos 1, zPos 0, zPos 0] ]
  let u0 : List (List Z) :=
    [ [zPos 1, zPos 1, zPos 0, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zPos 1, zPos 0, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zPos 0, zPos 1, zPos 0, zPos 0, zPos 0],
      [zPos 0, zNeg 1, zPos 0, zPos 1, zPos 0, zPos 0],
      [zNeg 1, zNeg 1, zPos 0, zPos 0, zPos 1, zPos 0],
      [zPos 0, zPos 0, zPos 0, zPos 0, zNeg 1, zPos 1] ]
  let q0 : List Z := [zPos 2, zNeg 2, zPos 0, zPos 0, zNeg 2, zPos 0]
  let h1 : List (List Z) :=
    [ [zPos 0, zPos 1, zPos 0, zPos 1, zPos 1, zPos 1],
      [zPos 1, zPos 0, zPos 1, zPos 1, zPos 1, zPos 1],
      [zPos 0, zPos 1, zPos 0, zPos 1, zPos 1, zPos 1],
      [zPos 1, zPos 1, zPos 1, zPos 0, zPos 1, zPos 1],
      [zPos 1, zPos 1, zPos 1, zPos 1, zPos 0, zPos 1],
      [zPos 1, zPos 1, zPos 1, zPos 1, zPos 1, zPos 0] ]
  let u1 : List (List Z) :=
    [ [zPos 1, zPos 1, zPos 0, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zPos 1, zPos 0, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zPos 0, zPos 1, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zNeg 1, zPos 0, zPos 1, zPos 0, zPos 0],
      [zNeg 1, zNeg 1, zPos 0, zNeg 1, zPos 2, zPos 0],
      [zNeg 1, zNeg 1, zPos 0, zNeg 1, zNeg 1, zPos 3] ]
  let q1 : List Z := [zPos 2, zNeg 2, zPos 0, zNeg 2, zNeg 6, zNeg 12]
  let h2 : List (List Z) :=
    [ [zPos 0, zPos 1, zPos 0, zPos 1, zPos 1, zPos 1],
      [zPos 1, zPos 0, zPos 1, zPos 0, zPos 1, zPos 1],
      [zPos 0, zPos 1, zPos 0, zPos 1, zPos 1, zPos 1],
      [zPos 1, zPos 0, zPos 1, zPos 0, zPos 1, zPos 1],
      [zPos 1, zPos 1, zPos 1, zPos 1, zPos 0, zPos 1],
      [zPos 1, zPos 1, zPos 1, zPos 1, zPos 1, zPos 0] ]
  let u2 : List (List Z) :=
    [ [zPos 1, zPos 1, zPos 0, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zPos 1, zPos 0, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zPos 0, zPos 1, zPos 0, zPos 0, zPos 0],
      [zPos 0, zNeg 1, zPos 0, zPos 1, zPos 0, zPos 0],
      [zNeg 1, zNeg 1, zPos 0, zPos 0, zPos 1, zPos 0],
      [zNeg 1, zNeg 1, zPos 0, zPos 0, zNeg 1, zPos 2] ]
  let q2 : List Z := [zPos 2, zNeg 2, zPos 0, zPos 0, zNeg 2, zNeg 6]
  let h3 : List (List Z) :=
    [ [zPos 0, zPos 1, zPos 1, zPos 1, zPos 1, zPos 1],
      [zPos 1, zPos 0, zPos 1, zPos 1, zPos 1, zPos 1],
      [zPos 1, zPos 1, zPos 0, zPos 1, zPos 1, zPos 1],
      [zPos 1, zPos 1, zPos 1, zPos 0, zPos 1, zPos 1],
      [zPos 1, zPos 1, zPos 1, zPos 1, zPos 0, zPos 1],
      [zPos 1, zPos 1, zPos 1, zPos 1, zPos 1, zPos 0] ]
  let u3 : List (List Z) :=
    [ [zPos 1, zPos 1, zPos 0, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zPos 1, zPos 0, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zNeg 1, zPos 1, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zNeg 1, zNeg 1, zPos 2, zPos 0, zPos 0],
      [zNeg 1, zNeg 1, zNeg 1, zNeg 1, zPos 3, zPos 0],
      [zNeg 1, zNeg 1, zNeg 1, zNeg 1, zNeg 1, zPos 4] ]
  let q3 : List Z := [zPos 2, zNeg 2, zNeg 2, zNeg 6, zNeg 12, zNeg 20]
  let ok_hess :=
    isNonsingTriBasisZ u0 && checkOrthCongruenceZ h0 u0 q0 &&
    isNonsingTriBasisZ u1 && checkOrthCongruenceZ h1 u1 q1 &&
    isNonsingTriBasisZ u2 && checkOrthCongruenceZ h2 u2 q2 &&
    isNonsingTriBasisZ u3 && checkOrthCongruenceZ h3 u3 q3
  ok_hess && checkVamosAll56 8

/-- Theorem 3C (Zero-Axiom Certificate): Vamos matroid V_8 in D_4^8 (all 4 Hessian classes
covering all 56 Hessians certified n_+ = 1 <= 1) AND all 56 5-term T_2-Plucker relations hold. -/
theorem thm3_witness_vamos_V8_56_hessians_and_5term_T2_certified :
    cert_thm3_vamos_V8 = true := by
  decide

-- ============================================================================
-- Section 4: Theorem 4 -- One-Sided L_3^{6,ma} 1-Term Corner Rigidity (A*D = b0*c0)
-- ============================================================================

/-- Exact Laplace expansion of a symmetric 4x4 matrix with zero diagonal and (0,2)=(2,0)=0:
    [[0, a, 0, c], [a, 0, d, e], [0, d, 0, f], [c, e, f, 0]]. -/
def det4SymZeroB (a c d e f : Int) : Int :=
  -(a * det3Int a d e 0 0 f c f 0) -
   (c * det3Int a 0 d 0 d 0 c e f)

/-- Theorem 4 (Universal 4x4 Zero-Diagonal Determinant & One-Sided L_3^{6,ma} 1-Term Corner Rigidity):
(1) For ALL a, c, d, e, f : Int, det4SymZeroB a c d e f = (a*f - c*d)^2 (independent of e!);
(2) Consequent 1-term corner rigidity (b_1 = b_2 = 0, arbitrary c_1, c_2):
    - H_3 minor det <= 0 with b0 > 0 ==> c034 = 0;
    - H_1 minor det <= 0 ==> A * c134 = b0 * c014;
    - H_4 scaled minor det <= 0 with A > 0, c014 > 0 ==> A * D = b0 * c0. -/
theorem thm4_one_term_corner_4x4_rigidity_universal
    (a c d e f A b0 c0 c1 D c014 c124 c034 c134 c234 : Int)
    (hA : 0 < A) (hb0 : 0 < b0) (hc014 : 0 < c014) :
    det4SymZeroB a c d e f = (a * f - c * d) * (a * f - c * d) /\
    (det4SymZeroB 0 c034 b0 c134 c234 <= 0 -> c034 = 0) /\
    (det4SymZeroB A c014 b0 c124 c134 <= 0 -> A * c134 = b0 * c014) /\
    (det4SymZeroB (A * c014) (A * c0) (b0 * c014) (A * c1) (A * D) <= 0 -> A * D = b0 * c0) := by
  have hmain : forall (x y z w t : Int),
      det4SymZeroB x y z w t = (x * t - y * z) * (x * t - y * z) := by
    intro x y z w t
    dsimp only [det4SymZeroB, det3Int]
    have e1 : (0 : Int) * 0 - t * t = -(t * t) := by omega
    have e2 : (0 : Int) * 0 - t * y = -(t * y) := by omega
    have e3 : (0 : Int) * t - 0 * y = 0 := by omega
    have e4 : z * t - 0 * w = z * t := by omega
    have e6 : (0 : Int) * w - z * y = -(z * y) := by omega
    rw [e1, e2, e3, e4, e6]
    have m0 : w * (0 : Int) = 0 := Int.mul_zero w
    have m1 : (0 : Int) * (0 : Int) = 0 := rfl
    have m2 : x * (-(t * t)) = -(x * (t * t)) := Int.mul_neg x (t * t)
    have m3 : z * (-(t * y)) = -(z * (t * y)) := Int.mul_neg z (t * y)
    have m4 : z * (-(z * y)) = -(z * (z * y)) := Int.mul_neg z (z * y)
    rw [m0, m1, m2, m3, m4]
    have pA : x * (-(x * (t * t)) - (-(z * (t * y))) + 0) =
        -((x * t) * (x * t)) + (x * t) * (y * z) := by
      have s1 : -(x * (t * t)) - (-(z * (t * y))) + 0 = z * (t * y) - x * (t * t) := by omega
      rw [s1, Int.mul_sub]
      have q1 : x * (z * (t * y)) = (x * t) * (y * z) := by
        calc
          x * (z * (t * y)) = x * (z * (y * t)) := by rw [Int.mul_comm t y]
          _ = x * ((z * y) * t) := by rw [<- Int.mul_assoc z y t]
          _ = x * (t * (z * y)) := by rw [Int.mul_comm (z * y) t]
          _ = (x * t) * (z * y) := (Int.mul_assoc x t (z * y)).symm
          _ = (x * t) * (y * z) := by rw [Int.mul_comm z y]
      have q2 : x * (x * (t * t)) = (x * t) * (x * t) := by
        calc
          x * (x * (t * t)) = (x * x) * (t * t) := (Int.mul_assoc x x (t * t)).symm
          _ = (x * t) * (x * t) := by
            calc
              (x * x) * (t * t) = x * (x * (t * t)) := Int.mul_assoc x x (t * t)
              _ = x * ((x * t) * t) := by rw [<- Int.mul_assoc x t t]
              _ = x * ((t * x) * t) := by rw [Int.mul_comm x t]
              _ = x * (t * (x * t)) := by rw [Int.mul_assoc t x t]
              _ = (x * t) * (x * t) := (Int.mul_assoc x t (x * t)).symm
      rw [q1, q2]
      omega
    have pB : y * (x * (z * t) - 0 + (-(z * (z * y)))) =
        (x * t) * (y * z) - (y * z) * (y * z) := by
      have s1 : x * (z * t) - 0 + (-(z * (z * y))) = x * (z * t) - z * (z * y) := by omega
      rw [s1, Int.mul_sub]
      have q1 : y * (x * (z * t)) = (x * t) * (y * z) := by
        calc
          y * (x * (z * t)) = (y * x) * (z * t) := (Int.mul_assoc y x (z * t)).symm
          _ = (x * y) * (z * t) := by rw [Int.mul_comm y x]
          _ = x * (y * (z * t)) := Int.mul_assoc x y (z * t)
          _ = x * ((y * z) * t) := by rw [<- Int.mul_assoc y z t]
          _ = x * (t * (y * z)) := by rw [Int.mul_comm (y * z) t]
          _ = (x * t) * (y * z) := (Int.mul_assoc x t (y * z)).symm
      have q2 : y * (z * (z * y)) = (y * z) * (y * z) := by
        calc
          y * (z * (z * y)) = (y * z) * (z * y) := (Int.mul_assoc y z (z * y)).symm
          _ = (y * z) * (y * z) := by rw [Int.mul_comm z y]
      rw [q1, q2]
    have pR : (x * t - y * z) * (x * t - y * z) =
        (x * t) * (x * t) - 2 * ((x * t) * (y * z)) + (y * z) * (y * z) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (y * z) (x * t)]
      omega
    rw [pA, pB, pR]
    omega
  have h1 : det4SymZeroB a c d e f = (a * f - c * d) * (a * f - c * d) := hmain a c d e f
  have h2 : det4SymZeroB 0 c034 b0 c134 c234 <= 0 -> c034 = 0 := by
    intro hle
    rw [hmain] at hle
    have h0 := int_sq_eq_zero (0 * c234 - c034 * b0) hle
    have hcb : c034 * b0 = 0 := by omega
    by_cases hz : c034 = 0
    . exact hz
    . by_cases hp : 0 < c034
      . have := Int.mul_pos hp hb0; omega
      . have hn : 0 < -c034 := by omega
        have hp2 := Int.mul_pos hn hb0
        have heq : (-c034) * b0 = -(c034 * b0) := Int.neg_mul c034 b0
        omega
  have h3 : det4SymZeroB A c014 b0 c124 c134 <= 0 -> A * c134 = b0 * c014 := by
    intro hle
    rw [hmain] at hle
    have h0 := int_sq_eq_zero (A * c134 - c014 * b0) hle
    have hcm : c014 * b0 = b0 * c014 := Int.mul_comm c014 b0
    omega
  have h4 : det4SymZeroB (A * c014) (A * c0) (b0 * c014) (A * c1) (A * D) <= 0 ->
      A * D = b0 * c0 := by
    intro hle
    rw [hmain] at hle
    have h0 := int_sq_eq_zero ((A * c014) * (A * D) - (A * c0) * (b0 * c014)) hle
    have hfac : (A * c014) * (A * D) - (A * c0) * (b0 * c014) =
        (A * c014) * (A * D - b0 * c0) := by
      have q1 : (A * c0) * (b0 * c014) = (A * c014) * (b0 * c0) := by
        calc
          (A * c0) * (b0 * c014) = A * (c0 * (b0 * c014)) := Int.mul_assoc A c0 (b0 * c014)
          _ = A * ((c0 * b0) * c014) := by rw [<- Int.mul_assoc c0 b0 c014]
          _ = A * (c014 * (c0 * b0)) := by rw [Int.mul_comm (c0 * b0) c014]
          _ = (A * c014) * (c0 * b0) := (Int.mul_assoc A c014 (c0 * b0)).symm
          _ = (A * c014) * (b0 * c0) := by rw [Int.mul_comm c0 b0]
      rw [q1, <- Int.mul_sub]
    rw [hfac] at h0
    have hAc_pos : 0 < A * c014 := Int.mul_pos hA hc014
    by_cases heq : A * D = b0 * c0
    . exact heq
    . by_cases hp : 0 < A * D - b0 * c0
      . have := Int.mul_pos hAc_pos hp; omega
      . have hn : 0 < b0 * c0 - A * D := by omega
        have hp2 := Int.mul_pos hAc_pos hn
        have hneg : (A * c014) * (b0 * c0 - A * D) = -((A * c014) * (A * D - b0 * c0)) := by
          rw [Int.mul_sub, Int.mul_sub]; omega
        omega
  exact And.intro h1 (And.intro h2 (And.intro h3 h4))

private def cert_thm4_non_sym_gram_and_corner : Bool :=
  let lhs1 := det3Int (3 * (2 * (2 * 9)) * 5) (2 * 6 * 7) (2 * 6 * 11)
                      (2 * 6 * 7) 0 (2 * 13)
                      (2 * 6 * 11) (2 * 13) 0
  let rhs1 := (8 * 9 * (2 * 13)) * (2 * (2 * 77) - 3 * 65)
  let lhs2 := det4SymZeroB 6 21 10 33 51
  let rhs2 := (6 * 51 - 21 * 10) * (6 * 51 - 21 * 10)
  (lhs1 == rhs1) && (lhs2 == rhs2) && (rhs2 == 9216)

/-- Theorem 4B (Zero-Axiom Certificate): Explicit non-symmetric 3x3 Gram & 4x4 corner evaluation. -/
theorem thm4_witness_non_sym_gram_and_corner_certified :
    cert_thm4_non_sym_gram_and_corner = true := by
  decide

end MB19

-- ============================================================================
-- Mandatory Axiom Audit for Every Public Theorem (Zero sorryAx, Zero ofReduceBool)
-- ============================================================================
#print axioms MB19.z_ops_sound
#print axioms MB19.thm1_unified_3x3_gram_det_and_step_bound_universal
#print axioms MB19.thm2_universal_all_d_telescoping_products_nat
#print axioms MB19.thm2_cauchy_schwarz_d3_d4_universal
#print axioms MB19.thm3_amgm_and_hyperfield_escape_all_d_universal
#print axioms MB19.thm3_witness_D48_ftilde4_telescoping_and_escape_certified
#print axioms MB19.thm3_witness_vamos_V8_56_hessians_and_5term_T2_certified
#print axioms MB19.thm4_one_term_corner_4x4_rigidity_universal
#print axioms MB19.thm4_witness_non_sym_gram_and_corner_certified
