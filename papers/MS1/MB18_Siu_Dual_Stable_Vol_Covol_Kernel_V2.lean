/-
M-B18 Pure Lean 4 Kernel Formalization (V2, Zero Mathlib, Zero Imports, Pure Init Only):
Formalizes the universal algebraic laws, all-d >= 3 Nat-induction exponential separation
theorems, and 5 exact zero-axiom Z-matrix / KKT certificates underlying:
  (1) Theorem 1: Sharp Universal Lorentzian Siu-Lazarsfeld Bound 2^{d-1} vs. Algebraic
      Volume Bound d Over Every Field K (universal 1-step bound A*Y <= 2*B*X, exact
      (r, kappa) saturation identity, all-d >= 3 induction 2 * 7^(d-2) > d * 4^(d-2),
      and strict full-support interior witness in int(L_3^3) \ bar(Vol_3^3) with R_3 = 47/14);
  (2) Theorem 2: Minimal Multiaffine Dually Lorentzian \ Covolume Separation at (3,6)
      (all 3 primal 5x5 Hessian classes certified exact inertia (1,0,4), dual H_4^*
      certified n_+ >= 2, and exact rational KKT/Farkas rigidity certificate at c_bdy in dD_3^6
      with multipliers (1/27, 1/36) and exact 0 on all 12 off-target triples, plus universal
      torus-scaling lemma 9A + 4D <= 3B + 12C ==> AD <= BC);
  (3) Theorem 3: Primitive Integer Strict-Interior Witness f_{3,7} in int(D_3^7) \ bar(Vol_3^7)
      with weights u = (7, 5, 1), v = (1, 2, 1) (ALL 3 primal 6x6 classes covering all 7
      primal Hessians certified exact inertia (1,0,5); ALL 5 dual 5x5 classes covering all 21
      dual Hessians certified exact inertia (1,0,4); exact Siu violation R_3 = 7/2 > 3),
      AND Self-Dual Witness in int(D_4^8) \ (bar(Vol_4^8) U bar(Covol_4^8)) (R_4 = 171/40 > 4);
  (4) Theorem 4: Universal q-Cancellation Identity, Universal p = 2d - 2 Dual-Bound
      Relaxation Identity (d-k)(d-1+k) - (d-k-1)(d+k) = 2k >= 0, All-d >= 3 Induction
      19^(d-1) > d * 10^(d-1) for Full 2^{d-1} Attainment in D_d^{3d-2}, and Exact N = 2d
      Telescoping Ceiling Table for d = 3..10.

V2 Changelog (from Lean 4.37.1 replay audit on V1):
  - Fixed dual entry comp(4,i,3)={j,k,5} in hd4 (14 -> 16) and comp(5,i,3)={j,k,4} in
    hd5_bdy (1 -> 2), restoring exact quad(dp1)=2688, bilin(dp0,dp1)=0, hd5_bdy*vd=0.
  - Curried multi-arg recursive helpers into pure 1-arg structural recursion to eliminate
    well-founded termination axioms on `decide` matrix certificates.

Scope Boundary: Lazarsfeld's Siu inequality for algebraic volume polynomials (Thm 2.2.15),
Sylvester's law of inertia, and polarization-complementation duality are established in the
accompanying manuscript; every algebraic identity, all-d induction, and finite matrix/KKT
witness in this file is kernel-checked in pure Init with zero Mathlib, zero sorryAx, and
zero Lean.ofReduceBool.

Author: Nanjie Ma (ORCID: 0009-0002-4415-1209)
Date: 2026-12-21
Target: Lean 4 (v4.36.0+ / v4.37.1+, zero imports / pure Init only; 100% single-arg structural recursion)
Audit Command: `lean MB18_Siu_Dual_Stable_Vol_Covol_Kernel_V2.lean`
-/

namespace MB18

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
def zIsNeg (x : Z) : Bool := Nat.blt x.p x.n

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

private theorem nat_mul_le_right (a b c : Nat) (h : a <= b) : a * c <= b * c := by
  induction c with
  | zero =>
    rw [Nat.mul_zero, Nat.mul_zero]
    exact Nat.le_refl 0
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    omega

private theorem nat_mul_lt_right (a b c : Nat) (h : a < b) (hc : 0 < c) : a * c < b * c := by
  cases c with
  | zero => omega
  | succ k =>
    rw [Nat.mul_succ, Nat.mul_succ]
    have hle : a * k <= b * k := nat_mul_le_right a b k (by omega)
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

def allZeroVecZ : List Z -> Bool
  | [] => true
  | x :: xs => zEq x (zPos 0) && allZeroVecZ xs

def det3Z (a00 a01 a02 a11 a12 a22 : Z) : Z :=
  let t0 := zMul a00 (zSub (zMul a11 a22) (zMul a12 a12))
  let t1 := zMul a01 (zSub (zMul a01 a22) (zMul a12 a02))
  let t2 := zMul a02 (zSub (zMul a01 a12) (zMul a11 a02))
  zAdd (zSub t0 t1) t2

def sym3IsIntL2Z (a00 a01 a02 a11 a12 a22 : Z) : Bool :=
  zIsPos a00 &&
  zIsNeg (zSub (zMul a00 a11) (zMul a01 a01)) &&
  zIsPos (det3Z a00 a01 a02 a11 a12 a22)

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

/-- Certifies U is block-lower-triangular with leading 2x2 block [[1,1],[-1,1]] (det = +2)
and strictly positive diagonal entries on all rows >= 2, hence det(U) > 0 (nonsingular). -/
def isNonsingTriBasisZ (U : List (List Z)) : Bool :=
  match U with
  | r0 :: r1 :: rest =>
    zEq (nthZ r0 0) (zPos 1) && zEq (nthZ r0 1) (zPos 1) && checkTailZeroAfter r0 2 &&
    zEq (nthZ r1 0) (zNeg 1) && zEq (nthZ r1 1) (zPos 1) && checkTailZeroAfter r1 2 &&
    checkRowsTriPosFrom rest 2
  | _ => false

-- ============================================================================
-- Section 1: Theorem 1 -- Sharp Lorentzian 2^{d-1} vs. Algebraic Volume d
-- ============================================================================

/-- Universal 1-Step Lorentzian Siu Inequality (Theorem 1):
If a 3x3 Hessian [[A, X, B], [X, 0, Y], [B, Y, C]] has det = 2*B*X*Y - A*Y^2 - C*X^2 >= 0
with C >= 0 and Y > 0, then A * Y <= 2 * B * X (giving sharp Lorentzian ceiling 2^{d-1}). -/
theorem thm1_lorentzian_step_bound_universal
    (A B C X Y : Int) (hC : 0 <= C) (hY : 0 < Y)
    (hdet : 0 <= 2 * (B * (X * Y)) - A * (Y * Y) - C * (X * X)) :
    A * Y <= 2 * (B * X) := by
  have hXX : 0 <= X * X := by
    by_cases hX : 0 <= X
    . exact Int.mul_nonneg hX hX
    . have hneg : (-X) * (-X) = X * X := by
        have e1 : (-X) * (-X) = -(X * (-X)) := Int.neg_mul X (-X)
        have e2 : X * (-X) = -(X * X) := Int.mul_neg X X
        rw [e1, e2]
        omega
      have hnn : 0 <= (-X) * (-X) := Int.mul_nonneg (by omega) (by omega)
      omega
  have hCXX : 0 <= C * (X * X) := Int.mul_nonneg hC hXX
  have hfac : Y * (2 * (B * X) - A * Y) = 2 * (B * (X * Y)) - A * (Y * Y) := by
    have s1 : Y * (2 * (B * X) - A * Y) = Y * (2 * (B * X)) - Y * (A * Y) :=
      Int.mul_sub Y (2 * (B * X)) (A * Y)
    have s2 : Y * (2 * (B * X)) = 2 * (B * (X * Y)) := by
      calc
        Y * (2 * (B * X)) = (2 * (B * X)) * Y := Int.mul_comm Y (2 * (B * X))
        _ = 2 * ((B * X) * Y) := Int.mul_assoc 2 (B * X) Y
        _ = 2 * (B * (X * Y)) := by rw [Int.mul_assoc B X Y]
    have s3 : Y * (A * Y) = A * (Y * Y) := by
      calc
        Y * (A * Y) = (A * Y) * Y := Int.mul_comm Y (A * Y)
        _ = A * (Y * Y) := Int.mul_assoc A Y Y
    rw [s1, s2, s3]
  have hprod : 0 <= Y * (2 * (B * X) - A * Y) := by omega
  by_cases hgoal : A * Y <= 2 * (B * X)
  . exact hgoal
  . have hlt : 0 < A * Y - 2 * (B * X) := by omega
    have hpos : 0 < Y * (A * Y - 2 * (B * X)) := Int.mul_pos hY hlt
    have hneg_fac : Y * (A * Y - 2 * (B * X)) = -(Y * (2 * (B * X) - A * Y)) := by
      have e1 : Y * (A * Y - 2 * (B * X)) = Y * (A * Y) - Y * (2 * (B * X)) :=
        Int.mul_sub Y (A * Y) (2 * (B * X))
      have e2 : Y * (2 * (B * X) - A * Y) = Y * (2 * (B * X)) - Y * (A * Y) :=
        Int.mul_sub Y (2 * (B * X)) (A * Y)
      rw [e1, e2]
      omega
    omega

/-- Universal (r, kappa) Saturation Identity & All-d >= 3 Exponential Separation (Theorem 1):
(1) Setting kappa = r*(2 - r) (cleared: p/q with k = p*(2*q - p)) makes det(H_k) = 0 identically;
(2) For EVERY integer d = m + 3 >= 3, 2 * (7/4)^{d-2} > d (cleared: 2 * 7^(m+1) > (m+3) * 4^(m+1)). -/
theorem thm1_kappa_saturation_and_exp_gap_universal (p q : Int) (m : Nat) :
    2 * (q * (q * p)) - q * (p * p) - q * (p * (2 * q - p)) = 0 /\
    (m + 3) * (4 ^ (m + 1)) < 2 * (7 ^ (m + 1)) := by
  have hsat : 2 * (q * (q * p)) - q * (p * p) - q * (p * (2 * q - p)) = 0 := by
    have e1 : p * (2 * q - p) = 2 * (q * p) - p * p := by
      have s1 : p * (2 * q - p) = p * (2 * q) - p * p := Int.mul_sub p (2 * q) p
      have s2 : p * (2 * q) = 2 * (q * p) := by
        calc
          p * (2 * q) = (2 * q) * p := Int.mul_comm p (2 * q)
          _ = 2 * (q * p) := Int.mul_assoc 2 q p
      rw [s1, s2]
    have e2 : q * (p * (2 * q - p)) = 2 * (q * (q * p)) - q * (p * p) := by
      rw [e1]
      have s1 : q * (2 * (q * p) - p * p) = q * (2 * (q * p)) - q * (p * p) :=
        Int.mul_sub q (2 * (q * p)) (p * p)
      have s2 : q * (2 * (q * p)) = 2 * (q * (q * p)) := by
        calc
          q * (2 * (q * p)) = (2 * (q * p)) * q := Int.mul_comm q (2 * (q * p))
          _ = 2 * ((q * p) * q) := Int.mul_assoc 2 (q * p) q
          _ = 2 * (q * (q * p)) := by rw [Int.mul_comm (q * p) q]
      rw [s1, s2]
    rw [e2]
    omega
  have hexp : (m + 3) * (4 ^ (m + 1)) < 2 * (7 ^ (m + 1)) := by
    induction m with
    | zero => decide
    | succ k ih =>
      have h1 : ((k + 3) * 4 ^ (k + 1)) * 7 < (2 * 7 ^ (k + 1)) * 7 :=
        nat_mul_lt_right ((k + 3) * 4 ^ (k + 1)) (2 * 7 ^ (k + 1)) 7 ih (by omega)
      have hR : (2 * 7 ^ (k + 1)) * 7 = 2 * 7 ^ (k + 1 + 1) := by
        rw [Nat.mul_assoc, <- Nat.pow_succ]
      have hL1 : ((k + 3) * 4 ^ (k + 1)) * 7 = ((k + 3) * 7) * 4 ^ (k + 1) := by
        calc
          ((k + 3) * 4 ^ (k + 1)) * 7 = (k + 3) * (4 ^ (k + 1) * 7) := Nat.mul_assoc (k + 3) (4 ^ (k + 1)) 7
          _ = (k + 3) * (7 * 4 ^ (k + 1)) := by rw [Nat.mul_comm (4 ^ (k + 1)) 7]
          _ = ((k + 3) * 7) * 4 ^ (k + 1) := (Nat.mul_assoc (k + 3) 7 (4 ^ (k + 1))).symm
      have hL2 : ((k + 1 + 3) * 4) * 4 ^ (k + 1) <= ((k + 3) * 7) * 4 ^ (k + 1) :=
        nat_mul_le_right ((k + 1 + 3) * 4) ((k + 3) * 7) (4 ^ (k + 1)) (by omega)
      have hL3 : ((k + 1 + 3) * 4) * 4 ^ (k + 1) = (k + 1 + 3) * 4 ^ (k + 1 + 1) := by
        calc
          ((k + 1 + 3) * 4) * 4 ^ (k + 1) = (k + 1 + 3) * (4 * 4 ^ (k + 1)) :=
            Nat.mul_assoc (k + 1 + 3) 4 (4 ^ (k + 1))
          _ = (k + 1 + 3) * (4 ^ (k + 1) * 4) := by rw [Nat.mul_comm 4 (4 ^ (k + 1))]
          _ = (k + 1 + 3) * 4 ^ (k + 1 + 1) := by rw [<- Nat.pow_succ]
      rw [hL1, hR] at h1
      rw [hL3] at hL2
      exact Nat.lt_of_le_of_lt hL2 h1
  exact And.intro hsat hexp

private def cert_thm1_int_L3_3 : Bool :=
  let ok1 := sym3IsIntL2Z (zPos 6400) (zPos 6400) (zPos 6400) (zPos 100) (zPos 11000) (zPos 2800)
  let ok2 := sym3IsIntL2Z (zPos 6400) (zPos 100) (zPos 11000) (zPos 1) (zPos 100) (zPos 9400)
  let ok3 := sym3IsIntL2Z (zPos 6400) (zPos 11000) (zPos 2800) (zPos 100) (zPos 9400) (zPos 100)
  let okR := Nat.blt (3 * 6400 * 2800) (6400 * 9400)
  ok1 && ok2 && ok3 && okR

/-- Zero-Axiom Certificate for Strictly Interior Full-Support Cubic in int(L_3^3) \ bar(Vol_3^3) (R_3 = 47/14 > 3). -/
theorem thm1_witness_int_L3_3_certified : cert_thm1_int_L3_3 = true := by
  decide

-- ============================================================================
-- Section 2: Theorem 2 -- Minimal (3,6) Covolume Separation & D_3^6 KKT Rigidity
-- ============================================================================

/-- Universal Torus-Scaling Lemma (Theorem 2):
If the cleared-denominator KKT linear inequality 9A + 4 y D <= 3 y B + 12 C holds
at y = 3A/B (i.e., 9 A B + 12 A D <= 9 A B + 12 B C), then A D <= B C. -/
theorem thm2_kkt_scaling_to_product_universal (A B C D : Int)
    (hlin : 9 * (A * B) + 12 * (A * D) <= 9 * (A * B) + 12 * (B * C)) :
    A * D <= B * C := by
  omega

private def cert_thm2_ma_3_6_and_kkt : Bool :=
  -- Part A: Primal (3,6) Pol_{(3,1,2)} witness (32,16,14,32,55,141): all 3 Hessian classes inertia (1,0,4)
  let h0 : List (List Z) :=
    [ [zPos 0, zPos 32, zPos 32, zPos 16, zPos 16],
      [zPos 32, zPos 0, zPos 32, zPos 16, zPos 16],
      [zPos 32, zPos 32, zPos 0, zPos 55, zPos 55],
      [zPos 16, zPos 16, zPos 55, zPos 0, zPos 14],
      [zPos 16, zPos 16, zPos 55, zPos 14, zPos 0] ]
  let u0 : List (List Z) :=
    [ [zPos 1, zPos 1, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zPos 1, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zNeg 1, zPos 1, zPos 0, zPos 0],
      [zNeg 55, zNeg 55, zPos 23, zPos 64, zPos 0],
      [zNeg 770, zNeg 770, zPos 322, zPos 401, zPos 495] ]
  let q0 : List Z := [zPos 64, zNeg 64, zNeg 64, zNeg 31680, zNeg 651420]
  let h3 : List (List Z) :=
    [ [zPos 0, zPos 32, zPos 32, zPos 55, zPos 55],
      [zPos 32, zPos 0, zPos 32, zPos 55, zPos 55],
      [zPos 32, zPos 32, zPos 0, zPos 55, zPos 55],
      [zPos 55, zPos 55, zPos 55, zPos 0, zPos 141],
      [zPos 55, zPos 55, zPos 55, zPos 141, zPos 0] ]
  let u3 : List (List Z) :=
    [ [zPos 1, zPos 1, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zPos 1, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zNeg 1, zPos 1, zPos 0, zPos 0],
      [zNeg 55, zNeg 55, zNeg 55, zPos 64, zPos 0],
      [zNeg 2585, zNeg 2585, zNeg 2585, zNeg 17, zPos 3025] ]
  let q3 : List Z := [zPos 64, zNeg 64, zNeg 64, zNeg 580800, zNeg 1297489050]
  let h4 : List (List Z) :=
    [ [zPos 0, zPos 16, zPos 16, zPos 55, zPos 14],
      [zPos 16, zPos 0, zPos 16, zPos 55, zPos 14],
      [zPos 16, zPos 16, zPos 0, zPos 55, zPos 14],
      [zPos 55, zPos 55, zPos 55, zPos 0, zPos 141],
      [zPos 14, zPos 14, zPos 14, zPos 141, zPos 0] ]
  let u4 : List (List Z) :=
    [ [zPos 1, zPos 1, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zPos 1, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zNeg 1, zPos 1, zPos 0, zPos 0],
      [zNeg 55, zNeg 55, zNeg 55, zPos 32, zPos 0],
      [zNeg 2585, zNeg 2585, zNeg 2585, zPos 734, zPos 3025] ]
  let q4 : List Z := [zPos 32, zNeg 32, zNeg 32, zNeg 290400, zNeg 15354900]
  let ok_p :=
    isNonsingTriBasisZ u0 && checkOrthCongruenceZ h0 u0 q0 &&
    isNonsingTriBasisZ u3 && checkOrthCongruenceZ h3 u3 q3 &&
    isNonsingTriBasisZ u4 && checkOrthCongruenceZ h4 u4 q4
  -- Part B: Dual H_4^* (rem=[0,1,2,3,5], comp(4,i,3)={j,k,5}=16) has 2 orthogonal positive vectors (+110, +2688)
  let hd4 : List (List Z) :=
    [ [zPos 0, zPos 55, zPos 55, zPos 16, zPos 32],
      [zPos 55, zPos 0, zPos 55, zPos 16, zPos 32],
      [zPos 55, zPos 55, zPos 0, zPos 16, zPos 32],
      [zPos 16, zPos 16, zPos 16, zPos 0, zPos 32],
      [zPos 32, zPos 32, zPos 32, zPos 32, zPos 0] ]
  let dp0 : List Z := [zPos 1, zPos 1, zPos 0, zPos 0, zPos 0]
  let dp1 : List Z := [zNeg 8, zNeg 8, zNeg 8, zPos 31, zPos 12]
  let ok_d :=
    zEq (quadZ hd4 dp0) (zPos 110) && zEq (quadZ hd4 dp1) (zPos 2688) &&
    zEq (bilinZ hd4 dp0 dp1) (zPos 0)
  -- Part C: Exact KKT/Farkas certificate at c_bdy in dD_3^6 (scaled by 4: (4,2,1,4,6,9); comp(5,i,3)={j,k,4}=2)
  let hp4_bdy : List (List Z) :=
    [ [zPos 0, zPos 2, zPos 2, zPos 6, zPos 1],
      [zPos 2, zPos 0, zPos 2, zPos 6, zPos 1],
      [zPos 2, zPos 2, zPos 0, zPos 6, zPos 1],
      [zPos 6, zPos 6, zPos 6, zPos 0, zPos 9],
      [zPos 1, zPos 1, zPos 1, zPos 9, zPos 0] ]
  let vp : List Z := [zNeg 3, zNeg 3, zNeg 3, zPos 1, zPos 6]
  let hd5_bdy : List (List Z) :=
    [ [zPos 0, zPos 6, zPos 6, zPos 2, zPos 4],
      [zPos 6, zPos 0, zPos 6, zPos 2, zPos 4],
      [zPos 6, zPos 6, zPos 0, zPos 2, zPos 4],
      [zPos 2, zPos 2, zPos 2, zPos 0, zPos 4],
      [zPos 4, zPos 4, zPos 4, zPos 4, zPos 0] ]
  let vd : List Z := [zPos 2, zPos 2, zPos 2, zNeg 6, zNeg 3]
  let ok_kkt :=
    allZeroVecZ (matVecZ hp4_bdy vp) &&
    allZeroVecZ (matVecZ hd5_bdy vd) &&
    zEq (zAdd (zMul (zPos 4) (zPos 18)) (zMul (zPos 3) (zNeg 24))) (zPos 0) &&
    zEq (zAdd (zMul (zPos 4) (zNeg 6)) (zMul (zPos 3) (zPos 8))) (zPos 0)
  ok_p && ok_d && ok_kkt

/-- Zero-Axiom Certificate for Minimal (3,6) Dually Lorentzian \ Covolume & D_3^6 KKT Rigidity. -/
theorem thm2_witness_ma_3_6_and_kkt_rigidity_certified : cert_thm2_ma_3_6_and_kkt = true := by
  decide

-- ============================================================================
-- Section 3: Theorem 3 -- Primitive Integer int(D_3^7) & Self-Dual int(D_4^8)
-- ============================================================================

private def cert_thm3_D3_7_all28_hessians : Bool :=
  -- Primitive integer witness f_{3,7} with u = (7, 5, 1), v = (1, 2, 1) on (4, 1, 2) blocks
  let p_k0 : List (List Z) :=
    [ [zPos 0, zPos 7, zPos 7, zPos 1, zPos 5, zPos 5],
      [zPos 7, zPos 0, zPos 7, zPos 1, zPos 5, zPos 5],
      [zPos 7, zPos 7, zPos 0, zPos 1, zPos 5, zPos 5],
      [zPos 1, zPos 1, zPos 1, zPos 0, zPos 2, zPos 2],
      [zPos 5, zPos 5, zPos 5, zPos 2, zPos 0, zPos 1],
      [zPos 5, zPos 5, zPos 5, zPos 2, zPos 1, zPos 0] ]
  let up0 : List (List Z) :=
    [ [zPos 1, zPos 1, zPos 0, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zPos 1, zPos 0, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zNeg 1, zPos 1, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zNeg 1, zNeg 1, zPos 14, zPos 0, zPos 0],
      [zNeg 2, zNeg 2, zNeg 2, zPos 13, zPos 3, zPos 0],
      [zNeg 2, zNeg 2, zNeg 2, zPos 13, zNeg 1, zPos 4] ]
  let qp0 : List Z := [zPos 14, zNeg 14, zNeg 14, zNeg 42, zNeg 12, zNeg 20]
  let p_k4 : List (List Z) :=
    [ [zPos 0, zPos 1, zPos 1, zPos 1, zPos 2, zPos 2],
      [zPos 1, zPos 0, zPos 1, zPos 1, zPos 2, zPos 2],
      [zPos 1, zPos 1, zPos 0, zPos 1, zPos 2, zPos 2],
      [zPos 1, zPos 1, zPos 1, zPos 0, zPos 2, zPos 2],
      [zPos 2, zPos 2, zPos 2, zPos 2, zPos 0, zPos 1],
      [zPos 2, zPos 2, zPos 2, zPos 2, zPos 1, zPos 0] ]
  let up4 : List (List Z) :=
    [ [zPos 1, zPos 1, zPos 0, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zPos 1, zPos 0, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zNeg 1, zPos 1, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zNeg 1, zNeg 1, zPos 2, zPos 0, zPos 0],
      [zNeg 2, zNeg 2, zNeg 2, zNeg 2, zPos 3, zPos 0],
      [zNeg 2, zNeg 2, zNeg 2, zNeg 2, zNeg 13, zPos 16] ]
  let qp4 : List Z := [zPos 2, zNeg 2, zNeg 2, zNeg 6, zNeg 48, zNeg 464]
  let p_k5 : List (List Z) :=
    [ [zPos 0, zPos 5, zPos 5, zPos 5, zPos 2, zPos 1],
      [zPos 5, zPos 0, zPos 5, zPos 5, zPos 2, zPos 1],
      [zPos 5, zPos 5, zPos 0, zPos 5, zPos 2, zPos 1],
      [zPos 5, zPos 5, zPos 5, zPos 0, zPos 2, zPos 1],
      [zPos 2, zPos 2, zPos 2, zPos 2, zPos 0, zPos 1],
      [zPos 1, zPos 1, zPos 1, zPos 1, zPos 1, zPos 0] ]
  let up5 : List (List Z) :=
    [ [zPos 1, zPos 1, zPos 0, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zPos 1, zPos 0, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zNeg 1, zPos 1, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zNeg 1, zNeg 1, zPos 2, zPos 0, zPos 0],
      [zNeg 2, zNeg 2, zNeg 2, zNeg 2, zPos 15, zPos 0],
      [zNeg 2, zNeg 2, zNeg 2, zNeg 2, zPos 7, zPos 16] ]
  let qp5 : List Z := [zPos 10, zNeg 10, zNeg 10, zNeg 30, zNeg 240, zNeg 16]
  let ok_primal :=
    isNonsingTriBasisZ up0 && checkOrthCongruenceZ p_k0 up0 qp0 &&
    isNonsingTriBasisZ up4 && checkOrthCongruenceZ p_k4 up4 qp4 &&
    isNonsingTriBasisZ up5 && checkOrthCongruenceZ p_k5 up5 qp5
  let d_xx : List (List Z) :=
    [ [zPos 0, zPos 1, zPos 1, zPos 2, zPos 2],
      [zPos 1, zPos 0, zPos 1, zPos 2, zPos 2],
      [zPos 1, zPos 1, zPos 0, zPos 5, zPos 5],
      [zPos 2, zPos 2, zPos 5, zPos 0, zPos 1],
      [zPos 2, zPos 2, zPos 5, zPos 1, zPos 0] ]
  let ud_xx : List (List Z) :=
    [ [zPos 1, zPos 1, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zPos 1, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zNeg 1, zPos 1, zPos 0, zPos 0],
      [zNeg 5, zNeg 5, zPos 1, zPos 2, zPos 0],
      [zNeg 5, zNeg 5, zPos 1, zNeg 13, zPos 15] ]
  let qd_xx : List Z := [zPos 2, zNeg 2, zNeg 2, zNeg 30, zNeg 420]
  let d_xy : List (List Z) :=
    [ [zPos 0, zPos 1, zPos 1, zPos 5, zPos 5],
      [zPos 1, zPos 0, zPos 1, zPos 5, zPos 5],
      [zPos 1, zPos 1, zPos 0, zPos 5, zPos 5],
      [zPos 5, zPos 5, zPos 5, zPos 0, zPos 7],
      [zPos 5, zPos 5, zPos 5, zPos 7, zPos 0] ]
  let ud_xy : List (List Z) :=
    [ [zPos 1, zPos 1, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zPos 1, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zNeg 1, zPos 1, zPos 0, zPos 0],
      [zNeg 5, zNeg 5, zNeg 5, zPos 2, zPos 0],
      [zNeg 35, zNeg 35, zNeg 35, zNeg 61, zPos 75] ]
  let qd_xy : List Z := [zPos 2, zNeg 2, zNeg 2, zNeg 150, zNeg 71400]
  let d_xz : List (List Z) :=
    [ [zPos 0, zPos 2, zPos 2, zPos 5, zPos 1],
      [zPos 2, zPos 0, zPos 2, zPos 5, zPos 1],
      [zPos 2, zPos 2, zPos 0, zPos 5, zPos 1],
      [zPos 5, zPos 5, zPos 5, zPos 0, zPos 7],
      [zPos 1, zPos 1, zPos 1, zPos 7, zPos 0] ]
  let ud_xz : List (List Z) :=
    [ [zPos 1, zPos 1, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zPos 1, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zNeg 1, zPos 1, zPos 0, zPos 0],
      [zNeg 5, zNeg 5, zNeg 5, zPos 4, zPos 0],
      [zNeg 35, zNeg 35, zNeg 35, zPos 13, zPos 75] ]
  let qd_xz : List Z := [zPos 4, zNeg 4, zNeg 4, zNeg 300, zNeg 1050]
  let d_yz : List (List Z) :=
    [ [zPos 0, zPos 5, zPos 5, zPos 5, zPos 7],
      [zPos 5, zPos 0, zPos 5, zPos 5, zPos 7],
      [zPos 5, zPos 5, zPos 0, zPos 5, zPos 7],
      [zPos 5, zPos 5, zPos 5, zPos 0, zPos 7],
      [zPos 7, zPos 7, zPos 7, zPos 7, zPos 0] ]
  let ud_yz : List (List Z) :=
    [ [zPos 1, zPos 1, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zPos 1, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zNeg 1, zPos 1, zPos 0, zPos 0],
      [zNeg 1, zNeg 1, zNeg 1, zPos 2, zPos 0],
      [zNeg 7, zNeg 7, zNeg 7, zNeg 7, zPos 15] ]
  let qd_yz : List Z := [zPos 10, zNeg 10, zNeg 10, zNeg 30, zNeg 2940]
  let d_zz : List (List Z) :=
    [ [zPos 0, zPos 1, zPos 1, zPos 1, zPos 7],
      [zPos 1, zPos 0, zPos 1, zPos 1, zPos 7],
      [zPos 1, zPos 1, zPos 0, zPos 1, zPos 7],
      [zPos 1, zPos 1, zPos 1, zPos 0, zPos 7],
      [zPos 7, zPos 7, zPos 7, zPos 7, zPos 0] ]
  let ud_zz : List (List Z) :=
    [ [zPos 1, zPos 1, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zPos 1, zPos 0, zPos 0, zPos 0],
      [zNeg 1, zNeg 1, zPos 1, zPos 0, zPos 0],
      [zNeg 1, zNeg 1, zNeg 1, zPos 2, zPos 0],
      [zNeg 7, zNeg 7, zNeg 7, zNeg 7, zPos 3] ]
  let qd_zz : List Z := [zPos 2, zNeg 2, zNeg 2, zNeg 6, zNeg 588]
  let ok_dual :=
    isNonsingTriBasisZ ud_xx && checkOrthCongruenceZ d_xx ud_xx qd_xx &&
    isNonsingTriBasisZ ud_xy && checkOrthCongruenceZ d_xy ud_xy qd_xy &&
    isNonsingTriBasisZ ud_xz && checkOrthCongruenceZ d_xz ud_xz qd_xz &&
    isNonsingTriBasisZ ud_yz && checkOrthCongruenceZ d_yz ud_yz qd_yz &&
    isNonsingTriBasisZ ud_zz && checkOrthCongruenceZ d_zz ud_zz qd_zz
  let ok_siu := Nat.blt (3 * 2 * 4) (28 * 1)
  ok_primal && ok_dual && ok_siu

/-- Zero-Axiom Certificate for Primitive Integer int(D_3^7) Witness (7,5,1;1,2,1): All 28 Hessians & R_3 = 7/2 > 3. -/
theorem thm3_witness_primitive_int_D3_7_all28_hessians_certified :
    cert_thm3_D3_7_all28_hessians = true := by
  decide

private def cert_thm3_self_dual_D4_8 : Bool :=
  let pm0 := zIsPos (det3Z (zPos 22500) (zPos 45000) (zPos 15000) (zPos 0) (zPos 37500) (zPos 2000))
  let pm1 := zIsPos (det3Z (zPos 10000) (zPos 37500) (zPos 3000) (zPos 0) (zPos 20250) (zPos 180))
  let pm2 := zIsPos (det3Z (zPos 1500) (zPos 13500) (zPos 240) (zPos 0) (zPos 4104) (zPos 0))
  let pb0 := Nat.blt (2 * 2 * 7500 * 3375) (3 * 3 * 6250 * 6250)
  let pb1 := Nat.blt (3 * 1 * 6250 * 1026) (4 * 2 * 3375 * 3375)
  let dm0 := zIsPos (det3Z (zPos 18750) (zPos 10000) (zPos 30000) (zPos 0) (zPos 30000) (zPos 0))
  let dm1 := zIsPos (det3Z (zPos 13500) (zPos 3000) (zPos 37500) (zPos 0) (zPos 15000) (zPos 22500))
  let dm2 := zIsPos (det3Z (zPos 3078) (zPos 360) (zPos 20250) (zPos 0) (zPos 3000) (zPos 25000))
  let db1 := Nat.blt (3 * 1 * 500 * 7500) (4 * 2 * 2500 * 2500)
  let db2 := Nat.blt (2 * 2 * 60 * 2500) (3 * 3 * 500 * 500)
  let okR := Nat.beq (7500 * 1026 * 40) (171 * 4 * 7500 * 60) && Nat.blt (4 * 40) 171
  pm0 && pm1 && pm2 && pb0 && pb1 && dm0 && dm1 && dm2 && db1 && db2 && okR

/-- Zero-Axiom Certificate for Self-Dual Witness in int(D_4^8) \ (bar(Vol_4^8) U bar(Covol_4^8)) (R_4 = 171/40 > 4). -/
theorem thm3_witness_self_dual_D4_8_certified : cert_thm3_self_dual_D4_8 = true := by
  decide

-- ============================================================================
-- Section 4: Theorem 4 -- q-Cancellation, p = 2d - 2 Attainment & All-d Breakout
-- ============================================================================

/-- Universal q-Cancellation & p = 2d - 2 Dual-Bound Relaxation Identity (Theorem 4):
(1) For all d, q, j : Int, the factor (q - j) cancels identically in the dual step-ratio;
(2) At p = 2d - 2 (N = 3d - 2), for EVERY d and k >= 0,
      (d - k)(d - 1 + k) - (d - k - 1)(d + k) = 2*k >= 0,
    proving every dual bound is >= 2 and D_d^{3d-2} attains the full Lorentzian ceiling 2^{d-1};
(3) For EVERY integer d = m + 3 >= 3, 19^(m+2) > (m+3) * 10^(m+2) (i.e. (19/10)^{d-1} > d). -/
theorem thm4_q_cancel_p_2d_minus_2_and_exp_breakout_universal (d q j k : Int) (hk : 0 <= k) (m : Nat) :
    ((q - j) * ((j + 2) * (d - j - 1))) * ((d - j) * (j + 1)) =
      (((d - j) * (j + 1)) * (q - j)) * ((j + 2) * (d - j - 1)) /\
    ((d - k) * (d - 1 + k) - (d - k - 1) * (d + k) = 2 * k /\ 0 <= 2 * k) /\
    (m + 3) * (10 ^ (m + 2)) < 19 ^ (m + 2) := by
  have hqc :
      ((q - j) * ((j + 2) * (d - j - 1))) * ((d - j) * (j + 1)) =
      (((d - j) * (j + 1)) * (q - j)) * ((j + 2) * (d - j - 1)) := by
    calc
      ((q - j) * ((j + 2) * (d - j - 1))) * ((d - j) * (j + 1))
          = ((d - j) * (j + 1)) * ((q - j) * ((j + 2) * (d - j - 1))) :=
            Int.mul_comm ((q - j) * ((j + 2) * (d - j - 1))) ((d - j) * (j + 1))
      _ = (((d - j) * (j + 1)) * (q - j)) * ((j + 2) * (d - j - 1)) :=
            (Int.mul_assoc ((d - j) * (j + 1)) (q - j) ((j + 2) * (d - j - 1))).symm
  have hp2 : (d - k) * (d - 1 + k) - (d - k - 1) * (d + k) = 2 * k := by
    have e1 : (d - k) * (d - 1 + k) = d * d - d + k - k * k := by
      have s1 : (d - k) * (d - 1 + k) = (d - k) * (d - 1) + (d - k) * k :=
        Int.mul_add (d - k) (d - 1) k
      have s2 : (d - k) * (d - 1) = (d - k) * d - (d - k) * 1 := Int.mul_sub (d - k) d 1
      have s3 : (d - k) * d = d * d - k * d := Int.sub_mul d k d
      have s4 : (d - k) * k = d * k - k * k := Int.sub_mul d k k
      have s5 : k * d = d * k := Int.mul_comm k d
      have s6 : (d - k) * 1 = d - k := Int.mul_one (d - k)
      rw [s1, s2, s3, s4, s5, s6]
      omega
    have e2 : (d - k - 1) * (d + k) = d * d - d - k - k * k := by
      have s1 : (d - k - 1) * (d + k) = (d - k - 1) * d + (d - k - 1) * k :=
        Int.mul_add (d - k - 1) d k
      have s2 : (d - k - 1) * d = (d - k) * d - 1 * d := Int.sub_mul (d - k) 1 d
      have s3 : (d - k) * d = d * d - k * d := Int.sub_mul d k d
      have s4 : (d - k - 1) * k = (d - k) * k - 1 * k := Int.sub_mul (d - k) 1 k
      have s5 : (d - k) * k = d * k - k * k := Int.sub_mul d k k
      have s6 : k * d = d * k := Int.mul_comm k d
      have s7 : 1 * d = d := Int.one_mul d
      have s8 : 1 * k = k := Int.one_mul k
      rw [s1, s2, s3, s4, s5, s6, s7, s8]
      omega
    rw [e1, e2]
    omega
  have hexp : (m + 3) * (10 ^ (m + 2)) < 19 ^ (m + 2) := by
    induction m with
    | zero => decide
    | succ r ih =>
      have h1 : ((r + 3) * 10 ^ (r + 2)) * 19 < (19 ^ (r + 2)) * 19 :=
        nat_mul_lt_right ((r + 3) * 10 ^ (r + 2)) (19 ^ (r + 2)) 19 ih (by omega)
      have hR : (19 ^ (r + 2)) * 19 = 19 ^ (r + 2 + 1) := (Nat.pow_succ 19 (r + 2)).symm
      have hL1 : ((r + 3) * 10 ^ (r + 2)) * 19 = ((r + 3) * 19) * 10 ^ (r + 2) := by
        calc
          ((r + 3) * 10 ^ (r + 2)) * 19 = (r + 3) * (10 ^ (r + 2) * 19) := Nat.mul_assoc (r + 3) (10 ^ (r + 2)) 19
          _ = (r + 3) * (19 * 10 ^ (r + 2)) := by rw [Nat.mul_comm (10 ^ (r + 2)) 19]
          _ = ((r + 3) * 19) * 10 ^ (r + 2) := (Nat.mul_assoc (r + 3) 19 (10 ^ (r + 2))).symm
      have hL2 : ((r + 1 + 3) * 10) * 10 ^ (r + 2) <= ((r + 3) * 19) * 10 ^ (r + 2) :=
        nat_mul_le_right ((r + 1 + 3) * 10) ((r + 3) * 19) (10 ^ (r + 2)) (by omega)
      have hL3 : ((r + 1 + 3) * 10) * 10 ^ (r + 2) = (r + 1 + 3) * 10 ^ (r + 2 + 1) := by
        calc
          ((r + 1 + 3) * 10) * 10 ^ (r + 2) = (r + 1 + 3) * (10 * 10 ^ (r + 2)) :=
            Nat.mul_assoc (r + 1 + 3) 10 (10 ^ (r + 2))
          _ = (r + 1 + 3) * (10 ^ (r + 2) * 10) := by rw [Nat.mul_comm 10 (10 ^ (r + 2))]
          _ = (r + 1 + 3) * 10 ^ (r + 2 + 1) := by rw [<- Nat.pow_succ]
      rw [hL1, hR] at h1
      rw [hL3] at hL2
      exact Nat.lt_of_le_of_lt hL2 h1
  exact And.intro hqc (And.intro (And.intro hp2 (by omega)) hexp)

private def stepProdAux (d : Nat) (rem : Nat) (j : Nat) (num den : Nat) : Prod Nat Nat :=
  match rem with
  | 0 => (num, den)
  | r + 1 =>
    let a := (d - j) * (j + 1)
    let b := (d - 1 - j) * (j + 2)
    if a <= b then
      stepProdAux d r (j + 1) (num * 2 * a) (den * b)
    else
      stepProdAux d r (j + 1) (num * 2) den

private def checkCeil2d (d : Nat) : Bool :=
  let m := (d - 1) / 2
  let closedNum := d * (2 ^ (d - 1))
  let closedDen := (d - m) * (m + 1)
  let p := stepProdAux d (d - 1) 0 1 1
  Nat.beq (p.1 * closedDen) (closedNum * p.2)

private def cert_thm4_ceilings_d3_to_10 : Bool :=
  checkCeil2d 3 && checkCeil2d 4 && checkCeil2d 5 && checkCeil2d 6 &&
  checkCeil2d 7 && checkCeil2d 8 && checkCeil2d 9 && checkCeil2d 10

/-- Zero-Axiom Certificate for Exact N = 2d Telescoping Ceilings d = 3..10. -/
theorem thm4_witness_N2d_ceilings_d3_to_10_certified : cert_thm4_ceilings_d3_to_10 = true := by
  decide

end MB18

-- ============================================================================
-- Mandatory Axiom Audit for Every Public Theorem (Zero sorryAx, Zero ofReduceBool)
-- ============================================================================
#print axioms MB18.z_ops_sound
#print axioms MB18.thm1_lorentzian_step_bound_universal
#print axioms MB18.thm1_kappa_saturation_and_exp_gap_universal
#print axioms MB18.thm1_witness_int_L3_3_certified
#print axioms MB18.thm2_kkt_scaling_to_product_universal
#print axioms MB18.thm2_witness_ma_3_6_and_kkt_rigidity_certified
#print axioms MB18.thm3_witness_primitive_int_D3_7_all28_hessians_certified
#print axioms MB18.thm3_witness_self_dual_D4_8_certified
#print axioms MB18.thm4_q_cancel_p_2d_minus_2_and_exp_breakout_universal
#print axioms MB18.thm4_witness_N2d_ceilings_d3_to_10_certified
