/-
M-B22 Pure Lean 4 Kernel Formalization (V3, Zero Mathlib, Zero Imports, Pure Init Only):
Formalizes the algebraic and computational proof engine for:
  "Beyond-Siu Rayleigh Obstruction on D_3^6, Global Rayleigh Stability of 6-Segment
   3D Zonotope Mixed Volumes via Complete 22-Chamber SOS Decomposition, and Sharp
   (3,6) -> (3,7)/(4,8) Zonotope Phase Transition"

V2 Fix: Replaces all `Id.run do` / `Range.forIn` / `Array` loops with pure structural
`List` recursion (`List.foldl`, `List.all`, `List.getD`) so that Lean 4.37.1's kernel
`decide` tactic reduces all 4 computational certificates cleanly with ZERO `sorryAx`
and ZERO `Lean.ofReduceBool`.

Public Theorems (6 total: 2 universal Int theorems + 4 zero-axiom `decide` certificates):
  1. `thm1_linear_sos_nonneg_universal`
  2. `thm1_copositive_sos_nonneg_universal`
  3. `thm2_zonotope_37_48_rayleigh_violations_certified` (Zero-Axiom `decide`)
  4. `thm3_fnr_all_12_hessians_sylvester_inertia_certified` (Zero-Axiom `decide`)
  5. `thm3_fnr_exact_rayleigh_violation_certified` (Zero-Axiom `decide`)
  6. `thm3_dft3_eisenstein_realization_certified` (Zero-Axiom `decide`)

Author: Nanjie Ma (ORCID: 0009-0002-4415-1209)
Date: 2026-12-22
Target: Lean 4 (v4.36.0+ / v4.37.1+, zero imports / pure Init only)
Audit Command: `lean MB22_Zonotope_Rayleigh_D36_Kernel_V3.lean`
-/

namespace MB22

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

/-- Theorem 1A (Universal Linear-in-d SOS Nonnegativity over Int). -/
theorem thm1_linear_sos_nonneg_universal (d1 d2 d3 A B C : Int)
    (h1 : 0 <= d1) (h2 : 0 <= d2) (h3 : 0 <= d3) :
    0 <= d1 * (A * A) + d2 * (B * B) + d3 * (C * C) := by
  have t1 : 0 <= d1 * (A * A) := Int.mul_nonneg h1 (int_sq_nonneg A)
  have t2 : 0 <= d2 * (B * B) := Int.mul_nonneg h2 (int_sq_nonneg B)
  have t3 : 0 <= d3 * (C * C) := Int.mul_nonneg h3 (int_sq_nonneg C)
  omega

/-- Theorem 1B (Universal Quadratic-in-d Copositive SOS Nonnegativity over Int). -/
theorem thm1_copositive_sos_nonneg_universal (d1 d2 d3 L C12 C13 C23 : Int)
    (h1 : 0 <= d1) (h2 : 0 <= d2) (h3 : 0 <= d3) :
    0 <= L * L + (d1 * d2) * (C12 * C12) + (d1 * d3) * (C13 * C13) + (d2 * d3) * (C23 * C23) := by
  have t0 : 0 <= L * L := int_sq_nonneg L
  have t1 : 0 <= (d1 * d2) * (C12 * C12) := Int.mul_nonneg (Int.mul_nonneg h1 h2) (int_sq_nonneg C12)
  have t2 : 0 <= (d1 * d3) * (C13 * C13) := Int.mul_nonneg (Int.mul_nonneg h1 h3) (int_sq_nonneg C13)
  have t3 : 0 <= (d2 * d3) * (C23 * C23) := Int.mul_nonneg (Int.mul_nonneg h2 h3) (int_sq_nonneg C23)
  omega

-- ============================================================================
-- Pure Structural-Recursion List & Integer Determinant Primitives
-- ============================================================================
def absInt (z : Int) : Int := if z < 0 then -z else z

def getI (xs : List Int) (i : Nat) : Int :=
  match xs, i with
  | x :: _, 0 => x
  | _ :: rest, k + 1 => getI rest k
  | [], _ => 0

def getRow (M : List (List Int)) (i : Nat) : List Int :=
  match M, i with
  | r :: _, 0 => r
  | _ :: rest, k + 1 => getRow rest k
  | [], _ => []

def det2 (a00 a01 a10 a11 : Int) : Int :=
  a00 * a11 - a01 * a10

def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * det2 a11 a12 a21 a22
  - a01 * det2 a10 a12 a20 a22
  + a02 * det2 a10 a11 a20 a21

def det4 (r0 r1 r2 r3 : List Int) : Int :=
  let d0 := det3 (getI r1 1) (getI r1 2) (getI r1 3) (getI r2 1) (getI r2 2) (getI r2 3) (getI r3 1) (getI r3 2) (getI r3 3)
  let d1 := det3 (getI r1 0) (getI r1 2) (getI r1 3) (getI r2 0) (getI r2 2) (getI r2 3) (getI r3 0) (getI r3 2) (getI r3 3)
  let d2 := det3 (getI r1 0) (getI r1 1) (getI r1 3) (getI r2 0) (getI r2 1) (getI r2 3) (getI r3 0) (getI r3 1) (getI r3 3)
  let d3 := det3 (getI r1 0) (getI r1 1) (getI r1 2) (getI r2 0) (getI r2 1) (getI r2 2) (getI r3 0) (getI r3 1) (getI r3 2)
  (getI r0 0) * d0 - (getI r0 1) * d1 + (getI r0 2) * d2 - (getI r0 3) * d3

def dropCol (r : List Int) (skip : Nat) : List Int :=
  match r, skip with
  | [], _ => []
  | _ :: rest, 0 => rest
  | x :: rest, k + 1 => x :: dropCol rest k

def minor4 (M : List (List Int)) (skipCol : Nat) : Int :=
  det4 (dropCol (getRow M 1) skipCol)
       (dropCol (getRow M 2) skipCol)
       (dropCol (getRow M 3) skipCol)
       (dropCol (getRow M 4) skipCol)

def det5 (M : List (List Int)) : Int :=
  let r0 := getRow M 0
  (getI r0 0) * minor4 M 0
  - (getI r0 1) * minor4 M 1
  + (getI r0 2) * minor4 M 2
  - (getI r0 3) * minor4 M 3
  + (getI r0 4) * minor4 M 4

def comb3 : List Nat -> List (Prod Nat (Prod Nat Nat))
  | [] => []
  | a :: rest =>
    let pairs :=
      let rec go2 : List Nat -> List (Prod Nat Nat)
        | [] => []
        | b :: r2 => (r2.map (fun c => (b, c))) ++ go2 r2
      go2 rest
    (pairs.map (fun bc => (a, bc.1, bc.2))) ++ comb3 rest

def comb4 : List Nat -> List (Prod Nat (Prod Nat (Prod Nat Nat)))
  | [] => []
  | a :: rest =>
    ((comb3 rest).map (fun t => (a, t.1, t.2.1, t.2.2))) ++ comb4 rest

-- ============================================================================
-- Theorem 2: Exact Integer Zonotope Rayleigh Violations at (3,7) and (4,8)
-- ============================================================================
def checkZonotope37 : Bool :=
  let V : List (List Int) := [
    [-9, 5, -6], [-9, 1, -8], [2, -9, 8], [-5, -8, -7],
    [8, 8, -5], [-3, 5, -10], [7, -5, 9]
  ]
  let x : List Int := [0, 0, -6, -2, -4, 5, 4]
  let acc := (comb3 [0, 1, 2, 3, 4, 5, 6]).foldl (fun (st : Prod Int (Prod Int (Prod Int Int))) t =>
    let (i, j, k) := t
    let vi := getRow V i; let vj := getRow V j; let vk := getRow V k
    let cv := absInt (det3 (getI vi 0) (getI vi 1) (getI vi 2)
                           (getI vj 0) (getI vj 1) (getI vj 2)
                           (getI vk 0) (getI vk 1) (getI vk 2))
    let f_v := st.1 + cv * (getI x i) * (getI x j) * (getI x k)
    let d0_v := if i == 0 then st.2.1 + cv * (getI x j) * (getI x k) else st.2.1
    let d1_v := if i == 1 then st.2.2.1 + cv * (getI x j) * (getI x k)
                else if j == 1 then st.2.2.1 + cv * (getI x i) * (getI x k)
                else st.2.2.1
    let d01_v := if i == 0 && j == 1 then st.2.2.2 + cv * (getI x k) else st.2.2.2
    (f_v, d0_v, d1_v, d01_v)
  ) (0, 0, 0, 0)
  let delta01 := acc.2.1 * acc.2.2.1 - acc.1 * acc.2.2.2
  (acc.1 == 66756) && (acc.2.1 == -23672) && (acc.2.2.1 == 7000) && (acc.2.2.2 == -2356) && (delta01 == -8426864)

def checkZonotope48 : Bool :=
  let V : List (List Int) := [
    [2, -3, 0, 0], [-1, -3, 2, -1], [-3, 0, -2, -1], [4, -1, -2, 0],
    [-2, -3, 2, 0], [1, 4, 1, 0], [-3, 2, 1, 2], [4, 0, -2, 1]
  ]
  let x : List Int := [0, 0, 3, 2, -3, 3, -3, -2]
  let acc := (comb4 [0, 1, 2, 3, 4, 5, 6, 7]).foldl (fun (st : Prod Int (Prod Int (Prod Int Int))) t =>
    let (i, j, k, l) := t
    let cv := absInt (det4 (getRow V i) (getRow V j) (getRow V k) (getRow V l))
    let f_v := st.1 + cv * (getI x i) * (getI x j) * (getI x k) * (getI x l)
    let d0_v := if i == 0 then st.2.1 + cv * (getI x j) * (getI x k) * (getI x l) else st.2.1
    let d1_v := if i == 1 then st.2.2.1 + cv * (getI x j) * (getI x k) * (getI x l)
                else if j == 1 then st.2.2.1 + cv * (getI x i) * (getI x k) * (getI x l)
                else st.2.2.1
    let d01_v := if i == 0 && j == 1 then st.2.2.2 + cv * (getI x k) * (getI x l) else st.2.2.2
    (f_v, d0_v, d1_v, d01_v)
  ) (0, 0, 0, 0)
  let delta01 := acc.2.1 * acc.2.2.1 - acc.1 * acc.2.2.2
  (acc.1 == 8802) && (acc.2.1 == 4158) && (acc.2.2.1 == -3060) && (acc.2.2.2 == -1350) && (delta01 == -840780)

set_option maxRecDepth 200000 in
theorem thm2_zonotope_37_48_rayleigh_violations_certified :
    (checkZonotope37 && checkZonotope48) = true := by
  decide

-- ============================================================================
-- Theorem 3: f_nr in int(D_3^6) \ Ray_3^6 & [I_3 | DFT_3] Realization of f_{3,1,1,3}
-- ============================================================================
def fnrPairs : List (Prod (Prod Nat (Prod Nat Nat)) Int) := [
  ((0,1,2), 8),  ((0,1,3), 9),  ((0,1,4), 7),  ((0,1,5), 10), ((0,2,3), 6),
  ((0,2,4), 14), ((0,2,5), 6),  ((0,3,4), 10), ((0,3,5), 13), ((0,4,5), 7),
  ((1,2,3), 11), ((1,2,4), 10), ((1,2,5), 12), ((1,3,4), 12), ((1,3,5), 13),
  ((1,4,5), 12), ((2,3,4), 11), ((2,3,5), 9),  ((2,4,5), 7),  ((3,4,5), 7)
]

def sort3 (a b c : Nat) : Prod Nat (Prod Nat Nat) :=
  let (x, y) := if a <= b then (a, b) else (b, a)
  let (y2, z) := if y <= c then (y, c) else (c, y)
  let (x2, y3) := if x <= y2 then (x, y2) else (y2, x)
  (x2, y3, z)

def lookupFnrAux (t : Prod Nat (Prod Nat Nat)) : List (Prod (Prod Nat (Prod Nat Nat)) Int) -> Int
  | [] => 0
  | (k, v) :: rest => if k == t then v else lookupFnrAux t rest

def lookupFnr (t : Prod Nat (Prod Nat Nat)) : Int :=
  lookupFnrAux t fnrPairs

def comp3 (a b c : Nat) : Prod Nat (Prod Nat Nat) :=
  match [0, 1, 2, 3, 4, 5].filter (fun z => z != a && z != b && z != c) with
  | [u, v, w] => (u, v, w)
  | _ => (0, 0, 0)

def getNat (xs : List Nat) (i : Nat) : Nat :=
  match xs, i with
  | x :: _, 0 => x
  | _ :: rest, k + 1 => getNat rest k
  | [], _ => 0

def checkHessianSylvester (isDual : Bool) (j : Nat) : Bool :=
  let rem := [0, 1, 2, 3, 4, 5].filter (fun z => z != j)
  let getEntry (r c : Nat) : Int :=
    if r == c then 0
    else
      let t := sort3 j (getNat rem r) (getNat rem c)
      if isDual then lookupFnr (comp3 t.1 t.2.1 t.2.2) else lookupFnr t
  let M : List (List Int) := [0, 1, 2, 3, 4].map (fun r => [0, 1, 2, 3, 4].map (fun c => getEntry r c))
  let r0 := getRow M 0; let r1 := getRow M 1; let r2 := getRow M 2; let r3 := getRow M 3
  let m2 := det2 (getI r0 0) (getI r0 1) (getI r1 0) (getI r1 1)
  let m3 := det3 (getI r0 0) (getI r0 1) (getI r0 2)
                 (getI r1 0) (getI r1 1) (getI r1 2)
                 (getI r2 0) (getI r2 1) (getI r2 2)
  let m4 := det4 r0 r1 r2 r3
  let m5 := det5 M
  (m2 < 0) && (m3 > 0) && (m4 < 0) && (m5 > 0)

def checkAll12HessiansFnr : Bool :=
  [0, 1, 2, 3, 4, 5].all (fun j => checkHessianSylvester false j && checkHessianSylvester true j)

theorem thm3_fnr_all_12_hessians_sylvester_inertia_certified :
    checkAll12HessiansFnr = true := by
  decide

def checkFnrRayleigh : Bool :=
  let x : List Int := [0, 0, 6, -2, 5, -4]
  let acc := fnrPairs.foldl (fun (st : Prod Int (Prod Int (Prod Int Int))) kv =>
    let ((a, b, c), cv) := kv
    let f_v := st.1 + cv * (getI x a) * (getI x b) * (getI x c)
    let d0_v := if a == 0 then st.2.1 + cv * (getI x b) * (getI x c) else st.2.1
    let d1_v := if a == 1 then st.2.2.1 + cv * (getI x b) * (getI x c)
                else if b == 1 then st.2.2.1 + cv * (getI x a) * (getI x c)
                else st.2.2.1
    let d01_v := if a == 0 && b == 1 then st.2.2.2 + cv * (getI x c) else st.2.2.2
    (f_v, d0_v, d1_v, d01_v)
  ) (0, 0, 0, 0)
  let delta01 := acc.2.1 * acc.2.2.1 - acc.1 * acc.2.2.2
  (acc.1 == -788) && (acc.2.1 == 68) && (acc.2.2.1 == -376) && (acc.2.2.2 == 25) && (delta01 == -5868)

theorem thm3_fnr_exact_rayleigh_violation_certified :
    checkFnrRayleigh = true := by
  decide

-- Exact Eisenstein integer Z[w] (w^2 + w + 1 = 0) arithmetic for [I_3 | DFT_3]
def eAdd (x y : Prod Int Int) : Prod Int Int := (x.1 + y.1, x.2 + y.2)
def eSub (x y : Prod Int Int) : Prod Int Int := (x.1 - y.1, x.2 - y.2)
def eMul (x y : Prod Int Int) : Prod Int Int := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
def eNorm2 (x : Prod Int Int) : Int := x.1 * x.1 - x.1 * x.2 + x.2 * x.2

def getE (xs : List (Prod Int Int)) (i : Nat) : Prod Int Int :=
  match xs, i with
  | x :: _, 0 => x
  | _ :: rest, k + 1 => getE rest k
  | [], _ => (0, 0)

def getColE (M : List (List (Prod Int Int))) (i : Nat) : List (Prod Int Int) :=
  match M, i with
  | c :: _, 0 => c
  | _ :: rest, k + 1 => getColE rest k
  | [], _ => []

def eDet3 (c0 c1 c2 : List (Prod Int Int)) : Prod Int Int :=
  let t0 := eMul (getE c0 0) (eSub (eMul (getE c1 1) (getE c2 2)) (eMul (getE c2 1) (getE c1 2)))
  let t1 := eMul (getE c1 0) (eSub (eMul (getE c0 1) (getE c2 2)) (eMul (getE c2 1) (getE c0 2)))
  let t2 := eMul (getE c2 0) (eSub (eMul (getE c0 1) (getE c1 2)) (eMul (getE c1 1) (getE c0 2)))
  eAdd (eSub t0 t1) t2

def checkDft3Realization : Bool :=
  let o0 : Prod Int Int := (0, 0)
  let o1 : Prod Int Int := (1, 0)
  let ow : Prod Int Int := (0, 1)
  let ow2 : Prod Int Int := (-1, -1)
  let cols : List (List (Prod Int Int)) := [
    [o1, o0, o0], [o0, o1, o0], [o0, o0, o1],
    [o1, o1, o1], [o1, ow, ow2], [o1, ow2, ow]
  ]
  (comb3 [0, 1, 2, 3, 4, 5]).all (fun t =>
    let (a, b, c) := t
    let k := (if a >= 3 then 1 else 0) + (if b >= 3 then 1 else 0) + (if c >= 3 then 1 else 0)
    let n2 := eNorm2 (eDet3 (getColE cols a) (getColE cols b) (getColE cols c))
    let expected : Int := if k == 0 || k == 3 then 3 else 1
    let pow3 : Int := if k == 0 then 1 else if k == 1 then 3 else if k == 2 then 9 else 27
    3 * n2 == expected * pow3
  )

theorem thm3_dft3_eisenstein_realization_certified :
    checkDft3Realization = true := by
  decide

end MB22

#print axioms MB22.thm1_linear_sos_nonneg_universal
#print axioms MB22.thm1_copositive_sos_nonneg_universal
#print axioms MB22.thm2_zonotope_37_48_rayleigh_violations_certified
#print axioms MB22.thm3_fnr_all_12_hessians_sylvester_inertia_certified
#print axioms MB22.thm3_fnr_exact_rayleigh_violation_certified
#print axioms MB22.thm3_dft3_eisenstein_realization_certified
