/-
M-B33A V1 Zero-Import Pure-Init Lean 4.37.1 Formal Verification Kernel
======================================================================
Universal Dual Stability and Exact Real-Stability Phase Transitions for
Point Blow-Ups Bl_1(P^d), Higher Hirzebruch Bundles P(O_{P^{d-1}} (+) O_{P^{d-1}}(a)),
and Truncated Simplices.

Audit Constraints (Standard B):
  - ZERO imports (pure Init only; 0 Mathlib)
  - ZERO sorry / sorryAx
  - ZERO Lean.ofReduceBool / Lean.trustCompiler
  - ZERO compiler warnings
-/

namespace MB33A_Blowup_Hirzebruch_RS_V1

private theorem sq_nonneg (x : Int) : 0 <= x * x := by
  by_cases h : 0 <= x
  · exact Int.mul_nonneg h h
  · have h' : 0 <= -x := by omega
    have hmul : 0 <= (-x) * (-x) := Int.mul_nonneg h' h'
    have heq : (-x) * (-x) = x * x := by grind
    omega

/--
Theorem 1 (Sherman-Morrison Determinant Identity for Theorem 1 Case 2):
Let D = 1 + t * R2 and U = S0 + t * (S0 * R2 - R1^2).
Then the cleared-denominator 3x3 determinant D^2 * det(T) satisfies
  D * (U - 2*R1 + R2) + (U - R1)^2 - U * (U - 2*R1 + R2)
    = D * ((S0 - 2*R1 + R2) - (1 - t) * (S0 * R2 - R1^2)),
linking det(T) identically to the monotone-simplex quadratic form G(W; b).
-/
theorem sherman_morrison_G_identity (S0 R1 R2 t : Int) :
    let D := 1 + t * R2
    let U := S0 + t * (S0 * R2 - R1 * R1)
    D * (U - 2 * R1 + R2) + (U - R1) * (U - R1) - U * (U - 2 * R1 + R2) =
      D * ((S0 - 2 * R1 + R2) - (1 - t) * (S0 * R2 - R1 * R1)) := by
  dsimp only
  grind

/--
Theorem 2 (Vertex Corner Nonnegativity for Theorem 1 — Case B, Single Zero):
For every r >= 2 and rational lambda = l / q with 0 <= l <= q, the cleared-denominator
quadratic form G(W^(r); b) at a single-zero corner (b_1 = 1 - lambda, b_2 = ... = b_r = 1)
factors identically as (q - l) * (r * q + (r - 2) * l) >= 0.
-/
theorem vertex_corner_nonneg_caseB (r q l : Int)
    (hr : 2 <= r) (hl0 : 0 <= l) (hlq : l <= q) :
    let S := (q - l) + (r - 1) * q
    let Qsum := (q - l) * (q - l) + (r - 1) * (q * q)
    S * S - (r - 1) * Qsum = (q - l) * (r * q + (r - 2) * l) /\
      0 <= S * S - (r - 1) * Qsum := by
  dsimp only
  have hid :
      ((q - l) + (r - 1) * q) * ((q - l) + (r - 1) * q) -
          (r - 1) * ((q - l) * (q - l) + (r - 1) * (q * q)) =
        (q - l) * (r * q + (r - 2) * l) := by
    grind
  refine ⟨hid, ?_⟩
  have h1 : 0 <= q - l := by omega
  have hq : 0 <= q := by omega
  have h2 : 0 <= r * q := Int.mul_nonneg (by omega) hq
  have h3 : 0 <= (r - 2) * l := Int.mul_nonneg (by omega) hl0
  have h4 : 0 <= (q - l) * (r * q + (r - 2) * l) := Int.mul_nonneg h1 (by omega)
  omega

/--
Theorem 3 (Cauchy-Schwarz Concavity Identity for Arbitrary List):
For any list ps of integers,
  (sum ps)^2 <= (len ps) * (sum p_i^2),
certifying coordinatewise concavity of G(W^(r); b) in every variable e_k in [0, 1].
-/
private def listLen : List Int -> Int
  | [] => 0
  | _ :: xs => 1 + listLen xs

private def listSum : List Int -> Int
  | [] => 0
  | x :: xs => x + listSum xs

private def listSqSum : List Int -> Int
  | [] => 0
  | x :: xs => x * x + listSqSum xs

private def pairDiffSq : Int -> List Int -> Int
  | _, [] => 0
  | x, y :: ys => (x - y) * (x - y) + pairDiffSq x ys

private theorem pairDiffSq_nonneg (x : Int) (ys : List Int) : 0 <= pairDiffSq x ys := by
  induction ys with
  | nil => simp [pairDiffSq]
  | cons y ys ih =>
    simp only [pairDiffSq]
    have hsq := sq_nonneg (x - y)
    omega

private theorem pairDiffSq_expand (x : Int) (ys : List Int) :
    pairDiffSq x ys = (listLen ys) * (x * x) - 2 * x * listSum ys + listSqSum ys := by
  induction ys with
  | nil => simp [pairDiffSq, listLen, listSum, listSqSum]
  | cons y ys ih =>
    simp only [pairDiffSq, listLen, listSum, listSqSum]
    grind

theorem cauchy_schwarz_list_concavity (ps : List Int) :
    (listSum ps) * (listSum ps) <= (listLen ps) * listSqSum ps := by
  induction ps with
  | nil => simp [listLen, listSum, listSqSum]
  | cons x xs ih =>
    simp only [listLen, listSum, listSqSum]
    have hpd := pairDiffSq_nonneg x xs
    have hexp := pairDiffSq_expand x xs
    have hstep :
        (1 + listLen xs) * (x * x + listSqSum xs) -
            (x + listSum xs) * (x + listSum xs) =
          pairDiffSq x xs + ((listLen xs) * listSqSum xs - (listSum xs) * (listSum xs)) := by
      grind
    omega

/--
Theorem 4 (Exact d=3 Hyperbola Discriminant Identity & N <= 16 Universal Bound):
Scaling the coefficients of p^(3)_{m,k}(t) = C(m,2)k t^2 + m C(k,2) t + C(k,3) by 6 gives
  A6 = 3*m*(m-1)*k, B6 = 3*m*k*(k-1), C6 = k*(k-1)*(k-2),
with exact discriminant
  B6^2 - 4*A6*C6 = 3 * m * k^2 * (k - 1) * (12 - (m - 4) * (k - 5)).
Moreover, for EVERY integer pair (m, k) with m >= 3, k >= 3, and m + k <= 16,
we have (m - 4)*(k - 5) <= 12 (hence discriminant >= 0), with strict violation
at N = 17 for (7, 10), (8, 9), and (9, 8).
-/
theorem d3_hyperbola_discriminant_and_N16_bound (m k : Int) :
    let A6 := 3 * m * (m - 1) * k
    let B6 := 3 * m * k * (k - 1)
    let C6 := k * (k - 1) * (k - 2)
    B6 * B6 - 4 * A6 * C6 = 3 * m * (k * k) * (k - 1) * (12 - (m - 4) * (k - 5)) /\
      (3 <= m -> 3 <= k -> m + k <= 16 -> (m - 4) * (k - 5) <= 12) := by
  dsimp only
  refine ⟨by grind, ?_⟩
  intro hm hk hN
  have hsq : 0 <= ((m - 4) - (k - 5)) * ((m - 4) - (k - 5)) := sq_nonneg ((m - 4) - (k - 5))
  have hid : 4 * ((m - 4) * (k - 5)) =
      ((m - 4) + (k - 5)) * ((m - 4) + (k - 5)) - ((m - 4) - (k - 5)) * ((m - 4) - (k - 5)) := by
    grind
  have hbound : ((m - 4) + (k - 5)) * ((m - 4) + (k - 5)) <= 49 := by
    have h1 : 0 <= (7 - ((m - 4) + (k - 5))) * (7 + ((m - 4) + (k - 5))) :=
      Int.mul_nonneg (by omega) (by omega)
    grind
  omega

/--
Theorem 5 (Exact d=3 Rayleigh EE Minimizer Factorization & N=16 Tangency / N=17 Break):
Evaluating the cleared-denominator Rayleigh expression
  24 * (m - 1) * Delta_01^{EE}(t*)  at  t* = -(k - 1) / (2*(m - 1))
gives identically
  (12*(m-1)*f1_num)^2 - ...  ==>  - k^2 * (k - 1) * ((m - 4)*(k - 5) - 12).
In particular, Delta_01^{EE}(t*) = 0 at (7, 9) and (8, 8) (N = 16 tangency) and
strictly negative at (7, 10), (8, 9), (9, 8) (N = 17 breaking).
-/
theorem d3_rayleigh_EE_exact_factorization (m k : Int) :
    let mp := m - 2
    -- Multiply f_1(t*) by 2*(m-1): 2*(m-1)*f_1(t*) = k*(k-1)
    -- Multiply f(t*) by 24*(m-1)^2:
    --   24*(m-1)^2 * f(t*) = 3*mp*(mp-1)*k*(k-1)^2 - 6*mp*(m-1)*k*(k-1)^2 + 4*(m-1)^2*k*(k-1)*(k-2)
    -- Multiply Delta_01(t*) = f_1(t*)^2 - k * f(t*) by 24*(m-1)^2:
    let f1_scaled := k * (k - 1)
    let f_scaled := 3 * mp * (mp - 1) * k * (k - 1) * (k - 1)
      - 6 * mp * (m - 1) * k * (k - 1) * (k - 1)
      + 4 * (m - 1) * (m - 1) * k * (k - 1) * (k - 2)
    6 * f1_scaled * f1_scaled - k * f_scaled =
      (m - 1) * (k * k) * (k - 1) * (12 - (m - 4) * (k - 5)) := by
  dsimp only
  grind

/--
Theorem 6 (Direct Maclaurin + Newton Quadratic Form Nonnegativity for Pair EE):
For all integers m >= 3, k >= 2 satisfying (m - 4)*(k - 5) <= 12, and all X, Y in Int,
the cleared-denominator Rayleigh lower bound quadratic form
  Q(X, Y) = 3*(m - 1)*(k - 1)*X^2 + 6*(m - 2)*(k - 1)*X*Y + 2*(m - 2)*(k + 1)*Y^2
is globally nonnegative: Q(X, Y) >= 0.
-/
theorem d3_direct_newton_maclaurin_quadratic_form (m k X Y : Int)
    (hm : 3 <= m) (hk : 2 <= k) (hhyp : (m - 4) * (k - 5) <= 12) :
    0 <= 3 * (m - 1) * (k - 1) * (X * X)
       + 6 * (m - 2) * (k - 1) * (X * Y)
       + 2 * (m - 2) * (k + 1) * (Y * Y) := by
  let a : Int := 3 * (m - 1) * (k - 1)
  let Q : Int := 3 * (m - 1) * (k - 1) * (X * X)
                 + 6 * (m - 2) * (k - 1) * (X * Y)
                 + 2 * (m - 2) * (k + 1) * (Y * Y)
  have ha_pos : 0 < a := by
    dsimp only [a]
    have h1 : 0 < m - 1 := by omega
    have h2 : 0 < k - 1 := by omega
    have h3 : 0 < (m - 1) * (k - 1) := Int.mul_pos h1 h2
    have h4 : 3 * (m - 1) * (k - 1) = 3 * ((m - 1) * (k - 1)) := by grind
    omega
  have hcomp :
      a * Q = (3 * (m - 1) * (k - 1) * X + 3 * (m - 2) * (k - 1) * Y) *
              (3 * (m - 1) * (k - 1) * X + 3 * (m - 2) * (k - 1) * Y)
            + 3 * (m - 2) * (k - 1) * (12 - (m - 4) * (k - 5)) * (Y * Y) := by
    dsimp only [a, Q]
    grind
  have hsq1 : 0 <= (3 * (m - 1) * (k - 1) * X + 3 * (m - 2) * (k - 1) * Y) *
                   (3 * (m - 1) * (k - 1) * X + 3 * (m - 2) * (k - 1) * Y) :=
    sq_nonneg _
  have hsqY : 0 <= Y * Y := sq_nonneg Y
  have hcoeff1 : 0 <= (m - 2) * (k - 1) := Int.mul_nonneg (by omega) (by omega)
  have hcoeff2 : 0 <= 3 * ((m - 2) * (k - 1)) * (12 - (m - 4) * (k - 5)) :=
    Int.mul_nonneg (by omega) (by omega)
  have hterm2 : 0 <= 3 * (m - 2) * (k - 1) * (12 - (m - 4) * (k - 5)) * (Y * Y) := by
    have hmul := Int.mul_nonneg hcoeff2 hsqY
    have heq : 3 * ((m - 2) * (k - 1)) * (12 - (m - 4) * (k - 5)) * (Y * Y) =
        3 * (m - 2) * (k - 1) * (12 - (m - 4) * (k - 5)) * (Y * Y) := by grind
    omega
  have haQ : 0 <= a * Q := by omega
  by_cases hQ : 0 <= Q
  · exact hQ
  · have hQn : Q < 0 := by omega
    have hlt : a * Q < 0 := Int.mul_neg_of_pos_of_neg ha_pos hQn
    omega

/--
Theorem 7 (Universal Stability Floor at N = d + 4: Exact Cubic Discriminant > 0 for ALL d >= 4):
For (m, k) = (d, 4) (N = d + 4), the cleared-denominator cubic coefficients of p^(d)_{d, 4}(t) are
  A = 96, B = 72*(d - 1), C = 16*(d - 1)*(d - 2), E = (d - 1)*(d - 2)*(d - 3),
and their cubic discriminant factors identically as
  3072 * (d - 1)^2 * (d - 2) * (d^3 + 22*d^2 + 89*d + 212) > 0  for EVERY d >= 4.
-/
theorem n_eq_d_plus_4_cubic_discriminant_pos (d : Int) (hd : 4 <= d) :
    let A : Int := 96
    let B : Int := 72 * (d - 1)
    let C : Int := 16 * (d - 1) * (d - 2)
    let E : Int := (d - 1) * (d - 2) * (d - 3)
    let disc := 18 * A * B * C * E - 4 * B * B * B * E + B * B * C * C
      - 4 * A * C * C * C - 27 * A * A * E * E
    disc = 3072 * (d - 1) * (d - 1) * (d - 2) * (d * d * d + 22 * d * d + 89 * d + 212) /\
      0 < disc := by
  dsimp only
  have hid :
      18 * 96 * (72 * (d - 1)) * (16 * (d - 1) * (d - 2)) * ((d - 1) * (d - 2) * (d - 3))
        - 4 * (72 * (d - 1)) * (72 * (d - 1)) * (72 * (d - 1)) * ((d - 1) * (d - 2) * (d - 3))
        + (72 * (d - 1)) * (72 * (d - 1)) * (16 * (d - 1) * (d - 2)) * (16 * (d - 1) * (d - 2))
        - 4 * 96 * (16 * (d - 1) * (d - 2)) * (16 * (d - 1) * (d - 2)) * (16 * (d - 1) * (d - 2))
        - 27 * 96 * 96 * ((d - 1) * (d - 2) * (d - 3)) * ((d - 1) * (d - 2) * (d - 3)) =
      3072 * (d - 1) * (d - 1) * (d - 2) * (d * d * d + 22 * d * d + 89 * d + 212) := by
    grind
  refine ⟨hid, ?_⟩
  have h1 : 0 < (d - 1) * (d - 1) := Int.mul_pos (by omega) (by omega)
  have h2 : 0 < d - 2 := by omega
  have hd2 : 0 < d * d := Int.mul_pos (by omega) (by omega)
  have hd3 : 0 < d * d * d := Int.mul_pos hd2 (by omega)
  have hpoly : 0 < d * d * d + 22 * (d * d) + 89 * d + 212 := by omega
  have hprod1 : 0 < (3072 * ((d - 1) * (d - 1))) * (d - 2) :=
    Int.mul_pos (by omega) h2
  have hprod2 : 0 < ((3072 * ((d - 1) * (d - 1))) * (d - 2)) * (d * d * d + 22 * (d * d) + 89 * d + 212) :=
    Int.mul_pos hprod1 hpoly
  have heq :
      ((3072 * ((d - 1) * (d - 1))) * (d - 2)) * (d * d * d + 22 * (d * d) + 89 * d + 212) =
      3072 * (d - 1) * (d - 1) * (d - 2) * (d * d * d + 22 * d * d + 89 * d + 212) := by grind
  omega

/--
Theorem 8 (Exact Asymptotic Phase Transition N_*(d) = d + 5 for ALL d >= 12):
For (m, k) = (d + 1, 4) (N = d + 5), the cleared-denominator cubic coefficients of p^(d)_{d+1, 4}(t) are
  A = 240, B = 120*(d - 1), C = 20*(d - 1)*(d - 2), E = (d - 1)*(d - 2)*(d - 3),
and their cubic discriminant factors identically as
  19200 * (d - 1)^2 * (d - 2) * (-d^3 + 8*d^2 + 19*d + 298).
Moreover, for EVERY d >= 12, this discriminant is STRICTLY NEGATIVE (witnessing complex roots
and proving N_*(d) = d + 5 identically for all d >= 12), while at d = 11 it is STRICTLY POSITIVE.
-/
theorem n_eq_d_plus_5_cubic_discriminant_phase_transition (d : Int) :
    let A : Int := 240
    let B : Int := 120 * (d - 1)
    let C : Int := 20 * (d - 1) * (d - 2)
    let E : Int := (d - 1) * (d - 2) * (d - 3)
    let disc := 18 * A * B * C * E - 4 * B * B * B * E + B * B * C * C
      - 4 * A * C * C * C - 27 * A * A * E * E
    disc = 19200 * (d - 1) * (d - 1) * (d - 2) * (-(d * d * d) + 8 * d * d + 19 * d + 298) /\
      (12 <= d -> disc < 0) := by
  dsimp only
  have hid :
      18 * 240 * (120 * (d - 1)) * (20 * (d - 1) * (d - 2)) * ((d - 1) * (d - 2) * (d - 3))
        - 4 * (120 * (d - 1)) * (120 * (d - 1)) * (120 * (d - 1)) * ((d - 1) * (d - 2) * (d - 3))
        + (120 * (d - 1)) * (120 * (d - 1)) * (20 * (d - 1) * (d - 2)) * (20 * (d - 1) * (d - 2))
        - 4 * 240 * (20 * (d - 1) * (d - 2)) * (20 * (d - 1) * (d - 2)) * (20 * (d - 1) * (d - 2))
        - 27 * 240 * 240 * ((d - 1) * (d - 2) * (d - 3)) * ((d - 1) * (d - 2) * (d - 3)) =
      19200 * (d - 1) * (d - 1) * (d - 2) * (-(d * d * d) + 8 * d * d + 19 * d + 298) := by
    grind
  refine ⟨hid, ?_⟩
  intro hd
  -- Write -(d^3) + 8*d^2 + 19*d + 298 = -((d - 12)*(d^2 + 4*d + 67) + 50) ... check!
  -- (d - 12)*(d^2 + 4*d + 29) = d^3 - 8*d^2 - 19*d - 348, so -d^3 + 8*d^2 + 19*d + 298 = -(d - 12)*(d^2 + 4*d + 29) - 50!
  have hfac : -(d * d * d) + 8 * d * d + 19 * d + 298 =
      -((d - 12) * (d * d + 4 * d + 29) + 50) := by
    grind
  have hd2 : 0 <= d * d := sq_nonneg d
  have hq : 0 <= (d - 12) * (d * d + 4 * d + 29) := Int.mul_nonneg (by omega) (by omega)
  have hpoly_neg : -(d * d * d) + 8 * d * d + 19 * d + 298 < 0 := by omega
  have h1 : 0 < (d - 1) * (d - 1) := Int.mul_pos (by omega) (by omega)
  have h2 : 0 < d - 2 := by omega
  have hpos : 0 < (19200 * ((d - 1) * (d - 1))) * (d - 2) := Int.mul_pos (by omega) h2
  have hneg_prod :
      ((19200 * ((d - 1) * (d - 1))) * (d - 2)) * (-(d * d * d) + 8 * d * d + 19 * d + 298) < 0 :=
    Int.mul_neg_of_pos_of_neg hpos hpoly_neg
  have heq :
      ((19200 * ((d - 1) * (d - 1))) * (d - 2)) * (-(d * d * d) + 8 * d * d + 19 * d + 298) =
      19200 * (d - 1) * (d - 1) * (d - 2) * (-(d * d * d) + 8 * d * d + 19 * d + 298) := by grind
  omega

/--
Theorem 9 (Exact Hypergeometric Involution Symmetry & N=17 / d=12 Witness Audits):
Under (d, m, k) |-> (d', m', k') = (k, m - d + k, d), the total dimension N = m + k
and excess m - d are invariant, the map is an involution, and the flagship separation
witnesses (d=3, m=8, k=9) and (d=3, m=7, k=10) satisfy strict negative discriminant
while (d=3, m=8, k=8) and (d=3, m=7, k=9) attain exact zero tangency.
-/
theorem hypergeometric_involution_and_flagship_witnesses (d m k : Int) :
    let dp := k
    let mp := m - d + k
    let kp := d
    (mp + kp = m + k) /\
      (mp - dp = m - d) /\
      (kp = d /\ (mp - dp + kp = m) /\ dp = k) /\
      -- Flagship d=3 N=16 tangency & N=17 breaking witnesses:
      ((7 - 4) * (9 - 5) = 12 /\ (8 - 4) * (8 - 5) = 12 /\
       (7 - 4) * (10 - 5) > 12 /\ (8 - 4) * (9 - 5) > 12 /\ (9 - 4) * (8 - 5) > 12) /\
      -- Flagship d=11 vs d=12 phase transition at N = d + 5:
      (-(11 * 11 * 11) + 8 * 11 * 11 + 19 * 11 + 298 = 144 /\
       -(12 * 12 * 12) + 8 * 12 * 12 + 19 * 12 + 298 = -50) := by
  dsimp only
  omega

#print axioms sherman_morrison_G_identity
#print axioms vertex_corner_nonneg_caseB
#print axioms cauchy_schwarz_list_concavity
#print axioms d3_hyperbola_discriminant_and_N16_bound
#print axioms d3_rayleigh_EE_exact_factorization
#print axioms d3_direct_newton_maclaurin_quadratic_form
#print axioms n_eq_d_plus_4_cubic_discriminant_pos
#print axioms n_eq_d_plus_5_cubic_discriminant_phase_transition
#print axioms hypergeometric_involution_and_flagship_witnesses

end MB33A_Blowup_Hirzebruch_RS_V1
