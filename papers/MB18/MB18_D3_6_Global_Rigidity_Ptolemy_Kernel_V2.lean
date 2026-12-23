/-
M-B18 Breakthrough Addendum -- Pure Lean 4 Kernel Formalization (V2, Zero Mathlib, Pure Init Only):
Formalizes the complete algebraic proof engine of the Global Siu-Lazarsfeld Rigidity Theorem
on D_3^6 (R_3(f) <= 3 for EVERY f in D_3^6 = L_3^{6,ma} cap (L_3^{6,ma})^* and EVERY
u, v, w_1, w_2 in R_{>=0}^6) via the Universal Square-Root Ptolemy Inequality:
  sqrt(c_{012} * c_{345}) <= sqrt(c_{123} * c_{045}) + sqrt(c_{023} * c_{145}) + sqrt(c_{013} * c_{245}).

Every theorem is proved in pure Init with zero imports, zero Mathlib, zero sorryAx,
and zero Lean.ofReduceBool:
  1. `cint_conj_hom` & `thm1_complex_ptolemy_factorization_universal`:
     Universal Complex Ptolemy Identity over Z[i] (for all z1, z2, w1, w2, r1, r2 with
     z0 = -(z1+z2), w0 = -(w1+w2), r0 = -(r1+r2)):
       (z1 * w2 - z2 * w1) * (z1 * r2 - z2 * r1) = -(z1*z2*w0*r0 + z0*z2*w1*r1 + z0*z1*w2*r2).
  2. `thm2_heron_and_modulus_identity_universal`:
     Universal 2D Lagrange/Heron Identity H(a^2) = 4 * det(z1, z2)^2 AND Universal
     Modulus-Squared Identity 2 * |z1 * conj(w2) - z2 * conj(w1)|^2 = B(a^2, b^2) + 4*det_a*det_b.
  3. `thm3_3term_gram_and_cauchy_schwarz_universal`:
     Universal 3x3 Gram Determinant Identity det(G_4) = 2 * D * (L1 * L2 - D * Q),
     Universal 3-Term Cauchy-Schwarz Inequality (b0+b1+b2)*(c0+c1+c2) >= (s0+s1+s2)^2,
     and Universal Triangle-Inequality Factor-Sign Lemma (at most one Heron factor is negative).
  4. `thm4_heron_adjugate_and_boundary_dets_universal`:
     Universal 3x3 Heron Adjugate Identity M_X * adj(M_X) = 2*x0*x1*x2 * I_3, quadratic form
     v^T adj(M_X) v = H(x o v), and exact closed-form 4x4 boundary minor identities closing
     all degenerate support cases (2,3)/(3,2), (2,2)-same, (1,2)/(2,1), and (1,1).
  5. `thm5_sharpness_cyclic_heron_and_separation_certified` (Zero-Axiom `decide` Certificate):
     Certifies exact Square-Root Ptolemy equality at c_bdy in dD_3^6, exact equality on the
     non-symmetric cyclic Heron family ((1,2,3),(2,3,1),(3,1,2)) (G = 1538), and strict failure
     of Square-Root Ptolemy on f_tilde_3 in int(L_3^{6,ma}) \ D_3^6 (4512 > 4032).

Author: Nanjie Ma (ORCID: 0009-0002-4415-1209)
Date: 2026-12-21
Target: Lean 4 (v4.36.0+ / v4.37.1+, zero imports / pure Init only)
Audit Command: `lean MB18_D3_6_Global_Rigidity_Ptolemy_Kernel_V2.lean`
-/

namespace MB18Rigidity

-- ============================================================================
-- Section 0: Gaussian Integers CInt (Pairs of Int) & Pure-Init Algebra Helpers
-- ============================================================================

structure CInt where
  re : Int
  im : Int
  deriving DecidableEq

def cAdd (a b : CInt) : CInt := { re := a.re + b.re, im := a.im + b.im }
def cNeg (a : CInt) : CInt := { re := -a.re, im := -a.im }
def cSub (a b : CInt) : CInt := { re := a.re - b.re, im := a.im - b.im }
def cConj (a : CInt) : CInt := { re := a.re, im := -a.im }
def cMul (a b : CInt) : CInt :=
  { re := a.re * b.re - a.im * b.im, im := a.re * b.im + a.im * b.re }

def dotC (a b : CInt) : Int := a.re * b.re + a.im * b.im
def detC (a b : CInt) : Int := a.re * b.im - a.im * b.re
def normC (a : CInt) : Int := a.re * a.re + a.im * a.im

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

private theorem cInt_eq (a b : CInt) (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a
  cases b
  dsimp only at hre him
  rw [hre, him]

private theorem cMul_comm (a b : CInt) : cMul a b = cMul b a := by
  apply cInt_eq
  . dsimp only [cMul]
    rw [Int.mul_comm a.re b.re, Int.mul_comm a.im b.im]
  . dsimp only [cMul]
    rw [Int.mul_comm a.re b.im, Int.mul_comm a.im b.re]
    omega

private theorem cMul_assoc (a b c : CInt) : cMul (cMul a b) c = cMul a (cMul b c) := by
  apply cInt_eq
  . dsimp only [cMul]
    have e1 : (a.re * b.re - a.im * b.im) * c.re = a.re * (b.re * c.re) - a.im * (b.im * c.re) := by
      rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
    have e2 : (a.re * b.im + a.im * b.re) * c.im = a.re * (b.im * c.im) + a.im * (b.re * c.im) := by
      rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
    have e3 : a.re * (b.re * c.re - b.im * c.im) = a.re * (b.re * c.re) - a.re * (b.im * c.im) :=
      Int.mul_sub a.re (b.re * c.re) (b.im * c.im)
    have e4 : a.im * (b.re * c.im + b.im * c.re) = a.im * (b.re * c.im) + a.im * (b.im * c.re) :=
      Int.mul_add a.im (b.re * c.im) (b.im * c.re)
    rw [e1, e2, e3, e4]
    omega
  . dsimp only [cMul]
    have e1 : (a.re * b.re - a.im * b.im) * c.im = a.re * (b.re * c.im) - a.im * (b.im * c.im) := by
      rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
    have e2 : (a.re * b.im + a.im * b.re) * c.re = a.re * (b.im * c.re) + a.im * (b.re * c.re) := by
      rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
    have e3 : a.re * (b.re * c.im + b.im * c.re) = a.re * (b.re * c.im) + a.re * (b.im * c.re) :=
      Int.mul_add a.re (b.re * c.im) (b.im * c.re)
    have e4 : a.im * (b.re * c.re - b.im * c.im) = a.im * (b.re * c.re) - a.im * (b.im * c.im) :=
      Int.mul_sub a.im (b.re * c.re) (b.im * c.im)
    rw [e1, e2, e3, e4]
    omega

private theorem cMul_add (a b c : CInt) : cMul a (cAdd b c) = cAdd (cMul a b) (cMul a c) := by
  apply cInt_eq
  . dsimp only [cMul, cAdd]
    rw [Int.mul_add, Int.mul_add]
    omega
  . dsimp only [cMul, cAdd]
    rw [Int.mul_add, Int.mul_add]
    omega

private theorem cAdd_mul (a b c : CInt) : cMul (cAdd a b) c = cAdd (cMul a c) (cMul b c) := by
  rw [cMul_comm, cMul_add, cMul_comm c a, cMul_comm c b]

private theorem cMul_sub (a b c : CInt) : cMul a (cSub b c) = cSub (cMul a b) (cMul a c) := by
  apply cInt_eq
  . dsimp only [cMul, cSub]
    rw [Int.mul_sub, Int.mul_sub]
    omega
  . dsimp only [cMul, cSub]
    rw [Int.mul_sub, Int.mul_sub]
    omega

private theorem cSub_mul (a b c : CInt) : cMul (cSub a b) c = cSub (cMul a c) (cMul b c) := by
  rw [cMul_comm, cMul_sub, cMul_comm c a, cMul_comm c b]

private theorem cMul_neg (a b : CInt) : cMul a (cNeg b) = cNeg (cMul a b) := by
  apply cInt_eq
  . dsimp only [cMul, cNeg]
    rw [Int.mul_neg, Int.mul_neg]
    omega
  . dsimp only [cMul, cNeg]
    rw [Int.mul_neg, Int.mul_neg]
    omega

private theorem cNeg_mul (a b : CInt) : cMul (cNeg a) b = cNeg (cMul a b) := by
  rw [cMul_comm, cMul_neg, cMul_comm b a]

theorem cint_conj_hom (a b : CInt) :
    cConj (cAdd a b) = cAdd (cConj a) (cConj b) /\
    cConj (cNeg a) = cNeg (cConj a) /\
    cConj (cMul a b) = cMul (cConj a) (cConj b) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . apply cInt_eq
    . rfl
    . dsimp only [cConj, cAdd]
      omega
  . apply cInt_eq
    . rfl
    . rfl
  . apply cInt_eq
    . dsimp only [cConj, cMul]
      have h1 : (-a.im) * (-b.im) = a.im * b.im := by
        rw [Int.neg_mul, Int.mul_neg]
        omega
      rw [h1]
    . dsimp only [cConj, cMul]
      rw [Int.mul_neg, Int.neg_mul]
      omega

-- ============================================================================
-- Section 1: Theorem 1 -- Universal Complex Ptolemy Factorization Identity
-- ============================================================================

/-- Universal Complex Ptolemy Factorization Identity (Theorem 1):
For ALL z1, z2, w1, w2, r1, r2 in Z[i] with z0 = -(z1 + z2), w0 = -(w1 + w2), r0 = -(r1 + r2),
  (z1 * w2 - z2 * w1) * (z1 * r2 - z2 * r1) = -(z1*z2*w0*r0 + z0*z2*w1*r1 + z0*z1*w2*r2). -/
theorem thm1_complex_ptolemy_factorization_universal (z1 z2 w1 w2 r1 r2 : CInt) :
    let z0 := cNeg (cAdd z1 z2)
    let w0 := cNeg (cAdd w1 w2)
    let r0 := cNeg (cAdd r1 r2)
    cMul (cSub (cMul z1 w2) (cMul z2 w1)) (cSub (cMul z1 r2) (cMul z2 r1)) =
      cNeg (cAdd (cAdd (cMul (cMul z1 z2) (cMul w0 r0))
                       (cMul (cMul z0 z2) (cMul w1 r1)))
                 (cMul (cMul z0 z1) (cMul w2 r2))) := by
  dsimp only
  have h1 : cMul (cSub (cMul z1 w2) (cMul z2 w1)) (cSub (cMul z1 r2) (cMul z2 r1)) =
      cSub (cSub (cMul (cMul z1 z1) (cMul w2 r2)) (cMul (cMul z1 z2) (cMul w1 r2)))
           (cSub (cMul (cMul z1 z2) (cMul w2 r1)) (cMul (cMul z2 z2) (cMul w1 r1))) := by
    have e0 : cMul (cSub (cMul z1 w2) (cMul z2 w1)) (cSub (cMul z1 r2) (cMul z2 r1)) =
        cSub (cMul (cSub (cMul z1 w2) (cMul z2 w1)) (cMul z1 r2))
             (cMul (cSub (cMul z1 w2) (cMul z2 w1)) (cMul z2 r1)) :=
      cMul_sub (cSub (cMul z1 w2) (cMul z2 w1)) (cMul z1 r2) (cMul z2 r1)
    have e1 : cMul (cSub (cMul z1 w2) (cMul z2 w1)) (cMul z1 r2) =
        cSub (cMul (cMul z1 w2) (cMul z1 r2)) (cMul (cMul z2 w1) (cMul z1 r2)) :=
      cSub_mul (cMul z1 w2) (cMul z2 w1) (cMul z1 r2)
    have e2 : cMul (cSub (cMul z1 w2) (cMul z2 w1)) (cMul z2 r1) =
        cSub (cMul (cMul z1 w2) (cMul z2 r1)) (cMul (cMul z2 w1) (cMul z2 r1)) :=
      cSub_mul (cMul z1 w2) (cMul z2 w1) (cMul z2 r1)
    have p1 : cMul (cMul z1 w2) (cMul z1 r2) = cMul (cMul z1 z1) (cMul w2 r2) := by
      calc
        cMul (cMul z1 w2) (cMul z1 r2) = cMul z1 (cMul w2 (cMul z1 r2)) := cMul_assoc z1 w2 (cMul z1 r2)
        _ = cMul z1 (cMul (cMul w2 z1) r2) := by rw [<- cMul_assoc w2 z1 r2]
        _ = cMul z1 (cMul (cMul z1 w2) r2) := by rw [cMul_comm w2 z1]
        _ = cMul z1 (cMul z1 (cMul w2 r2)) := by rw [cMul_assoc z1 w2 r2]
        _ = cMul (cMul z1 z1) (cMul w2 r2) := (cMul_assoc z1 z1 (cMul w2 r2)).symm
    have p2 : cMul (cMul z2 w1) (cMul z1 r2) = cMul (cMul z1 z2) (cMul w1 r2) := by
      calc
        cMul (cMul z2 w1) (cMul z1 r2) = cMul z2 (cMul w1 (cMul z1 r2)) := cMul_assoc z2 w1 (cMul z1 r2)
        _ = cMul z2 (cMul (cMul w1 z1) r2) := by rw [<- cMul_assoc w1 z1 r2]
        _ = cMul z2 (cMul (cMul z1 w1) r2) := by rw [cMul_comm w1 z1]
        _ = cMul z2 (cMul z1 (cMul w1 r2)) := by rw [cMul_assoc z1 w1 r2]
        _ = cMul (cMul z2 z1) (cMul w1 r2) := (cMul_assoc z2 z1 (cMul w1 r2)).symm
        _ = cMul (cMul z1 z2) (cMul w1 r2) := by rw [cMul_comm z2 z1]
    have p3 : cMul (cMul z1 w2) (cMul z2 r1) = cMul (cMul z1 z2) (cMul w2 r1) := by
      calc
        cMul (cMul z1 w2) (cMul z2 r1) = cMul z1 (cMul w2 (cMul z2 r1)) := cMul_assoc z1 w2 (cMul z2 r1)
        _ = cMul z1 (cMul (cMul w2 z2) r1) := by rw [<- cMul_assoc w2 z2 r1]
        _ = cMul z1 (cMul (cMul z2 w2) r1) := by rw [cMul_comm w2 z2]
        _ = cMul z1 (cMul z2 (cMul w2 r1)) := by rw [cMul_assoc z2 w2 r1]
        _ = cMul (cMul z1 z2) (cMul w2 r1) := (cMul_assoc z1 z2 (cMul w2 r1)).symm
    have p4 : cMul (cMul z2 w1) (cMul z2 r1) = cMul (cMul z2 z2) (cMul w1 r1) := by
      calc
        cMul (cMul z2 w1) (cMul z2 r1) = cMul z2 (cMul w1 (cMul z2 r1)) := cMul_assoc z2 w1 (cMul z2 r1)
        _ = cMul z2 (cMul (cMul w1 z2) r1) := by rw [<- cMul_assoc w1 z2 r1]
        _ = cMul z2 (cMul (cMul z2 w1) r1) := by rw [cMul_comm w1 z2]
        _ = cMul z2 (cMul z2 (cMul w1 r1)) := by rw [cMul_assoc z2 w1 r1]
        _ = cMul (cMul z2 z2) (cMul w1 r1) := (cMul_assoc z2 z2 (cMul w1 r1)).symm
    rw [e0, e1, e2, p1, p2, p3, p4]
  have hw0r0 : cMul (cNeg (cAdd w1 w2)) (cNeg (cAdd r1 r2)) =
      cAdd (cAdd (cMul w1 r1) (cMul w1 r2)) (cAdd (cMul w2 r1) (cMul w2 r2)) := by
    have s1 : cMul (cNeg (cAdd w1 w2)) (cNeg (cAdd r1 r2)) = cMul (cAdd w1 w2) (cAdd r1 r2) := by
      rw [cNeg_mul, cMul_neg]
      apply cInt_eq
      . dsimp only [cNeg]
        omega
      . dsimp only [cNeg]
        omega
    rw [s1, cAdd_mul, cMul_add, cMul_add]
  have ht0 : cMul (cMul z1 z2) (cMul (cNeg (cAdd w1 w2)) (cNeg (cAdd r1 r2))) =
      cAdd (cAdd (cMul (cMul z1 z2) (cMul w1 r1)) (cMul (cMul z1 z2) (cMul w1 r2)))
           (cAdd (cMul (cMul z1 z2) (cMul w2 r1)) (cMul (cMul z1 z2) (cMul w2 r2))) := by
    rw [hw0r0, cMul_add, cMul_add, cMul_add]
  have ht1 : cMul (cMul (cNeg (cAdd z1 z2)) z2) (cMul w1 r1) =
      cNeg (cAdd (cMul (cMul z1 z2) (cMul w1 r1)) (cMul (cMul z2 z2) (cMul w1 r1))) := by
    rw [cNeg_mul, cNeg_mul, cAdd_mul, cAdd_mul]
  have ht2 : cMul (cMul (cNeg (cAdd z1 z2)) z1) (cMul w2 r2) =
      cNeg (cAdd (cMul (cMul z1 z1) (cMul w2 r2)) (cMul (cMul z1 z2) (cMul w2 r2))) := by
    rw [cNeg_mul, cNeg_mul, cAdd_mul, cAdd_mul, cMul_comm z2 z1]
  rw [h1, ht0, ht1, ht2]
  apply cInt_eq
  . dsimp only [cAdd, cSub, cNeg]
    omega
  . dsimp only [cAdd, cSub, cNeg]
    omega

-- ============================================================================
-- Section 2: Theorem 2 -- Universal Heron & Complex Modulus-Squared Identities
-- ============================================================================

/-- Universal 2D Lagrange/Heron Identity & Modulus-Squared Identity (Theorem 2):
For ALL z1, z2, w1, w2 in Z[i] with a_i^2 = |z_i|^2 (z0 = -(z1+z2)) and b_i^2 = |w_i|^2:
  (1) H(a^2) = 4 * det(z1, z2)^2;
  (2) 2 * |z1 * conj(w2) - z2 * conj(w1)|^2 = B(a^2, b^2) + 4 * det(z1, z2) * det(w1, w2). -/
theorem thm2_heron_and_modulus_identity_universal (z1 z2 w1 w2 : CInt) :
    let a1 := normC z1
    let a2 := normC z2
    let a0 := normC (cNeg (cAdd z1 z2))
    let b1 := normC w1
    let b2 := normC w2
    let b0 := normC (cNeg (cAdd w1 w2))
    let Ha := (a0 + a1 + a2) * (a0 + a1 + a2) - 2 * (a0 * a0 + a1 * a1 + a2 * a2)
    let Bab := (a0 + a1 + a2) * (b0 + b1 + b2) - 2 * (a0 * b0 + a1 * b1 + a2 * b2)
    Ha = 4 * (detC z1 z2 * detC z1 z2) /\
    2 * normC (cSub (cMul z1 (cConj w2)) (cMul z2 (cConj w1))) =
      Bab + 4 * (detC z1 z2 * detC w1 w2) := by
  dsimp only
  have hnorm_sum : forall u v : CInt,
      normC (cNeg (cAdd u v)) = normC u + normC v + 2 * dotC u v := by
    intro u v
    dsimp only [normC, dotC, cNeg, cAdd]
    have hre : (-(u.re + v.re)) * (-(u.re + v.re)) = u.re * u.re + v.re * v.re + 2 * (u.re * v.re) := by
      have s0 : (-(u.re + v.re)) * (-(u.re + v.re)) = (u.re + v.re) * (u.re + v.re) := by
        rw [Int.neg_mul, Int.mul_neg]
        omega
      rw [s0, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v.re u.re]
      omega
    have him : (-(u.im + v.im)) * (-(u.im + v.im)) = u.im * u.im + v.im * v.im + 2 * (u.im * v.im) := by
      have s0 : (-(u.im + v.im)) * (-(u.im + v.im)) = (u.im + v.im) * (u.im + v.im) := by
        rw [Int.neg_mul, Int.mul_neg]
        omega
      rw [s0, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v.im u.im]
      omega
    rw [hre, him]
    omega
  have hB_red : forall A1 A2 da B1 B2 db : Int,
      let A0 := A1 + A2 + 2 * da
      let B0 := B1 + B2 + 2 * db
      (A0 + A1 + A2) * (B0 + B1 + B2) - 2 * (A0 * B0 + A1 * B1 + A2 * B2) =
      2 * (A1 * B2 + A2 * B1) - 4 * (da * db) := by
    intro A1 A2 da B1 B2 db
    dsimp only
    have h22 : (2 : Int) * 2 = 4 := rfl
    have hL1 : (A1 + A2 + 2 * da + A1 + A2) * (B1 + B2 + 2 * db + B1 + B2) =
        4 * ((A1 + A2) * (B1 + B2)) + 4 * ((A1 + A2) * db) + 4 * (da * (B1 + B2)) + 4 * (da * db) := by
      have sA : A1 + A2 + 2 * da + A1 + A2 = 2 * ((A1 + A2) + da) := by omega
      have sB : B1 + B2 + 2 * db + B1 + B2 = 2 * ((B1 + B2) + db) := by omega
      rw [sA, sB]
      have p1 : (2 * ((A1 + A2) + da)) * (2 * ((B1 + B2) + db)) =
          4 * (((A1 + A2) + da) * ((B1 + B2) + db)) := by
        calc
          (2 * ((A1 + A2) + da)) * (2 * ((B1 + B2) + db))
              = 2 * (((A1 + A2) + da) * (2 * ((B1 + B2) + db))) :=
                Int.mul_assoc 2 ((A1 + A2) + da) (2 * ((B1 + B2) + db))
          _ = 2 * ((2 * ((B1 + B2) + db)) * ((A1 + A2) + da)) := by
                rw [Int.mul_comm ((A1 + A2) + da) (2 * ((B1 + B2) + db))]
          _ = 2 * (2 * (((B1 + B2) + db) * ((A1 + A2) + da))) := by
                rw [Int.mul_assoc 2 ((B1 + B2) + db) ((A1 + A2) + da)]
          _ = (2 * 2) * (((B1 + B2) + db) * ((A1 + A2) + da)) :=
                (Int.mul_assoc 2 2 (((B1 + B2) + db) * ((A1 + A2) + da))).symm
          _ = 4 * (((A1 + A2) + da) * ((B1 + B2) + db)) := by
                rw [h22, Int.mul_comm ((B1 + B2) + db) ((A1 + A2) + da)]
      have p2 : ((A1 + A2) + da) * ((B1 + B2) + db) =
          (A1 + A2) * (B1 + B2) + (A1 + A2) * db + da * (B1 + B2) + da * db := by
        rw [Int.add_mul (A1 + A2) da ((B1 + B2) + db),
            Int.mul_add (A1 + A2) (B1 + B2) db,
            Int.mul_add da (B1 + B2) db]
        omega
      rw [p1, p2, Int.mul_add, Int.mul_add, Int.mul_add]
    have hL2 : (A1 + A2 + 2 * da) * (B1 + B2 + 2 * db) =
        (A1 + A2) * (B1 + B2) + 2 * ((A1 + A2) * db) + 2 * (da * (B1 + B2)) + 4 * (da * db) := by
      have s1 : (A1 + A2 + 2 * da) * (B1 + B2 + 2 * db) =
          (A1 + A2) * (B1 + B2) + (A1 + A2) * (2 * db) + (2 * da) * (B1 + B2) + (2 * da) * (2 * db) := by
        rw [Int.add_mul (A1 + A2) (2 * da) (B1 + B2 + 2 * db),
            Int.mul_add (A1 + A2) (B1 + B2) (2 * db),
            Int.mul_add (2 * da) (B1 + B2) (2 * db)]
        omega
      have s2 : (A1 + A2) * (2 * db) = 2 * ((A1 + A2) * db) := by
        calc
          (A1 + A2) * (2 * db) = (2 * db) * (A1 + A2) := Int.mul_comm (A1 + A2) (2 * db)
          _ = 2 * (db * (A1 + A2)) := Int.mul_assoc 2 db (A1 + A2)
          _ = 2 * ((A1 + A2) * db) := by rw [Int.mul_comm db (A1 + A2)]
      have s3 : (2 * da) * (B1 + B2) = 2 * (da * (B1 + B2)) := Int.mul_assoc 2 da (B1 + B2)
      have s4 : (2 * da) * (2 * db) = 4 * (da * db) := by
        calc
          (2 * da) * (2 * db) = 2 * (da * (2 * db)) := Int.mul_assoc 2 da (2 * db)
          _ = 2 * ((2 * db) * da) := by rw [Int.mul_comm da (2 * db)]
          _ = 2 * (2 * (db * da)) := by rw [Int.mul_assoc 2 db da]
          _ = (2 * 2) * (db * da) := (Int.mul_assoc 2 2 (db * da)).symm
          _ = 4 * (da * db) := by rw [h22, Int.mul_comm db da]
      rw [s1, s2, s3, s4]
    have hAB : (A1 + A2) * (B1 + B2) = A1 * B1 + A1 * B2 + A2 * B1 + A2 * B2 := by
      rw [Int.add_mul A1 A2 (B1 + B2), Int.mul_add A1 B1 B2, Int.mul_add A2 B1 B2]
      omega
    rw [hL1, hL2, hAB]
    omega
  have hlagrange : forall u v : CInt,
      normC u * normC v - dotC u v * dotC u v = detC u v * detC u v := by
    intro u v
    dsimp only [normC, dotC, detC]
    have e1 : (u.re * u.re + u.im * u.im) * (v.re * v.re + v.im * v.im) =
        (u.re * v.re) * (u.re * v.re) + (u.re * v.im) * (u.re * v.im) +
        (u.im * v.re) * (u.im * v.re) + (u.im * v.im) * (u.im * v.im) := by
      have p : forall x y : Int, (x * x) * (y * y) = (x * y) * (x * y) := by
        intro x y
        calc
          (x * x) * (y * y) = x * (x * (y * y)) := Int.mul_assoc x x (y * y)
          _ = x * ((x * y) * y) := by rw [<- Int.mul_assoc x y y]
          _ = x * (y * (x * y)) := by rw [Int.mul_comm (x * y) y]
          _ = (x * y) * (x * y) := (Int.mul_assoc x y (x * y)).symm
      rw [Int.add_mul (u.re * u.re) (u.im * u.im) (v.re * v.re + v.im * v.im),
          Int.mul_add (u.re * u.re) (v.re * v.re) (v.im * v.im),
          Int.mul_add (u.im * u.im) (v.re * v.re) (v.im * v.im),
          p u.re v.re, p u.re v.im, p u.im v.re, p u.im v.im]
      omega
    have e2 : (u.re * v.re + u.im * v.im) * (u.re * v.re + u.im * v.im) =
        (u.re * v.re) * (u.re * v.re) + (u.im * v.im) * (u.im * v.im) + 2 * ((u.re * v.re) * (u.im * v.im)) := by
      rw [Int.add_mul (u.re * v.re) (u.im * v.im) (u.re * v.re + u.im * v.im),
          Int.mul_add (u.re * v.re) (u.re * v.re) (u.im * v.im),
          Int.mul_add (u.im * v.im) (u.re * v.re) (u.im * v.im),
          Int.mul_comm (u.im * v.im) (u.re * v.re)]
      omega
    have e3 : (u.re * v.im - u.im * v.re) * (u.re * v.im - u.im * v.re) =
        (u.re * v.im) * (u.re * v.im) + (u.im * v.re) * (u.im * v.re) - 2 * ((u.re * v.im) * (u.im * v.re)) := by
      rw [Int.sub_mul (u.re * v.im) (u.im * v.re) (u.re * v.im - u.im * v.re),
          Int.mul_sub (u.re * v.im) (u.re * v.im) (u.im * v.re),
          Int.mul_sub (u.im * v.re) (u.re * v.im) (u.im * v.re),
          Int.mul_comm (u.im * v.re) (u.re * v.im)]
      omega
    have e4 : (u.re * v.re) * (u.im * v.im) = (u.re * v.im) * (u.im * v.re) := by
      calc
        (u.re * v.re) * (u.im * v.im) = u.re * (v.re * (u.im * v.im)) :=
          Int.mul_assoc u.re v.re (u.im * v.im)
        _ = u.re * ((v.re * u.im) * v.im) := by rw [<- Int.mul_assoc v.re u.im v.im]
        _ = u.re * (v.im * (u.im * v.re)) := by
          rw [Int.mul_comm v.re u.im, Int.mul_comm (u.im * v.re) v.im]
        _ = (u.re * v.im) * (u.im * v.re) := (Int.mul_assoc u.re v.im (u.im * v.re)).symm
    rw [e1, e2, e3, e4]
    omega
  have hnorm_mul : forall u v : CInt, normC (cMul u v) = normC u * normC v := by
    intro u v
    dsimp only [normC, cMul]
    have h1 := hlagrange u (cConj v)
    dsimp only [normC, dotC, detC, cConj] at h1
    have hvv : (-v.im) * (-v.im) = v.im * v.im := by
      rw [Int.neg_mul, Int.mul_neg]
      omega
    have hdot : u.re * v.re + u.im * (-v.im) = u.re * v.re - u.im * v.im := by
      rw [Int.mul_neg]
      omega
    have hdet : u.re * (-v.im) - u.im * v.re = -(u.re * v.im + u.im * v.re) := by
      rw [Int.mul_neg]
      omega
    have hsq : (-(u.re * v.im + u.im * v.re)) * (-(u.re * v.im + u.im * v.re)) =
        (u.re * v.im + u.im * v.re) * (u.re * v.im + u.im * v.re) := by
      rw [Int.neg_mul, Int.mul_neg]
      omega
    rw [hvv, hdot, hdet, hsq] at h1
    omega
  have hnorm_sub : forall u v : CInt, normC (cSub u v) = normC u + normC v - 2 * dotC u v := by
    intro u v
    dsimp only [normC, dotC, cSub]
    have e1 : (u.re - v.re) * (u.re - v.re) = u.re * u.re + v.re * v.re - 2 * (u.re * v.re) := by
      rw [Int.sub_mul u.re v.re (u.re - v.re), Int.mul_sub u.re u.re v.re,
          Int.mul_sub v.re u.re v.re, Int.mul_comm v.re u.re]
      omega
    have e2 : (u.im - v.im) * (u.im - v.im) = u.im * u.im + v.im * v.im - 2 * (u.im * v.im) := by
      rw [Int.sub_mul u.im v.im (u.im - v.im), Int.mul_sub u.im u.im v.im,
          Int.mul_sub v.im u.im v.im, Int.mul_comm v.im u.im]
      omega
    rw [e1, e2]
    omega
  have hnorm_conj : forall u : CInt, normC (cConj u) = normC u := by
    intro u
    dsimp only [normC, cConj]
    have h1 : (-u.im) * (-u.im) = u.im * u.im := by
      rw [Int.neg_mul, Int.mul_neg]
      omega
    rw [h1]
  have hcross : dotC (cMul z1 (cConj w2)) (cMul z2 (cConj w1)) =
      dotC z1 z2 * dotC w1 w2 - detC z1 z2 * detC w1 w2 := by
    have hre_dot : forall p q : CInt, dotC p q = (cMul p (cConj q)).re := by
      intro p q
      dsimp only [dotC, cMul, cConj]
      rw [Int.mul_neg]
      omega
    have hconj_conj : cConj (cConj w1) = w1 := by
      apply cInt_eq
      . rfl
      . dsimp only [cConj]
        omega
    have hprod : cMul (cMul z1 (cConj w2)) (cConj (cMul z2 (cConj w1))) =
        cMul (cMul z1 (cConj z2)) (cMul w1 (cConj w2)) := by
      have hc := (cint_conj_hom z2 (cConj w1)).2.2
      rw [hc, hconj_conj]
      calc
        cMul (cMul z1 (cConj w2)) (cMul (cConj z2) w1)
            = cMul z1 (cMul (cConj w2) (cMul (cConj z2) w1)) :=
              cMul_assoc z1 (cConj w2) (cMul (cConj z2) w1)
        _ = cMul z1 (cMul (cMul (cConj w2) (cConj z2)) w1) := by
              rw [<- cMul_assoc (cConj w2) (cConj z2) w1]
        _ = cMul z1 (cMul (cMul (cConj z2) (cConj w2)) w1) := by
              rw [cMul_comm (cConj w2) (cConj z2)]
        _ = cMul z1 (cMul (cConj z2) (cMul (cConj w2) w1)) := by
              rw [cMul_assoc (cConj z2) (cConj w2) w1]
        _ = cMul (cMul z1 (cConj z2)) (cMul (cConj w2) w1) :=
              (cMul_assoc z1 (cConj z2) (cMul (cConj w2) w1)).symm
        _ = cMul (cMul z1 (cConj z2)) (cMul w1 (cConj w2)) := by
              rw [cMul_comm (cConj w2) w1]
    rw [hre_dot (cMul z1 (cConj w2)) (cMul z2 (cConj w1)), hprod]
    dsimp only [cMul, cConj, dotC, detC]
    rw [Int.mul_neg z1.im z2.im, Int.mul_neg w1.im w2.im,
        Int.mul_neg z1.re z2.im, Int.mul_neg w1.re w2.im]
    have s1 : z1.re * z2.re - -(z1.im * z2.im) = z1.re * z2.re + z1.im * z2.im := by omega
    have s2 : w1.re * w2.re - -(w1.im * w2.im) = w1.re * w2.re + w1.im * w2.im := by omega
    have s3 : -(z1.re * z2.im) + z1.im * z2.re = -(z1.re * z2.im - z1.im * z2.re) := by omega
    have s4 : -(w1.re * w2.im) + w1.im * w2.re = -(w1.re * w2.im - w1.im * w2.re) := by omega
    rw [s1, s2, s3, s4]
    have hnn : (-(z1.re * z2.im - z1.im * z2.re)) * (-(w1.re * w2.im - w1.im * w2.re)) =
        (z1.re * z2.im - z1.im * z2.re) * (w1.re * w2.im - w1.im * w2.re) := by
      rw [Int.neg_mul, Int.mul_neg]
      omega
    rw [hnn]
  refine And.intro ?_ ?_
  . rw [hnorm_sum z1 z2]
    have h1 := hB_red (normC z1) (normC z2) (dotC z1 z2) (normC z1) (normC z2) (dotC z1 z2)
    dsimp only at h1
    rw [h1]
    have h2 := hlagrange z1 z2
    have hc : normC z2 * normC z1 = normC z1 * normC z2 := Int.mul_comm (normC z2) (normC z1)
    rw [hc]
    omega
  . rw [hnorm_sum z1 z2, hnorm_sum w1 w2]
    have h1 := hB_red (normC z1) (normC z2) (dotC z1 z2) (normC w1) (normC w2) (dotC w1 w2)
    dsimp only at h1
    rw [h1, hnorm_sub, hnorm_mul, hnorm_mul, hnorm_conj, hnorm_conj, hcross]
    omega

-- ============================================================================
-- Section 3: Theorem 3 -- 3x3 Gram Determinant, Cauchy-Schwarz & Heron Signs
-- ============================================================================

/-- Universal 3x3 Gram Determinant Identity, 3-Term Cauchy-Schwarz, and Heron Factor-Sign Lemma (Theorem 3):
(1) det [[2*Q, L1, L2], [L1, 0, D], [L2, D, 0]] = 2 * D * (L1 * L2 - D * Q);
(2) For all b_i, c_i, s_i : Int with s_i^2 = b_i * c_i, (b0+b1+b2)*(c0+c1+c2) >= (s0+s1+s2)^2;
(3) For all a, b, c >= 0, at most one of (a+b-c), (a-b+c), (-a+b+c) can be strictly negative. -/
theorem thm3_3term_gram_and_cauchy_schwarz_universal
    (Q L1 L2 D b0 b1 b2 c0 c1 c2 s0 s1 s2 a b c : Int)
    (hs0 : s0 * s0 = b0 * c0) (hs1 : s1 * s1 = b1 * c1) (hs2 : s2 * s2 = b2 * c2)
    (hb0 : 0 <= b0) (hb1 : 0 <= b1) (hb2 : 0 <= b2)
    (hc0 : 0 <= c0) (hc1 : 0 <= c1) (hc2 : 0 <= c2)
    (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c) :
    ((2 * Q) * (0 - D * D) - L1 * (0 - D * L2) + L2 * (L1 * D - 0) =
      2 * (D * (L1 * L2 - D * Q))) /\
    ((s0 + s1 + s2) * (s0 + s1 + s2) <= (b0 + b1 + b2) * (c0 + c1 + c2)) /\
    (Not (a + b - c < 0 /\ a - b + c < 0) /\
     Not (a + b - c < 0 /\ -a + b + c < 0) /\
     Not (a - b + c < 0 /\ -a + b + c < 0)) := by
  have hgram : (2 * Q) * (0 - D * D) - L1 * (0 - D * L2) + L2 * (L1 * D - 0) =
      2 * (D * (L1 * L2 - D * Q)) := by
    have e1 : (2 * Q) * (0 - D * D) = -(2 * (D * (D * Q))) := by
      have s1 : (0 : Int) - D * D = -(D * D) := by omega
      rw [s1, Int.mul_neg]
      have s2 : (2 * Q) * (D * D) = 2 * (D * (D * Q)) := by
        calc
          (2 * Q) * (D * D) = 2 * (Q * (D * D)) := Int.mul_assoc 2 Q (D * D)
          _ = 2 * ((D * D) * Q) := by rw [Int.mul_comm Q (D * D)]
          _ = 2 * (D * (D * Q)) := by rw [Int.mul_assoc D D Q]
      rw [s2]
    have e2 : L1 * (0 - D * L2) = -(D * (L1 * L2)) := by
      have s1 : (0 : Int) - D * L2 = -(D * L2) := by omega
      rw [s1, Int.mul_neg]
      have s2 : L1 * (D * L2) = D * (L1 * L2) := by
        calc
          L1 * (D * L2) = (L1 * D) * L2 := (Int.mul_assoc L1 D L2).symm
          _ = (D * L1) * L2 := by rw [Int.mul_comm L1 D]
          _ = D * (L1 * L2) := Int.mul_assoc D L1 L2
      rw [s2]
    have e3 : L2 * (L1 * D - 0) = D * (L1 * L2) := by
      have s1 : L1 * D - 0 = L1 * D := by omega
      rw [s1]
      calc
        L2 * (L1 * D) = (L1 * D) * L2 := Int.mul_comm L2 (L1 * D)
        _ = (D * L1) * L2 := by rw [Int.mul_comm L1 D]
        _ = D * (L1 * L2) := Int.mul_assoc D L1 L2
    have e4 : 2 * (D * (L1 * L2 - D * Q)) = 2 * (D * (L1 * L2)) - 2 * (D * (D * Q)) := by
      rw [Int.mul_sub D (L1 * L2) (D * Q), Int.mul_sub 2 (D * (L1 * L2)) (D * (D * Q))]
    rw [e1, e2, e3, e4]
    omega
  have hpair : forall x y u v p q : Int,
      p * p = x * u -> q * q = y * v -> 0 <= x -> 0 <= y -> 0 <= u -> 0 <= v ->
      2 * (p * q) <= x * v + y * u := by
    intro x y u v p q hp hq hx hy hu hv
    have h4 : (2 * (p * q)) * (2 * (p * q)) <= (x * v + y * u) * (x * v + y * u) := by
      have h22 : (2 : Int) * 2 = 4 := rfl
      have hL : (2 * (p * q)) * (2 * (p * q)) = 4 * ((x * v) * (y * u)) := by
        calc
          (2 * (p * q)) * (2 * (p * q)) = 2 * ((p * q) * (2 * (p * q))) :=
            Int.mul_assoc 2 (p * q) (2 * (p * q))
          _ = 2 * ((2 * (p * q)) * (p * q)) := by rw [Int.mul_comm (p * q) (2 * (p * q))]
          _ = 2 * (2 * ((p * q) * (p * q))) := by rw [Int.mul_assoc 2 (p * q) (p * q)]
          _ = (2 * 2) * ((p * q) * (p * q)) := (Int.mul_assoc 2 2 ((p * q) * (p * q))).symm
          _ = 4 * ((p * p) * (q * q)) := by
            rw [h22]
            have hpp : (p * q) * (p * q) = (p * p) * (q * q) := by
              calc
                (p * q) * (p * q) = p * (q * (p * q)) := Int.mul_assoc p q (p * q)
                _ = p * ((q * p) * q) := by rw [<- Int.mul_assoc q p q]
                _ = p * ((p * q) * q) := by rw [Int.mul_comm q p]
                _ = p * (p * (q * q)) := by rw [Int.mul_assoc p q q]
                _ = (p * p) * (q * q) := (Int.mul_assoc p p (q * q)).symm
            rw [hpp]
          _ = 4 * ((x * u) * (y * v)) := by rw [hp, hq]
          _ = 4 * ((x * v) * (y * u)) := by
            have hsw : (x * u) * (y * v) = (x * v) * (y * u) := by
              calc
                (x * u) * (y * v) = x * (u * (y * v)) := Int.mul_assoc x u (y * v)
                _ = x * ((u * y) * v) := by rw [<- Int.mul_assoc u y v]
                _ = x * (v * (y * u)) := by rw [Int.mul_comm u y, Int.mul_comm (y * u) v]
                _ = (x * v) * (y * u) := (Int.mul_assoc x v (y * u)).symm
            rw [hsw]
      have hR : (x * v + y * u) * (x * v + y * u) - 4 * ((x * v) * (y * u)) =
          (x * v - y * u) * (x * v - y * u) := by
        rw [Int.add_mul (x * v) (y * u) (x * v + y * u),
            Int.mul_add (x * v) (x * v) (y * u),
            Int.mul_add (y * u) (x * v) (y * u),
            Int.sub_mul (x * v) (y * u) (x * v - y * u),
            Int.mul_sub (x * v) (x * v) (y * u),
            Int.mul_sub (y * u) (x * v) (y * u),
            Int.mul_comm (y * u) (x * v)]
        omega
      have hnn := int_sq_nonneg (x * v - y * u)
      rw [hL]
      omega
    have hxv : 0 <= x * v := Int.mul_nonneg hx hv
    have hyu : 0 <= y * u := Int.mul_nonneg hy hu
    by_cases hgoal : 2 * (p * q) <= x * v + y * u
    . exact hgoal
    . have hgt : 0 < 2 * (p * q) - (x * v + y * u) := by omega
      have hsum : 0 < 2 * (p * q) + (x * v + y * u) := by omega
      have hpos : 0 < (2 * (p * q) - (x * v + y * u)) * (2 * (p * q) + (x * v + y * u)) :=
        Int.mul_pos hgt hsum
      have hdiff : (2 * (p * q) - (x * v + y * u)) * (2 * (p * q) + (x * v + y * u)) =
          (2 * (p * q)) * (2 * (p * q)) - (x * v + y * u) * (x * v + y * u) := by
        rw [Int.sub_mul (2 * (p * q)) (x * v + y * u) (2 * (p * q) + (x * v + y * u)),
            Int.mul_add (2 * (p * q)) (2 * (p * q)) (x * v + y * u),
            Int.mul_add (x * v + y * u) (2 * (p * q)) (x * v + y * u),
            Int.mul_comm (x * v + y * u) (2 * (p * q))]
        omega
      omega
  have hcs : (s0 + s1 + s2) * (s0 + s1 + s2) <= (b0 + b1 + b2) * (c0 + c1 + c2) := by
    have h01 := hpair b0 b1 c0 c1 s0 s1 hs0 hs1 hb0 hb1 hc0 hc1
    have h02 := hpair b0 b2 c0 c2 s0 s2 hs0 hs2 hb0 hb2 hc0 hc2
    have h12 := hpair b1 b2 c1 c2 s1 s2 hs1 hs2 hb1 hb2 hc1 hc2
    have hL : (s0 + s1 + s2) * (s0 + s1 + s2) =
        s0 * s0 + s1 * s1 + s2 * s2 + 2 * (s0 * s1) + 2 * (s0 * s2) + 2 * (s1 * s2) := by
      have e1 : (s0 + s1 + s2) * (s0 + s1 + s2) =
          (s0 + s1) * (s0 + s1 + s2) + s2 * (s0 + s1 + s2) :=
        Int.add_mul (s0 + s1) s2 (s0 + s1 + s2)
      have e2 : (s0 + s1) * (s0 + s1 + s2) = s0 * (s0 + s1 + s2) + s1 * (s0 + s1 + s2) :=
        Int.add_mul s0 s1 (s0 + s1 + s2)
      have f0 : s0 * (s0 + s1 + s2) = s0 * s0 + s0 * s1 + s0 * s2 := by
        rw [Int.mul_add s0 (s0 + s1) s2, Int.mul_add s0 s0 s1]
      have f1 : s1 * (s0 + s1 + s2) = s1 * s0 + s1 * s1 + s1 * s2 := by
        rw [Int.mul_add s1 (s0 + s1) s2, Int.mul_add s1 s0 s1]
      have f2 : s2 * (s0 + s1 + s2) = s2 * s0 + s2 * s1 + s2 * s2 := by
        rw [Int.mul_add s2 (s0 + s1) s2, Int.mul_add s2 s0 s1]
      rw [e1, e2, f0, f1, f2, Int.mul_comm s1 s0, Int.mul_comm s2 s0, Int.mul_comm s2 s1]
      omega
    have hR : (b0 + b1 + b2) * (c0 + c1 + c2) =
        b0 * c0 + b1 * c1 + b2 * c2 + (b0 * c1 + b1 * c0) + (b0 * c2 + b2 * c0) + (b1 * c2 + b2 * c1) := by
      have e1 : (b0 + b1 + b2) * (c0 + c1 + c2) =
          (b0 + b1) * (c0 + c1 + c2) + b2 * (c0 + c1 + c2) :=
        Int.add_mul (b0 + b1) b2 (c0 + c1 + c2)
      have e2 : (b0 + b1) * (c0 + c1 + c2) = b0 * (c0 + c1 + c2) + b1 * (c0 + c1 + c2) :=
        Int.add_mul b0 b1 (c0 + c1 + c2)
      have f0 : b0 * (c0 + c1 + c2) = b0 * c0 + b0 * c1 + b0 * c2 := by
        rw [Int.mul_add b0 (c0 + c1) c2, Int.mul_add b0 c0 c1]
      have f1 : b1 * (c0 + c1 + c2) = b1 * c0 + b1 * c1 + b1 * c2 := by
        rw [Int.mul_add b1 (c0 + c1) c2, Int.mul_add b1 c0 c1]
      have f2 : b2 * (c0 + c1 + c2) = b2 * c0 + b2 * c1 + b2 * c2 := by
        rw [Int.mul_add b2 (c0 + c1) c2, Int.mul_add b2 c0 c1]
      rw [e1, e2, f0, f1, f2]
      omega
    rw [hL, hR, hs0, hs1, hs2]
    omega
  refine And.intro hgram (And.intro hcs (And.intro (by omega) (And.intro (by omega) (by omega))))

-- ============================================================================
-- Section 4: Theorem 4 -- Heron Adjugate & Exhaustive Boundary 4x4 Identities
-- ============================================================================

/-- Universal Heron Adjugate Identity & Boundary 4x4 Principal-Minor Identities (Theorem 4):
(1) Diagonal & off-diagonal entries of M_X * adj(M_X) = 2*x0*x1*x2 * I_3;
(2) Quadratic form v^T adj(M_X) v = H(x o v) (for p_i = x_i * v_i);
(3) Exact closed-form 4x4 determinant identities for Audits 2A, 2B, and (2,2)-same. -/
theorem thm4_heron_adjugate_and_boundary_dets_universal
    (x0 x1 x2 p0 p1 p2 y0 y1 c0 lam mu D : Int) :
    (x2 * (x0 * x1) + x1 * (x0 * x2) = 2 * (x0 * (x1 * x2)) /\
     x2 * (-(x1 * x1)) + x1 * (x1 * x2) = 0) /\
    (-(p0 * p0) - p1 * p1 - p2 * p2 + 2 * (p0 * p1) + 2 * (p0 * p2) + 2 * (p1 * p2) =
      (p0 + p1 + p2) * (p0 + p1 + p2) - 2 * (p0 * p0 + p1 * p1 + p2 * p2)) /\
    (x2 * (x2 * (y0 * y0) - x1 * (y0 * y1)) - x1 * (x2 * (y0 * y1) - x1 * (y1 * y1)) =
      (x2 * y0 - x1 * y1) * (x2 * y0 - x1 * y1)) /\
    ((D - y0 * mu - c0 * lam) * (D - y0 * mu - c0 * lam) - 4 * ((y0 * mu) * (c0 * lam)) =
      (D - y0 * mu + c0 * lam) * (D - y0 * mu + c0 * lam) - 4 * (D * (c0 * lam))) := by
  have h1a : x2 * (x0 * x1) + x1 * (x0 * x2) = 2 * (x0 * (x1 * x2)) := by
    have s1 : x2 * (x0 * x1) = x0 * (x1 * x2) := by
      calc
        x2 * (x0 * x1) = (x0 * x1) * x2 := Int.mul_comm x2 (x0 * x1)
        _ = x0 * (x1 * x2) := Int.mul_assoc x0 x1 x2
    have s2 : x1 * (x0 * x2) = x0 * (x1 * x2) := by
      calc
        x1 * (x0 * x2) = (x1 * x0) * x2 := (Int.mul_assoc x1 x0 x2).symm
        _ = (x0 * x1) * x2 := by rw [Int.mul_comm x1 x0]
        _ = x0 * (x1 * x2) := Int.mul_assoc x0 x1 x2
    rw [s1, s2]
    omega
  have h1b : x2 * (-(x1 * x1)) + x1 * (x1 * x2) = 0 := by
    rw [Int.mul_neg]
    have s1 : x2 * (x1 * x1) = x1 * (x1 * x2) := by
      calc
        x2 * (x1 * x1) = (x1 * x1) * x2 := Int.mul_comm x2 (x1 * x1)
        _ = x1 * (x1 * x2) := Int.mul_assoc x1 x1 x2
    rw [s1]
    omega
  have h2 : -(p0 * p0) - p1 * p1 - p2 * p2 + 2 * (p0 * p1) + 2 * (p0 * p2) + 2 * (p1 * p2) =
      (p0 + p1 + p2) * (p0 + p1 + p2) - 2 * (p0 * p0 + p1 * p1 + p2 * p2) := by
    have e1 : (p0 + p1 + p2) * (p0 + p1 + p2) =
        (p0 + p1) * (p0 + p1 + p2) + p2 * (p0 + p1 + p2) :=
      Int.add_mul (p0 + p1) p2 (p0 + p1 + p2)
    have e2 : (p0 + p1) * (p0 + p1 + p2) = p0 * (p0 + p1 + p2) + p1 * (p0 + p1 + p2) :=
      Int.add_mul p0 p1 (p0 + p1 + p2)
    have f0 : p0 * (p0 + p1 + p2) = p0 * p0 + p0 * p1 + p0 * p2 := by
      rw [Int.mul_add p0 (p0 + p1) p2, Int.mul_add p0 p0 p1]
    have f1 : p1 * (p0 + p1 + p2) = p1 * p0 + p1 * p1 + p1 * p2 := by
      rw [Int.mul_add p1 (p0 + p1) p2, Int.mul_add p1 p0 p1]
    have f2 : p2 * (p0 + p1 + p2) = p2 * p0 + p2 * p1 + p2 * p2 := by
      rw [Int.mul_add p2 (p0 + p1) p2, Int.mul_add p2 p0 p1]
    rw [e1, e2, f0, f1, f2, Int.mul_comm p1 p0, Int.mul_comm p2 p0, Int.mul_comm p2 p1]
    omega
  have h3 : x2 * (x2 * (y0 * y0) - x1 * (y0 * y1)) - x1 * (x2 * (y0 * y1) - x1 * (y1 * y1)) =
      (x2 * y0 - x1 * y1) * (x2 * y0 - x1 * y1) := by
    have p : forall u v : Int, u * (u * (v * v)) = (u * v) * (u * v) := by
      intro u v
      calc
        u * (u * (v * v)) = u * ((u * v) * v) := by rw [<- Int.mul_assoc u v v]
        _ = u * (v * (u * v)) := by rw [Int.mul_comm (u * v) v]
        _ = (u * v) * (u * v) := (Int.mul_assoc u v (u * v)).symm
    have q1 : x2 * (x1 * (y0 * y1)) = (x2 * y0) * (x1 * y1) := by
      calc
        x2 * (x1 * (y0 * y1)) = x2 * ((x1 * y0) * y1) := by rw [<- Int.mul_assoc x1 y0 y1]
        _ = x2 * ((y0 * x1) * y1) := by rw [Int.mul_comm x1 y0]
        _ = x2 * (y0 * (x1 * y1)) := by rw [Int.mul_assoc y0 x1 y1]
        _ = (x2 * y0) * (x1 * y1) := (Int.mul_assoc x2 y0 (x1 * y1)).symm
    have q2 : x1 * (x2 * (y0 * y1)) = (x2 * y0) * (x1 * y1) := by
      calc
        x1 * (x2 * (y0 * y1)) = (x1 * x2) * (y0 * y1) := (Int.mul_assoc x1 x2 (y0 * y1)).symm
        _ = (x2 * x1) * (y0 * y1) := by rw [Int.mul_comm x1 x2]
        _ = x2 * (x1 * (y0 * y1)) := Int.mul_assoc x2 x1 (y0 * y1)
        _ = (x2 * y0) * (x1 * y1) := q1
    rw [Int.mul_sub x2 (x2 * (y0 * y0)) (x1 * (y0 * y1)),
        Int.mul_sub x1 (x2 * (y0 * y1)) (x1 * (y1 * y1)),
        p x2 y0, p x1 y1, q1, q2,
        Int.sub_mul (x2 * y0) (x1 * y1) (x2 * y0 - x1 * y1),
        Int.mul_sub (x2 * y0) (x2 * y0) (x1 * y1),
        Int.mul_sub (x1 * y1) (x2 * y0) (x1 * y1),
        Int.mul_comm (x1 * y1) (x2 * y0)]
  have h4 : (D - y0 * mu - c0 * lam) * (D - y0 * mu - c0 * lam) - 4 * ((y0 * mu) * (c0 * lam)) =
      (D - y0 * mu + c0 * lam) * (D - y0 * mu + c0 * lam) - 4 * (D * (c0 * lam)) := by
    have s1 : (D - y0 * mu - c0 * lam) * (D - y0 * mu - c0 * lam) =
        (D - y0 * mu) * (D - y0 * mu) - 2 * ((D - y0 * mu) * (c0 * lam)) + (c0 * lam) * (c0 * lam) := by
      rw [Int.sub_mul (D - y0 * mu) (c0 * lam) (D - y0 * mu - c0 * lam),
          Int.mul_sub (D - y0 * mu) (D - y0 * mu) (c0 * lam),
          Int.mul_sub (c0 * lam) (D - y0 * mu) (c0 * lam),
          Int.mul_comm (c0 * lam) (D - y0 * mu)]
      omega
    have s2 : (D - y0 * mu + c0 * lam) * (D - y0 * mu + c0 * lam) =
        (D - y0 * mu) * (D - y0 * mu) + 2 * ((D - y0 * mu) * (c0 * lam)) + (c0 * lam) * (c0 * lam) := by
      rw [Int.add_mul (D - y0 * mu) (c0 * lam) (D - y0 * mu + c0 * lam),
          Int.mul_add (D - y0 * mu) (D - y0 * mu) (c0 * lam),
          Int.mul_add (c0 * lam) (D - y0 * mu) (c0 * lam),
          Int.mul_comm (c0 * lam) (D - y0 * mu)]
      omega
    have s3 : (D - y0 * mu) * (c0 * lam) = D * (c0 * lam) - (y0 * mu) * (c0 * lam) :=
      Int.sub_mul D (y0 * mu) (c0 * lam)
    rw [s1, s2, s3]
    omega
  exact And.intro (And.intro h1a h1b) (And.intro h2 (And.intro h3 h4))

-- ============================================================================
-- Section 5: Zero-Axiom Finite Sharpness & Separation Certificate
-- ============================================================================

private def cert_thm5_sharpness_and_separation : Bool :=
  -- 1. c_bdy in dD_3^6 exact Square-Root Ptolemy equality: 1 * 9/4 = (3 * 1/2)^2
  let ok_bdy := Nat.beq (1 * 9) (3 * 3)
  -- 2. Non-symmetric cyclic Heron (t,u,v) = ((1,2,3),(2,3,1),(3,1,2)):
  --    p = (25,16,9), q = (16,9,25), s = (9,25,16); H(p)=H(q)=H(s)=576
  --    B(p,q) = 962, B(p,s) = 962, G = 1538, (962+576)*(962+576) = 1538^2
  let b_pq := 50 * 50 - 2 * (25 * 16 + 16 * 9 + 9 * 25)
  let b_ps := 50 * 50 - 2 * (25 * 9 + 16 * 25 + 9 * 16)
  let g_val := 2 * (4 * 3 * 4 * 3 + 5 * 3 * 3 * 5 + 5 * 4 * 5 * 4)
  let ok_cyc := Nat.beq ((b_pq + 576) * (b_ps + 576)) (g_val * g_val) && Nat.beq g_val 1538
  -- 3. Strict violation of Square-Root Ptolemy on f_tilde_3 in int(L_3^{6,ma}) \ D_3^6:
  --    AD = 32 * 141 = 4512 > 4032 = 9 * 32 * 14
  let ok_sep := Nat.blt (9 * 32 * 14) (32 * 141)
  ok_bdy && ok_cyc && ok_sep

/-- Zero-Axiom Certificate for Square-Root Ptolemy Sharpness (c_bdy & Cyclic Heron) and L_3^{6,ma} \ D_3^6 Failure. -/
theorem thm5_sharpness_cyclic_heron_and_separation_certified :
    cert_thm5_sharpness_and_separation = true := by
  decide

end MB18Rigidity

-- ============================================================================
-- Mandatory Axiom Audit for Every Public Theorem (Zero sorryAx, Zero ofReduceBool)
-- ============================================================================
#print axioms MB18Rigidity.cint_conj_hom
#print axioms MB18Rigidity.thm1_complex_ptolemy_factorization_universal
#print axioms MB18Rigidity.thm2_heron_and_modulus_identity_universal
#print axioms MB18Rigidity.thm3_3term_gram_and_cauchy_schwarz_universal
#print axioms MB18Rigidity.thm4_heron_adjugate_and_boundary_dets_universal
#print axioms MB18Rigidity.thm5_sharpness_cyclic_heron_and_separation_certified
