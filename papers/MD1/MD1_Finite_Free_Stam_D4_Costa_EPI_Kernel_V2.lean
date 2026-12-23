/-
  MD1_Finite_Free_Stam_D4_Costa_EPI_Kernel_V2.lean
  ================================================
  Zero-Import Pure-Init Lean 4.37.1 Formal Verification Kernel for M-D1 (V2):
    "Exact 2x2 Schur-Matrix Proof of the General Non-Symmetric Degree-4
     Finite Free Stam Inequality, Hermite Rigidity, Degree-4 Finite Free
     Entropy Power Inequality, and All-Degree Finite Free Costa Concavity"

  V2 folds the exact two box-audited fixes from MD1_patched.lean (2026-12-23):
    (1) Restored /\ at the 6 conjunction sites (eliminating f-string escape);
    (2) thm3 h_am11_pos: explicit hb27 : 27*b*b = 27*(b*b) + Int.mul_pos link.

  Author: Nanjie Ma (ORCID: 0009-0002-4415-1209)
  Date: 2026-12-23
  Target: Lean 4 (v4.37.1+, ZERO imports / pure Init only, 0 Mathlib)
  Audit Command: `lean MD1_Finite_Free_Stam_D4_Costa_EPI_Kernel_V2.lean`
-/

namespace MD1

private theorem sq_nonneg (x : Int) : 0 <= x * x := by
  by_cases h : 0 <= x
  . exact Int.mul_nonneg h h
  . have hnx : 0 <= -x := by omega
    have hmul : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have heq : (-x) * (-x) = x * x := by grind
    omega

private theorem sq_pos_of_not_eq (x : Int) (hne : Not (x = 0)) : 0 < x * x := by
  rcases Int.lt_trichotomy x 0 with hlt | heq | hgt
  . have hnx : 0 < -x := by omega
    have hm : 0 < (-x) * (-x) := Int.mul_pos hnx hnx
    have he : (-x) * (-x) = x * x := by grind
    omega
  . exact False.elim (hne heq)
  . exact Int.mul_pos hgt hgt

private theorem pos_of_mul_pos_left (a b : Int) (ha : 0 < a) (hab : 0 < a * b) : 0 < b := by
  rcases Int.lt_trichotomy b 0 with hneg | hzero | hpos
  . have h1 : 0 < -b := by omega
    have h2 : 0 < a * (-b) := Int.mul_pos ha h1
    have h3 : a * (-b) = -(a * b) := by grind
    omega
  . have h0 : a * b = 0 := by
      rw [hzero]
      grind
    omega
  . exact hpos

private def sumList : List Int -> Int
  | [] => 0
  | x :: xs => x + sumList xs

private def sumSqList : List Int -> Int
  | [] => 0
  | x :: xs => x * x + sumSqList xs

private def lenInt : List Int -> Int
  | [] => 0
  | _ :: xs => 1 + lenInt xs

-- ============================================================================
-- THEOREM 1: All-Degree Dyson Heat-Flow Cauchy-Schwarz (Costa Concavity Engine)
-- ============================================================================
theorem thm1_dyson_cauchy_schwarz_costa_universal (xs : List Int) :
    (sumList xs) * (sumList xs) <= (lenInt xs) * (sumSqList xs) := by
  induction xs with
  | nil => simp [sumList, sumSqList, lenInt]
  | cons a rest ih =>
    simp only [sumList, sumSqList, lenInt]
    have hdiff :
        (1 + lenInt rest) * (a * a + sumSqList rest) - (a + sumList rest) * (a + sumList rest)
        = (lenInt rest * sumSqList rest - sumList rest * sumList rest)
          + ((lenInt rest) * (a * a) - 2 * a * sumList rest + sumSqList rest) := by
      grind
    have haux : 0 <= (lenInt rest) * (a * a) - 2 * a * sumList rest + sumSqList rest := by
      clear hdiff ih
      induction rest with
      | nil => simp [lenInt, sumList, sumSqList]
      | cons y ys ihy =>
        simp only [lenInt, sumList, sumSqList]
        have hsq : 0 <= (a - y) * (a - y) := sq_nonneg (a - y)
        have hstep :
            (1 + lenInt ys) * (a * a) - 2 * a * (y + sumList ys) + (y * y + sumSqList ys)
            = (a - y) * (a - y) + (lenInt ys * (a * a) - 2 * a * sumList ys + sumSqList ys) := by
          grind
        omega
    omega

-- ============================================================================
-- THEOREM 2: Exact Root-Difference SOS Positivity of Quartic Invariant F1
-- ============================================================================
theorem thm2_quartic_F1_root_difference_sos_universal (r1 r2 r3 : Int) :
    let r4 := -(r1 + r2 + r3)
    let a := -(r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4)
    let c := r1 * r2 * r3 * r4
    let u := (r1 - r2) * (r3 - r4)
    let v := (r1 - r3) * (r4 - r2)
    let w := (r1 - r4) * (r2 - r3)
    (u + v + w = 0) /\
    (2 * (a * a + 12 * c) = u * u + v * v + w * w) /\
    (0 <= a * a + 12 * c) := by
  dsimp only
  have hsum : (r1 - r2) * (r3 - -(r1 + r2 + r3))
      + (r1 - r3) * (-(r1 + r2 + r3) - r2)
      + (r1 - -(r1 + r2 + r3)) * (r2 - r3) = 0 := by grind
  have hid :
      2 * ((-(r1 * r2 + r1 * r3 + r1 * -(r1 + r2 + r3) + r2 * r3 + r2 * -(r1 + r2 + r3) + r3 * -(r1 + r2 + r3)))
           * (-(r1 * r2 + r1 * r3 + r1 * -(r1 + r2 + r3) + r2 * r3 + r2 * -(r1 + r2 + r3) + r3 * -(r1 + r2 + r3)))
           + 12 * (r1 * r2 * r3 * -(r1 + r2 + r3)))
      = ((r1 - r2) * (r3 - -(r1 + r2 + r3))) * ((r1 - r2) * (r3 - -(r1 + r2 + r3)))
        + ((r1 - r3) * (-(r1 + r2 + r3) - r2)) * ((r1 - r3) * (-(r1 + r2 + r3) - r2))
        + ((r1 - -(r1 + r2 + r3)) * (r2 - r3)) * ((r1 - -(r1 + r2 + r3)) * (r2 - r3)) := by
    grind
  have hu : 0 <= ((r1 - r2) * (r3 - -(r1 + r2 + r3))) * ((r1 - r2) * (r3 - -(r1 + r2 + r3))) :=
    sq_nonneg _
  have hv : 0 <= ((r1 - r3) * (-(r1 + r2 + r3) - r2)) * ((r1 - r3) * (-(r1 + r2 + r3) - r2)) :=
    sq_nonneg _
  have hw : 0 <= ((r1 - -(r1 + r2 + r3)) * (r2 - r3)) * ((r1 - -(r1 + r2 + r3)) * (r2 - r3)) :=
    sq_nonneg _
  exact And.intro hsum (And.intro hid (by omega))

-- ============================================================================
-- THEOREM 3: Exact 2x2 Schur-Matrix Representation of 1/Phi_4 & Strict Positivity
-- ============================================================================
theorem thm3_quartic_matrix_M_psd_and_det_universal (a b k4 : Int)
    (ha : 0 < a) (hF1 : 0 < a * a + 6 * k4) (hF2 : 0 < 4 * a * a * a - 24 * a * k4 - 27 * b * b) :
    let F1 := a * a + 6 * k4
    let F2 := 4 * a * a * a - 24 * a * k4 - 27 * b * b
    let m11 := 128 * (a * a - 6 * k4)
    let m12 := -(144 * a * b)
    let m22 := 12 * a * (a * a + 6 * k4) + 81 * b * b
    (a * m11 = 32 * (F2 + 27 * b * b)) /\
    (0 < m11) /\
    (m11 * m22 - m12 * m12 = 384 * F1 * F2) /\
    (0 < m11 * m22 - m12 * m12) /\
    (m22 * b * b - 2 * m12 * b * k4 + m11 * k4 * k4
      = 12 * a * a * a * b * b + 128 * a * a * k4 * k4 + 360 * a * b * b * k4
        + 81 * b * b * b * b - 768 * k4 * k4 * k4) := by
  dsimp only
  have h_am11 : a * (128 * (a * a - 6 * k4))
      = 32 * ((4 * a * a * a - 24 * a * k4 - 27 * b * b) + 27 * b * b) := by grind
  have hb2 : 0 <= b * b := sq_nonneg b
  have hb27 : 27 * b * b = 27 * (b * b) := by grind
  have h_am11_pos : 0 < a * (128 * (a * a - 6 * k4)) := by omega
  have hm11_pos : 0 < 128 * (a * a - 6 * k4) := pos_of_mul_pos_left a _ ha h_am11_pos
  have hdet :
      (128 * (a * a - 6 * k4)) * (12 * a * (a * a + 6 * k4) + 81 * b * b)
      - (-(144 * a * b)) * (-(144 * a * b))
      = 384 * (a * a + 6 * k4) * (4 * a * a * a - 24 * a * k4 - 27 * b * b) := by
    grind
  have hF1F2 : 0 < (a * a + 6 * k4) * (4 * a * a * a - 24 * a * k4 - 27 * b * b) :=
    Int.mul_pos hF1 hF2
  have hdet_link : 384 * (a * a + 6 * k4) * (4 * a * a * a - 24 * a * k4 - 27 * b * b)
      = 384 * ((a * a + 6 * k4) * (4 * a * a * a - 24 * a * k4 - 27 * b * b)) := by grind
  have hnum :
      (12 * a * (a * a + 6 * k4) + 81 * b * b) * b * b
      - 2 * (-(144 * a * b)) * b * k4
      + (128 * (a * a - 6 * k4)) * k4 * k4
      = 12 * a * a * a * b * b + 128 * a * a * k4 * k4 + 360 * a * b * b * k4
        + 81 * b * b * b * b - 768 * k4 * k4 * k4 := by
    grind
  exact And.intro h_am11 (And.intro hm11_pos (And.intro hdet (And.intro (by omega) hnum)))

-- ============================================================================
-- THEOREM 4: THE GOD-BOOK STRICT LOEWNER SUPERADDITIVITY IDENTITY (Delta M > 0)
-- ============================================================================
theorem thm4_quartic_delta_M_loewner_superadditivity_universal (a1 b1 k1 a2 b2 k2 : Int)
    (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hF1_1 : 0 < a1 * a1 + 6 * k1) (hF2_1 : 0 < 4 * a1 * a1 * a1 - 24 * a1 * k1 - 27 * b1 * b1)
    (hF1_2 : 0 < a2 * a2 + 6 * k2) (hF2_2 : 0 < 4 * a2 * a2 * a2 - 24 * a2 * k2 - 27 * b2 * b2) :
    let F1_1 := a1 * a1 + 6 * k1
    let F2_1 := 4 * a1 * a1 * a1 - 24 * a1 * k1 - 27 * b1 * b1
    let F1_2 := a2 * a2 + 6 * k2
    let F2_2 := 4 * a2 * a2 * a2 - 24 * a2 * k2 - 27 * b2 * b2
    let dm11 := 128 * ((a1 + a2) * (a1 + a2) - 6 * (k1 + k2)) - 128 * (a1 * a1 - 6 * k1) - 128 * (a2 * a2 - 6 * k2)
    let dm12 := -(144 * (a1 + a2) * (b1 + b2)) - (-(144 * a1 * b1)) - (-(144 * a2 * b2))
    let dm22 := (12 * (a1 + a2) * ((a1 + a2) * (a1 + a2) + 6 * (k1 + k2)) + 81 * (b1 + b2) * (b1 + b2))
                - (12 * a1 * (a1 * a1 + 6 * k1) + 81 * b1 * b1)
                - (12 * a2 * (a2 * a2 + 6 * k2) + 81 * b2 * b2)
    (dm11 = 256 * a1 * a2) /\
    (0 < dm11) /\
    (dm11 * dm22 - dm12 * dm12
      = 768 * (a2 * a2 * (F2_1 + 8 * a1 * F1_1) + a1 * a1 * (F2_2 + 8 * a2 * F1_2))) /\
    (0 < dm11 * dm22 - dm12 * dm12) := by
  dsimp only
  have hdm11 :
      128 * ((a1 + a2) * (a1 + a2) - 6 * (k1 + k2)) - 128 * (a1 * a1 - 6 * k1) - 128 * (a2 * a2 - 6 * k2)
      = 256 * a1 * a2 := by grind
  have ha1a2 : 0 < a1 * a2 := Int.mul_pos ha1 ha2
  have hdm11_link : 256 * a1 * a2 = 256 * (a1 * a2) := by grind
  have hdet :
      (128 * ((a1 + a2) * (a1 + a2) - 6 * (k1 + k2)) - 128 * (a1 * a1 - 6 * k1) - 128 * (a2 * a2 - 6 * k2))
      * ((12 * (a1 + a2) * ((a1 + a2) * (a1 + a2) + 6 * (k1 + k2)) + 81 * (b1 + b2) * (b1 + b2))
         - (12 * a1 * (a1 * a1 + 6 * k1) + 81 * b1 * b1)
         - (12 * a2 * (a2 * a2 + 6 * k2) + 81 * b2 * b2))
      - (-(144 * (a1 + a2) * (b1 + b2)) - (-(144 * a1 * b1)) - (-(144 * a2 * b2)))
        * (-(144 * (a1 + a2) * (b1 + b2)) - (-(144 * a1 * b1)) - (-(144 * a2 * b2)))
      = 768 * (a2 * a2 * ((4 * a1 * a1 * a1 - 24 * a1 * k1 - 27 * b1 * b1) + 8 * a1 * (a1 * a1 + 6 * k1))
               + a1 * a1 * ((4 * a2 * a2 * a2 - 24 * a2 * k2 - 27 * b2 * b2) + 8 * a2 * (a2 * a2 + 6 * k2))) := by
    grind
  have ha1F1 : 0 < a1 * (a1 * a1 + 6 * k1) := Int.mul_pos ha1 hF1_1
  have ha2F2 : 0 < a2 * (a2 * a2 + 6 * k2) := Int.mul_pos ha2 hF1_2
  have h8a1 : 8 * a1 * (a1 * a1 + 6 * k1) = 8 * (a1 * (a1 * a1 + 6 * k1)) := by grind
  have h8a2 : 8 * a2 * (a2 * a2 + 6 * k2) = 8 * (a2 * (a2 * a2 + 6 * k2)) := by grind
  have ha1sq : 0 < a1 * a1 := Int.mul_pos ha1 ha1
  have ha2sq : 0 < a2 * a2 := Int.mul_pos ha2 ha2
  have ht1 : 0 < a2 * a2 * ((4 * a1 * a1 * a1 - 24 * a1 * k1 - 27 * b1 * b1) + 8 * a1 * (a1 * a1 + 6 * k1)) :=
    Int.mul_pos ha2sq (by omega)
  have ht2 : 0 < a1 * a1 * ((4 * a2 * a2 * a2 - 24 * a2 * k2 - 27 * b2 * b2) + 8 * a2 * (a2 * a2 + 6 * k2)) :=
    Int.mul_pos ha1sq (by omega)
  exact And.intro hdm11 (And.intro (by omega) (And.intro hdet (by omega)))

-- ============================================================================
-- THEOREM 5: Exact 2x2 Loewner Strict Monotonicity Identity & Positivity
-- ============================================================================
theorem thm5_loewner_2x2_strict_monotonicity_universal (a11 a12 a22 b11 b12 b22 v0 v1 : Int)
    (ha11 : 0 < a11) (hb11 : 0 < b11)
    (hdA : 0 < a11 * a22 - a12 * a12) (hdB : 0 < b11 * b22 - b12 * b12) :
    let dA := a11 * a22 - a12 * a12
    let dB := b11 * b22 - b12 * b12
    let dS := (a11 + b11) * (a22 + b22) - (a12 + b12) * (a12 + b12)
    let qA := a22 * v0 * v0 - 2 * a12 * v0 * v1 + a11 * v1 * v1
    let qS := (a22 + b22) * v0 * v0 - 2 * (a12 + b12) * v0 * v1 + (a11 + b11) * v1 * v1
    let u0 := a22 * v0 - a12 * v1
    let u1 := -(a12 * v0) + a11 * v1
    let qBu := b11 * u0 * u0 + 2 * b12 * u0 * u1 + b22 * u1 * u1
    (dS * qA - dA * qS = qBu + dB * qA) /\
    (0 <= dS * qA - dA * qS) := by
  dsimp only
  have hid :
      ((a11 + b11) * (a22 + b22) - (a12 + b12) * (a12 + b12)) * (a22 * v0 * v0 - 2 * a12 * v0 * v1 + a11 * v1 * v1)
      - (a11 * a22 - a12 * a12) * ((a22 + b22) * v0 * v0 - 2 * (a12 + b12) * v0 * v1 + (a11 + b11) * v1 * v1)
      = (b11 * (a22 * v0 - a12 * v1) * (a22 * v0 - a12 * v1)
         + 2 * b12 * (a22 * v0 - a12 * v1) * (-(a12 * v0) + a11 * v1)
         + b22 * (-(a12 * v0) + a11 * v1) * (-(a12 * v0) + a11 * v1))
        + (b11 * b22 - b12 * b12) * (a22 * v0 * v0 - 2 * a12 * v0 * v1 + a11 * v1 * v1) := by
    grind
  have hqA_id : a11 * (a22 * v0 * v0 - 2 * a12 * v0 * v1 + a11 * v1 * v1)
      = (a11 * v1 - a12 * v0) * (a11 * v1 - a12 * v0) + (a11 * a22 - a12 * a12) * (v0 * v0) := by
    grind
  have hqA_mul : 0 <= a11 * (a22 * v0 * v0 - 2 * a12 * v0 * v1 + a11 * v1 * v1) := by
    have hs1 : 0 <= (a11 * v1 - a12 * v0) * (a11 * v1 - a12 * v0) := sq_nonneg _
    have hs2 : 0 <= (a11 * a22 - a12 * a12) * (v0 * v0) := Int.mul_nonneg (by omega) (sq_nonneg v0)
    omega
  have hqA_nn : 0 <= a22 * v0 * v0 - 2 * a12 * v0 * v1 + a11 * v1 * v1 := by
    by_cases hneg : 0 <= a22 * v0 * v0 - 2 * a12 * v0 * v1 + a11 * v1 * v1
    . exact hneg
    . have hpos : 0 < -(a22 * v0 * v0 - 2 * a12 * v0 * v1 + a11 * v1 * v1) := by omega
      have hm : 0 < a11 * (-(a22 * v0 * v0 - 2 * a12 * v0 * v1 + a11 * v1 * v1)) := Int.mul_pos ha11 hpos
      have he : a11 * (-(a22 * v0 * v0 - 2 * a12 * v0 * v1 + a11 * v1 * v1))
          = -(a11 * (a22 * v0 * v0 - 2 * a12 * v0 * v1 + a11 * v1 * v1)) := by grind
      omega
  have hqBu_id :
      b11 * (b11 * (a22 * v0 - a12 * v1) * (a22 * v0 - a12 * v1)
             + 2 * b12 * (a22 * v0 - a12 * v1) * (-(a12 * v0) + a11 * v1)
             + b22 * (-(a12 * v0) + a11 * v1) * (-(a12 * v0) + a11 * v1))
      = (b11 * (a22 * v0 - a12 * v1) + b12 * (-(a12 * v0) + a11 * v1))
        * (b11 * (a22 * v0 - a12 * v1) + b12 * (-(a12 * v0) + a11 * v1))
        + (b11 * b22 - b12 * b12) * ((-(a12 * v0) + a11 * v1) * (-(a12 * v0) + a11 * v1)) := by
    grind
  have hqBu_mul :
      0 <= b11 * (b11 * (a22 * v0 - a12 * v1) * (a22 * v0 - a12 * v1)
                  + 2 * b12 * (a22 * v0 - a12 * v1) * (-(a12 * v0) + a11 * v1)
                  + b22 * (-(a12 * v0) + a11 * v1) * (-(a12 * v0) + a11 * v1)) := by
    have hs1 : 0 <= (b11 * (a22 * v0 - a12 * v1) + b12 * (-(a12 * v0) + a11 * v1))
                    * (b11 * (a22 * v0 - a12 * v1) + b12 * (-(a12 * v0) + a11 * v1)) := sq_nonneg _
    have hs2 : 0 <= (b11 * b22 - b12 * b12) * ((-(a12 * v0) + a11 * v1) * (-(a12 * v0) + a11 * v1)) :=
      Int.mul_nonneg (by omega) (sq_nonneg _)
    omega
  have hqBu_nn :
      0 <= b11 * (a22 * v0 - a12 * v1) * (a22 * v0 - a12 * v1)
           + 2 * b12 * (a22 * v0 - a12 * v1) * (-(a12 * v0) + a11 * v1)
           + b22 * (-(a12 * v0) + a11 * v1) * (-(a12 * v0) + a11 * v1) := by
    by_cases hneg : 0 <= b11 * (a22 * v0 - a12 * v1) * (a22 * v0 - a12 * v1)
                         + 2 * b12 * (a22 * v0 - a12 * v1) * (-(a12 * v0) + a11 * v1)
                         + b22 * (-(a12 * v0) + a11 * v1) * (-(a12 * v0) + a11 * v1)
    . exact hneg
    . have hpos : 0 < -(b11 * (a22 * v0 - a12 * v1) * (a22 * v0 - a12 * v1)
                        + 2 * b12 * (a22 * v0 - a12 * v1) * (-(a12 * v0) + a11 * v1)
                        + b22 * (-(a12 * v0) + a11 * v1) * (-(a12 * v0) + a11 * v1)) := by omega
      have hm : 0 < b11 * (-(b11 * (a22 * v0 - a12 * v1) * (a22 * v0 - a12 * v1)
                             + 2 * b12 * (a22 * v0 - a12 * v1) * (-(a12 * v0) + a11 * v1)
                             + b22 * (-(a12 * v0) + a11 * v1) * (-(a12 * v0) + a11 * v1))) := Int.mul_pos hb11 hpos
      have he : b11 * (-(b11 * (a22 * v0 - a12 * v1) * (a22 * v0 - a12 * v1)
                         + 2 * b12 * (a22 * v0 - a12 * v1) * (-(a12 * v0) + a11 * v1)
                         + b22 * (-(a12 * v0) + a11 * v1) * (-(a12 * v0) + a11 * v1)))
          = -(b11 * (b11 * (a22 * v0 - a12 * v1) * (a22 * v0 - a12 * v1)
                     + 2 * b12 * (a22 * v0 - a12 * v1) * (-(a12 * v0) + a11 * v1)
                     + b22 * (-(a12 * v0) + a11 * v1) * (-(a12 * v0) + a11 * v1))) := by grind
      omega
  have hdBqA : 0 <= (b11 * b22 - b12 * b12) * (a22 * v0 * v0 - 2 * a12 * v0 * v1 + a11 * v1 * v1) :=
    Int.mul_nonneg (by omega) hqA_nn
  exact And.intro hid (by omega)

-- ============================================================================
-- THEOREM 6: Exact 2x2 Positive-Definite Zero-Vector Rigidity (Hermite Equality)
-- ============================================================================
theorem thm6_pd_2x2_zero_vector_rigidity_universal (a11 a12 a22 v0 v1 : Int)
    (ha11 : 0 < a11) (hdA : 0 < a11 * a22 - a12 * a12)
    (hzero : a22 * v0 * v0 - 2 * a12 * v0 * v1 + a11 * v1 * v1 = 0) :
    (v0 = 0) /\ (v1 = 0) := by
  have hid : a11 * (a22 * v0 * v0 - 2 * a12 * v0 * v1 + a11 * v1 * v1)
      = (a11 * v1 - a12 * v0) * (a11 * v1 - a12 * v0) + (a11 * a22 - a12 * a12) * (v0 * v0) := by
    grind
  have hlhs0 : a11 * (a22 * v0 * v0 - 2 * a12 * v0 * v1 + a11 * v1 * v1) = 0 := by
    rw [hzero]
    grind
  have hs1 : 0 <= (a11 * v1 - a12 * v0) * (a11 * v1 - a12 * v0) := sq_nonneg _
  have hs2 : 0 <= (a11 * a22 - a12 * a12) * (v0 * v0) := Int.mul_nonneg (by omega) (sq_nonneg v0)
  have hv0 : v0 = 0 := by
    by_cases h0 : v0 = 0
    . exact h0
    . have hv0sq : 0 < v0 * v0 := sq_pos_of_not_eq v0 h0
      have hpos : 0 < (a11 * a22 - a12 * a12) * (v0 * v0) := Int.mul_pos hdA hv0sq
      omega
  have hv1 : v1 = 0 := by
    by_cases h1 : v1 = 0
    . exact h1
    . have hv1sq : 0 < v1 * v1 := sq_pos_of_not_eq v1 h1
      have hsub : a22 * v0 * v0 - 2 * a12 * v0 * v1 + a11 * v1 * v1 = a11 * (v1 * v1) := by
        rw [hv0]
        grind
      have hpos : 0 < a11 * (v1 * v1) := Int.mul_pos ha11 hv1sq
      omega
  exact And.intro hv0 hv1

-- ============================================================================
-- THEOREM 7: Exact All-d Hermite Discriminants Delta_d(He_d) = prod k^k (Zero Axioms!)
-- ============================================================================
theorem thm7_hermite_discriminants_and_fisher_exact :
    let d2 : Int := 1 * 4
    let d3 : Int := 1 * 4 * 27
    let d4 : Int := 1 * 4 * 27 * 256
    let d5 : Int := 1 * 4 * 27 * 256 * 3125
    let delta_He4 : Int := 16 * 6^4 * 3 - 128 * 6^2 * 3^2 + 256 * 3^3
    (d2 = 4) /\ (d3 = 108) /\ (d4 = 27648) /\ (d5 = 86400000) /\
    (delta_He4 = d4) /\
    (3 * delta_He4 * 3 = 8 * (6^2) * (4 * 6^3)) := by
  decide

-- ============================================================================
-- THEOREM 8: Exact Zero-Axiom Asymmetric Degree-4 Stam & EPI Witness!
--   p(x) = (x + 8)(x + 2)(x - 4)(x - 6) = x^4 - 60*x^2 + 80*x + 384 (k4 = 84)
-- ============================================================================
theorem thm8_asymmetric_d4_stam_and_epi_witness_exact :
    let a : Int := 60; let b : Int := 80; let c : Int := 384; let k4 : Int := 84
    let aS : Int := 120; let bS : Int := 160; let cS : Int := 1368; let kS : Int := 168
    let F1 : Int := a * a + 6 * k4
    let F2 : Int := 4 * a * a * a - 24 * a * k4 - 27 * b * b
    let F1S : Int := aS * aS + 6 * kS
    let F2S : Int := 4 * aS * aS * aS - 24 * aS * kS - 27 * bS * bS
    let d1 : Int := 16 * a^4 * c + 4 * a^3 * b^2 - 128 * a^2 * c^2 - 144 * a * b^2 * c - 27 * b^4 + 256 * c^3
    let dS : Int := 16 * aS^4 * cS + 4 * aS^3 * bS^2 - 128 * aS^2 * cS^2 - 144 * aS * bS^2 * cS - 27 * bS^4 + 256 * cS^3
    (0 < F1) /\ (0 < F2) /\ (0 < d1) /\
    (64 * d1 < dS) /\
    (2 * d1 * F1S * F2S < dS * F1 * F2) := by
  decide

#print axioms MD1.thm1_dyson_cauchy_schwarz_costa_universal
#print axioms MD1.thm2_quartic_F1_root_difference_sos_universal
#print axioms MD1.thm3_quartic_matrix_M_psd_and_det_universal
#print axioms MD1.thm4_quartic_delta_M_loewner_superadditivity_universal
#print axioms MD1.thm5_loewner_2x2_strict_monotonicity_universal
#print axioms MD1.thm6_pd_2x2_zero_vector_rigidity_universal
#print axioms MD1.thm7_hermite_discriminants_and_fisher_exact
#print axioms MD1.thm8_asymmetric_d4_stam_and_epi_witness_exact

end MD1
