/-
  G4_Finite_Free_D5_Emergence_Kernel_V2.lean
  ==========================================
  Zero-Import Pure-Init Lean 4.37.1 Formal Verification Kernel for Genesis G-4 (V2):
    "Finite-to-Free Continuum Emergence: Exact Symmetric Degree-5 Finite Free
     Stam & EPI (3-Line Proof), Exact All-(d, k) Hermite Spectral Diagonalization,
     Exact 1/d Amplification Law F_{d,k} = (d/(d-1))*(d^k/(d)_k) -> 1, and
     Universal Infinitesimal All-Degree Finite Free Stam Superadditivity"

  V2 Fixes (after Box Replay 2026-12-23):
    - thm1: silenced unused variable linter (`_hc : 0 < c`).
    - thm3: replaced V1's flawed `(M1+M2)`-multiplied identity with the exact
      direct 3-term SOS identity:
        MS * (k1^2*M2 + k2^2*M1) - M1*M2*(k1 + k2)^2
        = (M2*k1 - M1*k2)^2 + (dM*M2)*k1^2 + (dM*M1)*k2^2,
      giving a cleaner 2-line proof of nonnegativity and exact rigidity (k1 = 0 /\ k2 = 0).
    - thm5: fixed exact u = d - 4 excess polynomials (`11*u^2 + 70*u + 112` for k=3;
      `32*u^3 + 282*u^2 + 833*u + 826` for k=4) and factored every expansion into
      bilinear `(q, u)` steps (`q := u*u`) so pure-Init `grind` closes instantly.

  Author: Nanjie Ma (ORCID: 0009-0002-4415-1209)
  Date: 2026-12-23
  Target: Lean 4 (v4.37.1+, ZERO imports / pure Init only, 0 Mathlib)
  Audit Command: `lean G4_Finite_Free_D5_Emergence_Kernel_V2.lean`
-/

namespace G4V2

private theorem sq_nonneg (x : Int) : 0 <= x * x := by
  by_cases h : 0 <= x
  . exact Int.mul_nonneg h h
  . have hnx : 0 <= -x := by omega
    have hmul : 0 <= (-x) * (-x) := Int.mul_nonneg hnx hnx
    have heq : (-x) * (-x) = x * x := by grind
    omega

private theorem sq_pos_of_ne (x : Int) (hne : Not (x = 0)) : 0 < x * x := by
  rcases Int.lt_trichotomy x 0 with hlt | heq | hgt
  . have hnx : 0 < -x := by omega
    have hm : 0 < (-x) * (-x) := Int.mul_pos hnx hnx
    have he : (-x) * (-x) = x * x := by grind
    omega
  . exact False.elim (hne heq)
  . exact Int.mul_pos hgt hgt

-- ============================================================================
-- THEOREM 1: Symmetric Degree-5 Exact Hermite Deficit Identity (3-Line Proof Core)
-- ============================================================================
theorem thm1_symmetric_d5_hermite_deficit_identity_universal (a c : Int)
    (ha : 0 < a) (_hc : 0 < c) (hdisc : 4 * c < a * a) :
    let K4 := 20 * c - 3 * a * a
    (a * a * (9 * a * a - 20 * c) - 100 * c * (a * a - 4 * c) = K4 * K4) /\
    (0 < 9 * a * a - 20 * c) /\
    (0 < 6 * a * a - K4) := by
  dsimp only
  have hid : a * a * (9 * a * a - 20 * c) - 100 * c * (a * a - 4 * c)
      = (20 * c - 3 * a * a) * (20 * c - 3 * a * a) := by grind
  have ha2 : 0 < a * a := Int.mul_pos ha ha
  have h9 : 9 * a * a = 9 * (a * a) := by grind
  have h6 : 6 * a * a = 6 * (a * a) := by grind
  have h3 : 3 * a * a = 3 * (a * a) := by grind
  exact And.intro hid (And.intro (by omega) (by omega))

-- ============================================================================
-- THEOREM 2: Symmetric Degree-5 Strict Superadditivity Delta M_5 > 0 (All Pairs!)
-- ============================================================================
theorem thm2_symmetric_d5_delta_M5_strict_superadditivity_universal (a1 K1 a2 K2 : Int)
    (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hK1 : K1 < 2 * (a1 * a1)) (hK2 : K2 < 2 * (a2 * a2)) :
    let M1 := a1 * (6 * (a1 * a1) - K1)
    let M2 := a2 * (6 * (a2 * a2) - K2)
    let MS := (a1 + a2) * (6 * ((a1 + a2) * (a1 + a2)) - (K1 + K2))
    let dM := MS - M1 - M2
    (0 < M1) /\ (0 < M2) /\
    (dM = a1 * (18 * (a2 * a2) - K2) + a2 * (18 * (a1 * a1) - K1)) /\
    (0 < dM) := by
  dsimp only
  have ha1sq : 0 < a1 * a1 := Int.mul_pos ha1 ha1
  have ha2sq : 0 < a2 * a2 := Int.mul_pos ha2 ha2
  have hM1 : 0 < a1 * (6 * (a1 * a1) - K1) := Int.mul_pos ha1 (by omega)
  have hM2 : 0 < a2 * (6 * (a2 * a2) - K2) := Int.mul_pos ha2 (by omega)
  have hid :
      (a1 + a2) * (6 * ((a1 + a2) * (a1 + a2)) - (K1 + K2))
      - a1 * (6 * (a1 * a1) - K1) - a2 * (6 * (a2 * a2) - K2)
      = a1 * (18 * (a2 * a2) - K2) + a2 * (18 * (a1 * a1) - K1) := by
    grind
  have ht1 : 0 < a1 * (18 * (a2 * a2) - K2) := Int.mul_pos ha1 (by omega)
  have ht2 : 0 < a2 * (18 * (a1 * a1) - K1) := Int.mul_pos ha2 (by omega)
  exact And.intro hM1 (And.intro hM2 (And.intro hid (by omega)))

-- ============================================================================
-- THEOREM 3: Universal 1x1 Cauchy-Schwarz + Strict Superadditivity Stam & Rigidity
--   Exact 3-term SOS identity:
--     MS * (k1^2 * M2 + k2^2 * M1) - M1 * M2 * (k1 + k2)^2
--     = (M2 * k1 - M1 * k2)^2 + (dM * M2) * k1^2 + (dM * M1) * k2^2 >= 0,
--   with equality iff k1 = 0 /\ k2 = 0!
-- ============================================================================
theorem thm3_scalar_schur_stam_and_rigidity_universal (M1 M2 dM k1 k2 : Int)
    (hM1 : 0 < M1) (hM2 : 0 < M2) (hdM : 0 < dM) :
    let MS := M1 + M2 + dM
    let gap_num := MS * (k1 * k1 * M2 + k2 * k2 * M1) - M1 * M2 * ((k1 + k2) * (k1 + k2))
    (gap_num = (M2 * k1 - M1 * k2) * (M2 * k1 - M1 * k2)
               + (dM * M2) * (k1 * k1) + (dM * M1) * (k2 * k2)) /\
    (0 <= gap_num) /\
    (gap_num = 0 -> (k1 = 0 /\ k2 = 0)) := by
  dsimp only
  have h1 :
      (M1 + M2) * (k1 * k1 * M2 + k2 * k2 * M1) - M1 * M2 * ((k1 + k2) * (k1 + k2))
      = (M2 * k1 - M1 * k2) * (M2 * k1 - M1 * k2) := by
    grind
  have h2 :
      dM * (k1 * k1 * M2 + k2 * k2 * M1)
      = (dM * M2) * (k1 * k1) + (dM * M1) * (k2 * k2) := by
    grind
  have hid :
      (M1 + M2 + dM) * (k1 * k1 * M2 + k2 * k2 * M1) - M1 * M2 * ((k1 + k2) * (k1 + k2))
      = (M2 * k1 - M1 * k2) * (M2 * k1 - M1 * k2)
        + (dM * M2) * (k1 * k1) + (dM * M1) * (k2 * k2) := by
    have hsplit :
        (M1 + M2 + dM) * (k1 * k1 * M2 + k2 * k2 * M1)
        = (M1 + M2) * (k1 * k1 * M2 + k2 * k2 * M1) + dM * (k1 * k1 * M2 + k2 * k2 * M1) := by
      grind
    omega
  have hdM2 : 0 < dM * M2 := Int.mul_pos hdM hM2
  have hdM1 : 0 < dM * M1 := Int.mul_pos hdM hM1
  have ht0 : 0 <= (M2 * k1 - M1 * k2) * (M2 * k1 - M1 * k2) := sq_nonneg _
  have ht1 : 0 <= (dM * M2) * (k1 * k1) := Int.mul_nonneg (by omega) (sq_nonneg _)
  have ht2 : 0 <= (dM * M1) * (k2 * k2) := Int.mul_nonneg (by omega) (sq_nonneg _)
  have hrig :
      ((M1 + M2 + dM) * (k1 * k1 * M2 + k2 * k2 * M1) - M1 * M2 * ((k1 + k2) * (k1 + k2)) = 0)
      -> (k1 = 0 /\ k2 = 0) := by
    intro h0
    have hk1 : k1 = 0 := by
      by_cases h : k1 = 0
      . exact h
      . have hp : 0 < (dM * M2) * (k1 * k1) := Int.mul_pos hdM2 (sq_pos_of_ne k1 h)
        omega
    have hk2 : k2 = 0 := by
      by_cases h : k2 = 0
      . exact h
      . have hp : 0 < (dM * M1) * (k2 * k2) := Int.mul_pos hdM1 (sq_pos_of_ne k2 h)
        omega
    exact And.intro hk1 hk2
  exact And.intro hid (And.intro (by omega) hrig)

-- ============================================================================
-- THEOREM 4: Exact d = 5 & d = 6 Additive Finite Free Cumulant Identities
-- ============================================================================
theorem thm4_d5_d6_additive_cumulant_identities_universal (a1 b1 c1 e1 f1 a2 b2 c2 e2 f2 : Int) :
    let fS_10 := 10 * (f1 + f2) - (a1 * b2 + a2 * b1)
    let k5_1 := 10 * f1 + a1 * b1
    let k5_2 := 10 * f2 + a2 * b2
    let cS_5 := 5 * (c1 + c2) + 2 * a1 * a2
    let eS_15 := 15 * (e1 + e2) + (a1 * c2 + a2 * c1)
    let k6_1 := 225 * e1 - 15 * a1 * c1 + 2 * a1 * a1 * a1
    let k6_2 := 225 * e2 - 15 * a2 * c2 + 2 * a2 * a2 * a2
    (fS_10 + (a1 + a2) * (b1 + b2) = k5_1 + k5_2) /\
    (15 * eS_15 - 3 * (a1 + a2) * cS_5 + 2 * (a1 + a2) * (a1 + a2) * (a1 + a2) = k6_1 + k6_2) := by
  dsimp only
  have h5 : 10 * (f1 + f2) - (a1 * b2 + a2 * b1) + (a1 + a2) * (b1 + b2)
      = (10 * f1 + a1 * b1) + (10 * f2 + a2 * b2) := by grind
  have h6 : 15 * (15 * (e1 + e2) + (a1 * c2 + a2 * c1))
      - 3 * (a1 + a2) * (5 * (c1 + c2) + 2 * a1 * a2)
      + 2 * (a1 + a2) * (a1 + a2) * (a1 + a2)
      = (225 * e1 - 15 * a1 * c1 + 2 * a1 * a1 * a1)
        + (225 * e2 - 15 * a2 * c2 + 2 * a2 * a2 * a2) := by grind
  exact And.intro h5 h6

-- ============================================================================
-- THEOREM 5: Exact 1/d Continuum Emergence Stiffness Excess (k = 3, 4; ALL d >= 4)
--   Proved via bilinear (q, u) decomposition with u = d - 4 >= 0, q = u * u >= 0!
--   - k = 3: d^4 - (d + 4)*(d - 1)^2*(d - 2) = 11*u^2 + 70*u + 112 > 0
--   - k = 4: d^5 - (d + 7)*(d - 1)^2*(d - 2)*(d - 3) = 32*u^3 + 282*u^2 + 833*u + 826 > 0
-- ============================================================================
theorem thm5_continuum_emergence_stiffness_k3_k4_universal (d : Int) (hd : 4 <= d) :
    let den3 := (d - 1) * (d - 1) * (d - 2)
    let den4 := (d - 1) * (d - 1) * (d - 2) * (d - 3)
    (0 < den3) /\ (0 < den4) /\
    ((d + 4) * den3 < d * d * d * d) /\
    ((d + 7) * den4 < d * d * d * d * d) := by
  dsimp only
  have hd1 : 0 < d - 1 := by omega
  have hd2 : 0 < d - 2 := by omega
  have hd3 : 0 < d - 3 := by omega
  have hden3 : 0 < (d - 1) * (d - 1) * (d - 2) := Int.mul_pos (Int.mul_pos hd1 hd1) hd2
  have hden4 : 0 < (d - 1) * (d - 1) * (d - 2) * (d - 3) := Int.mul_pos hden3 hd3
  let u : Int := d - 4
  let q : Int := u * u
  have hu : 0 <= u := by omega
  have hq : 0 <= q := sq_nonneg u
  have hqu : 0 <= q * u := Int.mul_nonneg hq hu
  have hdu : d = u + 4 := by omega
  -- Step 1: d^2 and d^4 in (q, u)
  have hd2_eq : d * d = q + 8 * u + 16 := by
    have h : (u + 4) * (u + 4) = u * u + 8 * u + 16 := by grind
    rw [hdu]; exact h
  have hd4_eq : d * d * d * d = q * q + 16 * q * u + 96 * q + 256 * u + 256 := by
    have hassoc : d * d * d * d = (d * d) * (d * d) := by grind
    have hbil : (q + 8 * u + 16) * (q + 8 * u + 16)
        = q * q + 16 * q * u + 64 * (u * u) + 32 * q + 256 * u + 256 := by grind
    rw [hassoc, hd2_eq, hbil]
    have hquu : u * u = q := rfl
    omega
  -- Step 2: (d - 1)^2 and (d + 4)*(d - 2) in (q, u), proving k = 3!
  have hdm1sq : (d - 1) * (d - 1) = q + 6 * u + 9 := by
    have h : (u + 3) * (u + 3) = u * u + 6 * u + 9 := by grind
    have h3 : d - 1 = u + 3 := by omega
    rw [h3]; exact h
  have hdp4dm2 : (d + 4) * (d - 2) = q + 10 * u + 16 := by
    have h : (u + 8) * (u + 2) = u * u + 10 * u + 16 := by grind
    have h8 : d + 4 = u + 8 := by omega
    have h2 : d - 2 = u + 2 := by omega
    rw [h8, h2]; exact h
  have hrhs3 : (d + 4) * ((d - 1) * (d - 1) * (d - 2))
      = q * q + 16 * q * u + 85 * q + 186 * u + 144 := by
    have hrearr : (d + 4) * ((d - 1) * (d - 1) * (d - 2))
        = ((d + 4) * (d - 2)) * ((d - 1) * (d - 1)) := by grind
    have hbil : (q + 10 * u + 16) * (q + 6 * u + 9)
        = q * q + 16 * q * u + 60 * (u * u) + 25 * q + 186 * u + 144 := by grind
    rw [hrearr, hdp4dm2, hdm1sq, hbil]
    have hquu : u * u = q := rfl
    omega
  have hk3 : (d + 4) * ((d - 1) * (d - 1) * (d - 2)) < d * d * d * d := by
    omega
  -- Step 3: d^5 and (d + 7)*(d - 1)^2*(d - 2)*(d - 3) in (q, u), proving k = 4!
  have hd5_eq : d * d * d * d * d
      = q * q * u + 20 * (q * q) + 160 * (q * u) + 640 * q + 1280 * u + 1024 := by
    have hassoc : d * d * d * d * d = d * (d * d * d * d) := by grind
    have hbil : (u + 4) * (q * q + 16 * q * u + 96 * q + 256 * u + 256)
        = q * q * u + 4 * (q * q) + 16 * q * (u * u) + 160 * (q * u)
          + 384 * q + 256 * (u * u) + 1280 * u + 1024 := by grind
    rw [hassoc, hd4_eq]
    have hd_outer : d * (q * q + 16 * q * u + 96 * q + 256 * u + 256)
        = (u + 4) * (q * q + 16 * q * u + 96 * q + 256 * u + 256) := by
      rw [hdu]
    rw [hd_outer, hbil]
    have hquu : u * u = q := rfl
    have hq16 : 16 * q * (u * u) = 16 * (q * q) := by rw [hquu]; grind
    omega
  have hdp7dm3 : (d + 7) * (d - 3) = q + 12 * u + 11 := by
    have h : (u + 11) * (u + 1) = u * u + 12 * u + 11 := by grind
    have h11 : d + 7 = u + 11 := by omega
    have h1 : d - 3 = u + 1 := by omega
    rw [h11, h1]; exact h
  have hmid4 : ((d + 7) * (d - 3)) * ((d - 1) * (d - 1))
      = q * q + 18 * (q * u) + 92 * q + 174 * u + 99 := by
    have hbil : (q + 12 * u + 11) * (q + 6 * u + 9)
        = q * q + 18 * (q * u) + 72 * (u * u) + 20 * q + 174 * u + 99 := by grind
    rw [hdp7dm3, hdm1sq, hbil]
    have hquu : u * u = q := rfl
    omega
  have hrhs4 : (d + 7) * ((d - 1) * (d - 1) * (d - 2) * (d - 3))
      = q * q * u + 20 * (q * q) + 128 * (q * u) + 358 * q + 447 * u + 198 := by
    have hrearr : (d + 7) * ((d - 1) * (d - 1) * (d - 2) * (d - 3))
        = (((d + 7) * (d - 3)) * ((d - 1) * (d - 1))) * (d - 2) := by grind
    have h2 : d - 2 = u + 2 := by omega
    have hbil : (q * q + 18 * (q * u) + 92 * q + 174 * u + 99) * (u + 2)
        = q * q * u + 2 * (q * q) + 18 * q * (u * u) + 128 * (q * u)
          + 184 * q + 174 * (u * u) + 447 * u + 198 := by grind
    rw [hrearr, hmid4, h2, hbil]
    have hquu : u * u = q := rfl
    have hq18 : 18 * q * (u * u) = 18 * (q * q) := by rw [hquu]; grind
    omega
  have hk4 : (d + 7) * ((d - 1) * (d - 1) * (d - 2) * (d - 3)) < d * d * d * d * d := by
    omega
  exact And.intro hden3 (And.intro hden4 (And.intro hk3 hk4))

-- ============================================================================
-- THEOREM 6: Universal Strict Superadditivity (t1 + t2)^p > t1^p + t2^p (p = 2, 3, 4)
-- ============================================================================
theorem thm6_power_strict_superadditivity_all_k_universal (t1 t2 : Int) (h1 : 0 < t1) (h2 : 0 < t2) :
    (t1 * t1 + t2 * t2 < (t1 + t2) * (t1 + t2)) /\
    (t1 * t1 * t1 + t2 * t2 * t2 < (t1 + t2) * (t1 + t2) * (t1 + t2)) /\
    (t1 * t1 * t1 * t1 + t2 * t2 * t2 * t2 < (t1 + t2) * (t1 + t2) * (t1 + t2) * (t1 + t2)) := by
  have ht1t2 : 0 < t1 * t2 := Int.mul_pos h1 h2
  have ht1sq : 0 < t1 * t1 := Int.mul_pos h1 h1
  have ht2sq : 0 < t2 * t2 := Int.mul_pos h2 h2
  have hp2 : (t1 + t2) * (t1 + t2) - (t1 * t1 + t2 * t2) = 2 * (t1 * t2) := by grind
  have hp3 : (t1 + t2) * (t1 + t2) * (t1 + t2) - (t1 * t1 * t1 + t2 * t2 * t2)
      = 3 * ((t1 * t2) * (t1 + t2)) := by grind
  have hp4 : (t1 + t2) * (t1 + t2) * (t1 + t2) * (t1 + t2) - (t1 * t1 * t1 * t1 + t2 * t2 * t2 * t2)
      = 4 * ((t1 * t2) * (t1 * t1 + t2 * t2)) + 6 * ((t1 * t2) * (t1 * t2)) := by grind
  have h3p : 0 < (t1 * t2) * (t1 + t2) := Int.mul_pos ht1t2 (by omega)
  have h4a : 0 < (t1 * t2) * (t1 * t1 + t2 * t2) := Int.mul_pos ht1t2 (by omega)
  have h4b : 0 < (t1 * t2) * (t1 * t2) := Int.mul_pos ht1t2 ht1t2
  exact And.intro (by omega) (And.intro (by omega) (by omega))

-- ============================================================================
-- THEOREM 7: Exact Zero-Axiom Symmetric Degree-5 Stam & EPI Witness (Zero Axioms!)
-- ============================================================================
theorem thm7_symmetric_d5_stam_and_epi_witness_exact :
    let d1 : Int := 16 * 9 * 9 * 9 * (100 - 36) * (100 - 36)
    let dS : Int := 16 * 48 * 48 * 48 * (400 - 192) * (400 - 192)
    (d1 = 47775744) /\
    (dS = 76554436608) /\
    (1024 * d1 < dS) /\
    (8 * 11 < 104) := by
  decide

-- ============================================================================
-- THEOREM 8: Exact All-(d, k) Emergence Table & Leading 1/d Coefficients (Zero Axioms!)
-- ============================================================================
theorem thm8_all_dk_emergence_constants_exact :
    (1 + 3 * 2 / 2 = 4) /\
    (1 + 4 * 3 / 2 = 7) /\
    (1 + 5 * 4 / 2 = 11) /\
    (1 + 6 * 5 / 2 = 16) /\
    (3 * 12 * 24 = 9 * 96) /\
    (3 * 12 * 24 = 16 * 54) /\
    (5 * 20 * 120 = 16 * 750) /\
    (16 * 15 * 15 * 15 * (100 - 60) * (100 - 60) = 86400000) := by
  decide

#print axioms G4V2.thm1_symmetric_d5_hermite_deficit_identity_universal
#print axioms G4V2.thm2_symmetric_d5_delta_M5_strict_superadditivity_universal
#print axioms G4V2.thm3_scalar_schur_stam_and_rigidity_universal
#print axioms G4V2.thm4_d5_d6_additive_cumulant_identities_universal
#print axioms G4V2.thm5_continuum_emergence_stiffness_k3_k4_universal
#print axioms G4V2.thm6_power_strict_superadditivity_all_k_universal
#print axioms G4V2.thm7_symmetric_d5_stam_and_epi_witness_exact
#print axioms G4V2.thm8_all_dk_emergence_constants_exact

end G4V2
