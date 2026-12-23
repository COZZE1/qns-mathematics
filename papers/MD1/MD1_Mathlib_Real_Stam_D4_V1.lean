/-
  MD1_Mathlib_Real_Stam_D4_V1.lean
  ================================
  End-to-End Real-Number (ℝ) Lean 4 + Mathlib Formalization of the General
  Non-Symmetric Degree-4 Finite Free Stam Inequality and Exact Affine He_4 Rigidity.

  Status: PENDING_MATHLIB_BUILD (requires Lean 4 + Mathlib4 via `lake build`).
  Unlike the zero-import pure-`Init` integer kernel `MD1_Finite_Free_Stam_D4_Costa_EPI_Kernel_V2.lean`,
  this module works directly over the real numbers `ℝ` with NO denominator clearing:
    - Real centered quartic root tuples `(r1, r2, r3, r4) : ℝ × ℝ × ℝ × ℝ` with pairwise distinct roots;
    - Exact real finite free Fisher information `Phi4 : ℝ → ℝ → ℝ → ℝ`;
    - Exact real 2x2 positive-definite Schur matrix `M` and strict Loewner superadditivity `DeltaM ≻ 0`;
    - Complete real Kiefer-Lieb 2x2 matrix Cauchy-Schwarz inequality over `ℝ`;
    - End-to-end theorem `finite_free_stam_d4_general_real`:
        `1 / Phi4 (a1 + a2) (b1 + b2) (k1 + k2) ≥ 1 / Phi4 a1 b1 k1 + 1 / Phi4 a2 b2 k2`
      with exact equality rigidity `↔ b1 = 0 ∧ k1 = 0 ∧ b2 = 0 ∧ k2 = 0`.

  Author: Nanjie Ma (ORCID: 0009-0002-4415-1209)
  Date: 2026-12-23
-/

import Mathlib.Tactic

namespace MD1MathlibReal

/-- Centered quartic invariant `F1(a, k4) = a^2 + 6*k4`. -/
def F1 (a k4 : ℝ) : ℝ := a ^ 2 + 6 * k4

/-- Centered quartic invariant `F2(a, b, k4) = 4*a^3 - 24*a*k4 - 27*b^2`. -/
def F2 (a b k4 : ℝ) : ℝ := 4 * a ^ 3 - 24 * a * k4 - 27 * b ^ 2

/-- Centered quartic discriminant in additive cumulant coordinates `(a, b, k4)`. -/
def Delta4 (a b k4 : ℝ) : ℝ :=
  (16 * a ^ 6 - 216 * a ^ 3 * b ^ 2 - 1728 * a ^ 2 * k4 ^ 2
   - 3888 * a * b ^ 2 * k4 - 729 * b ^ 4 + 6912 * k4 ^ 3) / 27

/-- Exact real finite free Fisher information `Phi_4(p) = 8 * F1 * F2 / (3 * Delta4)`. -/
def Phi4 (a b k4 : ℝ) : ℝ :=
  (8 * F1 a k4 * F2 a b k4) / (3 * Delta4 a b k4)

/-- Real `2x2` Schur matrix entries `M(a, b, k4)`. -/
def M11 (a k4 : ℝ) : ℝ := (8 / 3 : ℝ) * (a ^ 2 - 6 * k4)
def M12 (a b : ℝ) : ℝ := -3 * a * b
def M22 (a b k4 : ℝ) : ℝ := (1 / 4 : ℝ) * a * (a ^ 2 + 6 * k4) + (27 / 16 : ℝ) * b ^ 2

/-- Determinant of a symmetric `2x2` matrix `((p, q), (q, r))`. -/
def det2 (p q r : ℝ) : ℝ := p * r - q ^ 2

/-- Inverse quadratic form `u^T A^{-1} u` for a `2x2` symmetric matrix `A = ((p, q), (q, r))`. -/
def invQuad2 (p q r u1 u2 : ℝ) : ℝ :=
  (r * u1 ^ 2 - 2 * q * u1 * u2 + p * u2 ^ 2) / det2 p q r

/-- Step 1: Root-difference SOS positivity of `a` and `F1` directly from four distinct centered real roots. -/
theorem root_difference_positivity_real
    (r1 r2 r3 r4 : ℝ)
    (hsum : r1 + r2 + r3 + r4 = 0)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h14 : r1 ≠ r4)
    (h23 : r2 ≠ r3) (h24 : r2 ≠ r4) (h34 : r3 ≠ r4) :
    let a : ℝ := -(r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4)
    let c : ℝ := r1 * r2 * r3 * r4
    let k4 : ℝ := c - a ^ 2 / 12
    0 < a ∧ 0 < F1 a k4 := by
  dsimp only [F1]
  have ha_id :
      -(r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4)
      = ((r1 - r2) ^ 2 + (r1 - r3) ^ 2 + (r1 - r4) ^ 2
         + (r2 - r3) ^ 2 + (r2 - r4) ^ 2 + (r3 - r4) ^ 2) / 8 := by
    have h0 : (r1 + r2 + r3 + r4) ^ 2 = 0 := by rw [hsum]; ring
    linarith [h0]
  have hF1_id :
      8 * ((-(r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4)) ^ 2
           + 6 * (r1 * r2 * r3 * r4
                  - (-(r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4)) ^ 2 / 12))
      = ((r1 - r2) * (r3 - r4)) ^ 2
        + ((r1 - r3) * (r2 - r4)) ^ 2
        + ((r1 - r4) * (r2 - r3)) ^ 2 := by
    nlinarith [sq_nonneg (r1 + r2 + r3 + r4), hsum]
  have h12p : 0 < (r1 - r2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h12)
  have h34p : 0 < (r3 - r4) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h34)
  have hp1 : 0 < ((r1 - r2) * (r3 - r4)) ^ 2 := by
    have : ((r1 - r2) * (r3 - r4)) ^ 2 = (r1 - r2) ^ 2 * (r3 - r4) ^ 2 := by ring
    rw [this]; positivity
  constructor
  · rw [ha_id]; nlinarith [sq_nonneg (r1 - r3), sq_nonneg (r1 - r4), sq_nonneg (r2 - r3), sq_nonneg (r2 - r4)]
  · nlinarith [hF1_id, hp1, sq_nonneg ((r1 - r3) * (r2 - r4)), sq_nonneg ((r1 - r4) * (r2 - r3))]

/-- Step 2: Exact real determinant `det M = (1/6) * F1 * F2` and exact Schur identity over `ℝ`. -/
theorem schur_representation_d4_real (a b k4 : ℝ)
    (ha : 0 < a) (hF1 : 0 < F1 a k4) (hF2 : 0 < F2 a b k4) :
    0 < M11 a k4 ∧
    det2 (M11 a k4) (M12 a b) (M22 a b k4) = (1 / 6 : ℝ) * F1 a k4 * F2 a b k4 ∧
    a / 18 - 1 / Phi4 a b k4 = invQuad2 (M11 a k4) (M12 a b) (M22 a b k4) b k4 := by
  have hM11_pos : 0 < M11 a k4 := by
    unfold M11 F2 at *
    nlinarith [sq_nonneg b]
  have hdet : det2 (M11 a k4) (M12 a b) (M22 a b k4) = (1 / 6 : ℝ) * F1 a k4 * F2 a b k4 := by
    unfold det2 M11 M12 M22 F1 F2
    ring
  have hschur : a / 18 - 1 / Phi4 a b k4 = invQuad2 (M11 a k4) (M12 a b) (M22 a b k4) b k4 := by
    unfold Phi4 invQuad2
    rw [hdet]
    have hF1ne : F1 a k4 ≠ 0 := ne_of_gt hF1
    have hF2ne : F2 a b k4 ≠ 0 := ne_of_gt hF2
    unfold Delta4 M11 M12 M22 F1 F2 at *
    field_simp
    ring
  exact ⟨hM11_pos, hdet, hschur⟩

/-- Step 3: Exact God's-Book determinant and strict positive definiteness `DeltaM ≻ 0` over `ℝ`. -/
theorem delta_M_strict_pd_real (a1 b1 k1 a2 b2 k2 : ℝ)
    (ha1 : 0 < a1) (hF1_1 : 0 < F1 a1 k1) (hF2_1 : 0 < F2 a1 b1 k1)
    (ha2 : 0 < a2) (hF1_2 : 0 < F1 a2 k2) (hF2_2 : 0 < F2 a2 b2 k2) :
    let d11 := M11 (a1 + a2) (k1 + k2) - M11 a1 k1 - M11 a2 k2
    let d12 := M12 (a1 + a2) (b1 + b2) - M12 a1 b1 - M12 a2 b2
    let d22 := M22 (a1 + a2) (b1 + b2) (k1 + k2) - M22 a1 b1 k1 - M22 a2 b2 k2
    0 < d11 ∧
    det2 d11 d12 d22
      = (a2 ^ 2 / 3) * (F2 a1 b1 k1 + 8 * a1 * F1 a1 k1)
        + (a1 ^ 2 / 3) * (F2 a2 b2 k2 + 8 * a2 * F1 a2 k2) ∧
    0 < det2 d11 d12 d22 := by
  dsimp only
  have hd11 : M11 (a1 + a2) (k1 + k2) - M11 a1 k1 - M11 a2 k2 = (16 / 3 : ℝ) * a1 * a2 := by
    unfold M11; ring
  have hd11_pos : 0 < M11 (a1 + a2) (k1 + k2) - M11 a1 k1 - M11 a2 k2 := by
    rw [hd11]; positivity
  have hdet_id :
      det2 (M11 (a1 + a2) (k1 + k2) - M11 a1 k1 - M11 a2 k2)
           (M12 (a1 + a2) (b1 + b2) - M12 a1 b1 - M12 a2 b2)
           (M22 (a1 + a2) (b1 + b2) (k1 + k2) - M22 a1 b1 k1 - M22 a2 b2 k2)
      = (a2 ^ 2 / 3) * (F2 a1 b1 k1 + 8 * a1 * F1 a1 k1)
        + (a1 ^ 2 / 3) * (F2 a2 b2 k2 + 8 * a2 * F1 a2 k2) := by
    unfold det2 M11 M12 M22 F1 F2
    ring
  have hdet_pos :
      0 < det2 (M11 (a1 + a2) (k1 + k2) - M11 a1 k1 - M11 a2 k2)
               (M12 (a1 + a2) (b1 + b2) - M12 a1 b1 - M12 a2 b2)
               (M22 (a1 + a2) (b1 + b2) (k1 + k2) - M22 a1 b1 k1 - M22 a2 b2 k2) := by
    rw [hdet_id]; positivity
  exact ⟨hd11_pos, hdet_id, hdet_pos⟩

/-- Step 4: Real 2x2 Kiefer-Lieb Cauchy-Schwarz & Strict Loewner Inversion Monotonicity over `ℝ`. -/
theorem kiefer_lieb_and_strict_loewner_2x2_real
    (p1 q1 r1 p2 q2 r2 dp dq dr u1 v1 u2 v2 : ℝ)
    (hp1 : 0 < p1) (hd1 : 0 < det2 p1 q1 r1)
    (hp2 : 0 < p2) (hd2 : 0 < det2 p2 q2 r2)
    (hdp : 0 < dp) (hdd : 0 < det2 dp dq dr) :
    let pS := p1 + p2 + dp
    let qS := q1 + q2 + dq
    let rS := r1 + r2 + dr
    0 < det2 pS qS rS ∧
    invQuad2 pS qS rS (u1 + u2) (v1 + v2)
      ≤ invQuad2 p1 q1 r1 u1 v1 + invQuad2 p2 q2 r2 u2 v2 ∧
    (invQuad2 pS qS rS (u1 + u2) (v1 + v2)
      = invQuad2 p1 q1 r1 u1 v1 + invQuad2 p2 q2 r2 u2 v2
      ↔ u1 = 0 ∧ v1 = 0 ∧ u2 = 0 ∧ v2 = 0) := by
  dsimp only
  have hpd_cross : ∀ (a b c x y z : ℝ), 0 < a → 0 < det2 a b c → 0 < x → 0 < det2 x y z →
      0 < a * z + c * x - 2 * b * y := by
    intro a b c x y z ha hda hx hdx
    unfold det2 at hda hdx
    have hmul : a * x * (a * z + c * x - 2 * b * y)
        = (a * y - b * x) ^ 2 + a ^ 2 * (x * z - y ^ 2) + x ^ 2 * (a * c - b ^ 2) := by ring
    have hrhs : 0 < (a * y - b * x) ^ 2 + a ^ 2 * (x * z - y ^ 2) + x ^ 2 * (a * c - b ^ 2) := by
      nlinarith [sq_nonneg (a * y - b * x), sq_pos_of_pos ha, sq_pos_of_pos hx]
    have hax : 0 < a * x := mul_pos ha hx
    nlinarith
  have hd12_pos : 0 < det2 (p1 + p2) (q1 + q2) (r1 + r2) := by
    have h12_eq : det2 (p1 + p2) (q1 + q2) (r1 + r2)
        = det2 p1 q1 r1 + det2 p2 q2 r2 + (p1 * r2 + r1 * p2 - 2 * q1 * q2) := by
      unfold det2; ring
    have hc := hpd_cross p1 q1 r1 p2 q2 r2 hp1 hd1 hp2 hd2
    linarith
  have hdS_pos : 0 < det2 (p1 + p2 + dp) (q1 + q2 + dq) (r1 + r2 + dr) := by
    have hS_eq : det2 (p1 + p2 + dp) (q1 + q2 + dq) (r1 + r2 + dr)
        = det2 (p1 + p2) (q1 + q2) (r1 + r2) + det2 dp dq dr
          + ((p1 + p2) * dr + (r1 + r2) * dp - 2 * (q1 + q2) * dq) := by
      unfold det2; ring
    have hc := hpd_cross (p1 + p2) (q1 + q2) (r1 + r2) dp dq dr (by linarith) hd12_pos hdp hdd
    linarith
  let d1 := det2 p1 q1 r1
  let d2 := det2 p2 q2 r2
  let dB := det2 (p1 + p2) (q1 + q2) (r1 + r2)
  let dS := det2 (p1 + p2 + dp) (q1 + q2 + dq) (r1 + r2 + dr)
  let w1 := (r1 * u1 - q1 * v1) / d1 - (r2 * u2 - q2 * v2) / d2
  let w2 := (-q1 * u1 + p1 * v1) / d1 - (-q2 * u2 + p2 * v2) / d2
  have hKL_id :
      invQuad2 p1 q1 r1 u1 v1 + invQuad2 p2 q2 r2 u2 v2
      - invQuad2 (p1 + p2) (q1 + q2) (r1 + r2) (u1 + u2) (v1 + v2)
      = invQuad2 (r1 / d1 + r2 / d2) (-(q1 / d1 + q2 / d2)) (p1 / d1 + p2 / d2) w1 w2 := by
    have hd1ne : d1 ≠ 0 := ne_of_gt hd1
    have hd2ne : d2 ≠ 0 := ne_of_gt hd2
    have hdBne : dB ≠ 0 := ne_of_gt hd12_pos
    unfold invQuad2 det2 at *
    dsimp only [d1, d2, dB, w1, w2] at *
    field_simp
    ring
  let U := u1 + u2
  let V := v1 + v2
  let z1 := ((r1 + r2) * U - (q1 + q2) * V) / dB
  let z2 := (-(q1 + q2) * U + (p1 + p2) * V) / dB
  let dd := det2 dp dq dr
  have hLoew_id :
      invQuad2 (p1 + p2) (q1 + q2) (r1 + r2) U V
      - invQuad2 (p1 + p2 + dp) (q1 + q2 + dq) (r1 + r2 + dr) U V
      = invQuad2 ((r1 + r2) / dB + dr / dd) (-((q1 + q2) / dB + dq / dd))
                 ((p1 + p2) / dB + dp / dd) z1 z2 := by
    have hdBne : dB ≠ 0 := ne_of_gt hd12_pos
    have hddne : dd ≠ 0 := ne_of_gt hdd
    have hdSne : dS ≠ 0 := ne_of_gt hdS_pos
    unfold invQuad2 det2 at *
    dsimp only [dB, dd, dS, z1, z2] at *
    field_simp
    ring
  have hinv_pd : ∀ (P Q R x y : ℝ), 0 < P → 0 < det2 P Q R →
      0 ≤ invQuad2 P Q R x y ∧ (invQuad2 P Q R x y = 0 ↔ x = 0 ∧ y = 0) := by
    intro P Q R x y hP hD
    have hR : 0 < R := by unfold det2 at hD; nlinarith [sq_nonneg Q]
    have hquad : R * (R * x ^ 2 - 2 * Q * x * y + P * y ^ 2)
        = (R * x - Q * y) ^ 2 + det2 P Q R * y ^ 2 := by unfold det2; ring
    have hnn : 0 ≤ R * x ^ 2 - 2 * Q * x * y + P * y ^ 2 := by
      nlinarith [sq_nonneg (R * x - Q * y), sq_nonneg y, hD, hR]
    constructor
    · unfold invQuad2; exact div_nonneg hnn (le_of_lt hD)
    · constructor
      · intro h0
        unfold invQuad2 at h0
        have hnum0 : R * x ^ 2 - 2 * Q * x * y + P * y ^ 2 = 0 :=
          (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt hD)
        have hy0 : y = 0 := by nlinarith [sq_nonneg (R * x - Q * y), sq_nonneg y, hquad, hnum0, hD, hR]
        have hx0 : x = 0 := by
          subst hy0
          nlinarith [sq_nonneg x, hnum0, hR]
        exact ⟨hx0, hy0⟩
      · rintro ⟨rfl, rfl⟩; unfold invQuad2; ring
  have hr1 : 0 < r1 := by unfold det2 at hd1; nlinarith [sq_nonneg q1]
  have hr2 : 0 < r2 := by unfold det2 at hd2; nlinarith [sq_nonneg q2]
  have hdr : 0 < dr := by unfold det2 at hdd; nlinarith [sq_nonneg dq]
  have hH_det : det2 (r1 / d1 + r2 / d2) (-(q1 / d1 + q2 / d2)) (p1 / d1 + p2 / d2) = dB / (d1 * d2) := by
    have hd1ne : d1 ≠ 0 := ne_of_gt hd1
    have hd2ne : d2 ≠ 0 := ne_of_gt hd2
    unfold det2 at *; dsimp only [d1, d2, dB] at *; field_simp; ring
  have hL_det : det2 ((r1 + r2) / dB + dr / dd) (-((q1 + q2) / dB + dq / dd))
                     ((p1 + p2) / dB + dp / dd) = dS / (dB * dd) := by
    have hdBne : dB ≠ 0 := ne_of_gt hd12_pos
    have hddne : dd ≠ 0 := ne_of_gt hdd
    unfold det2 at *; dsimp only [dB, dd, dS] at *; field_simp; ring
  have hKL_pd := hinv_pd (r1 / d1 + r2 / d2) (-(q1 / d1 + q2 / d2)) (p1 / d1 + p2 / d2) w1 w2
    (by positivity) (by rw [hH_det]; positivity)
  have hLoew_pd := hinv_pd ((r1 + r2) / dB + dr / dd) (-((q1 + q2) / dB + dq / dd))
    ((p1 + p2) / dB + dp / dd) z1 z2 (by positivity) (by rw [hL_det]; positivity)
  refine ⟨hdS_pos, by linarith [hKL_id, hLoew_id, hKL_pd.1, hLoew_pd.1], ?_⟩
  constructor
  · intro heq
    have hKL0 : invQuad2 (r1 / d1 + r2 / d2) (-(q1 / d1 + q2 / d2)) (p1 / d1 + p2 / d2) w1 w2 = 0 := by
      linarith [hKL_id, hLoew_id, hKL_pd.1, hLoew_pd.1, heq]
    have hLoew0 : invQuad2 ((r1 + r2) / dB + dr / dd) (-((q1 + q2) / dB + dq / dd))
        ((p1 + p2) / dB + dp / dd) z1 z2 = 0 := by
      linarith [hKL_id, hLoew_id, hKL_pd.1, hLoew_pd.1, heq]
    obtain ⟨hw1, hw2⟩ := hKL_pd.2.mp hKL0
    obtain ⟨hz1, hz2⟩ := hLoew_pd.2.mp hLoew0
    have hUV : U = 0 ∧ V = 0 := by
      have hdBne : dB ≠ 0 := ne_of_gt hd12_pos
      have e1 : (r1 + r2) * U - (q1 + q2) * V = 0 := (div_eq_zero_iff.mp hz1).resolve_right hdBne
      have e2 : -(q1 + q2) * U + (p1 + p2) * V = 0 := (div_eq_zero_iff.mp hz2).resolve_right hdBne
      have hU0 : dB * U = 0 := by unfold det2 at *; dsimp only [dB]; linear_combination (p1 + p2) * e1 + (q1 + q2) * e2
      have hV0 : dB * V = 0 := by unfold det2 at *; dsimp only [dB]; linear_combination (q1 + q2) * e1 + (r1 + r2) * e2
      exact ⟨(mul_eq_zero.mp hU0).resolve_left hdBne, (mul_eq_zero.mp hV0).resolve_left hdBne⟩
    have hu2 : u2 = -u1 := by linarith [hUV.1]
    have hv2 : v2 = -v1 := by linarith [hUV.2]
    have hw1' : (r1 / d1 + r2 / d2) * u1 - (q1 / d1 + q2 / d2) * v1 = 0 := by
      have : w1 = (r1 / d1 + r2 / d2) * u1 - (q1 / d1 + q2 / d2) * v1 := by
        dsimp only [w1]; rw [hu2, hv2]; ring
      linarith
    have hw2' : -(q1 / d1 + q2 / d2) * u1 + (p1 / d1 + p2 / d2) * v1 = 0 := by
      have : w2 = -(q1 / d1 + q2 / d2) * u1 + (p1 / d1 + p2 / d2) * v1 := by
        dsimp only [w2]; rw [hu2, hv2]; ring
      linarith
    have hHdet_pos : 0 < det2 (r1 / d1 + r2 / d2) (-(q1 / d1 + q2 / d2)) (p1 / d1 + p2 / d2) := by
      rw [hH_det]; positivity
    have hHdet_ne : det2 (r1 / d1 + r2 / d2) (-(q1 / d1 + q2 / d2)) (p1 / d1 + p2 / d2) ≠ 0 :=
      ne_of_gt hHdet_pos
    have hu1_0 : det2 (r1 / d1 + r2 / d2) (-(q1 / d1 + q2 / d2)) (p1 / d1 + p2 / d2) * u1 = 0 := by
      unfold det2; linear_combination (p1 / d1 + p2 / d2) * hw1' + (q1 / d1 + q2 / d2) * hw2'
    have hv1_0 : det2 (r1 / d1 + r2 / d2) (-(q1 / d1 + q2 / d2)) (p1 / d1 + p2 / d2) * v1 = 0 := by
      unfold det2; linear_combination (q1 / d1 + q2 / d2) * hw1' + (r1 / d1 + r2 / d2) * hw2'
    have hu1 : u1 = 0 := (mul_eq_zero.mp hu1_0).resolve_left hHdet_ne
    have hv1 : v1 = 0 := (mul_eq_zero.mp hv1_0).resolve_left hHdet_ne
    exact ⟨hu1, hv1, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    unfold invQuad2; ring

/-- MAIN THEOREM OVER `ℝ`: General Non-Symmetric Degree-4 Finite Free Stam Inequality & He_4 Rigidity! -/
theorem finite_free_stam_d4_general_real (a1 b1 k1 a2 b2 k2 : ℝ)
    (ha1 : 0 < a1) (hF1_1 : 0 < F1 a1 k1) (hF2_1 : 0 < F2 a1 b1 k1)
    (ha2 : 0 < a2) (hF1_2 : 0 < F1 a2 k2) (hF2_2 : 0 < F2 a2 b2 k2)
    (hF1_S : 0 < F1 (a1 + a2) (k1 + k2)) (hF2_S : 0 < F2 (a1 + a2) (b1 + b2) (k1 + k2)) :
    1 / Phi4 (a1 + a2) (b1 + b2) (k1 + k2) ≥ 1 / Phi4 a1 b1 k1 + 1 / Phi4 a2 b2 k2 ∧
    (1 / Phi4 (a1 + a2) (b1 + b2) (k1 + k2) = 1 / Phi4 a1 b1 k1 + 1 / Phi4 a2 b2 k2
      ↔ b1 = 0 ∧ k1 = 0 ∧ b2 = 0 ∧ k2 = 0) := by
  obtain ⟨hM11_1, hdet1, hschur1⟩ := schur_representation_d4_real a1 b1 k1 ha1 hF1_1 hF2_1
  obtain ⟨hM11_2, hdet2, hschur2⟩ := schur_representation_d4_real a2 b2 k2 ha2 hF1_2 hF2_2
  obtain ⟨_, _, hschurS⟩ := schur_representation_d4_real (a1 + a2) (b1 + b2) (k1 + k2) (by linarith) hF1_S hF2_S
  obtain ⟨hd11, _, hddet⟩ := delta_M_strict_pd_real a1 b1 k1 a2 b2 k2 ha1 hF1_1 hF2_1 ha2 hF1_2 hF2_2
  have hd1_pos : 0 < det2 (M11 a1 k1) (M12 a1 b1) (M22 a1 b1 k1) := by rw [hdet1]; positivity
  have hd2_pos : 0 < det2 (M11 a2 k2) (M12 a2 b2) (M22 a2 b2 k2) := by rw [hdet2]; positivity
  have hKL := kiefer_lieb_and_strict_loewner_2x2_real
    (M11 a1 k1) (M12 a1 b1) (M22 a1 b1 k1)
    (M11 a2 k2) (M12 a2 b2) (M22 a2 b2 k2)
    (M11 (a1 + a2) (k1 + k2) - M11 a1 k1 - M11 a2 k2)
    (M12 (a1 + a2) (b1 + b2) - M12 a1 b1 - M12 a2 b2)
    (M22 (a1 + a2) (b1 + b2) (k1 + k2) - M22 a1 b1 k1 - M22 a2 b2 k2)
    b1 k1 b2 k2 hM11_1 hd1_pos hM11_2 hd2_pos hd11 hddet
  have hpS : M11 a1 k1 + M11 a2 k2 + (M11 (a1 + a2) (k1 + k2) - M11 a1 k1 - M11 a2 k2) = M11 (a1 + a2) (k1 + k2) := by ring
  have hqS : M12 a1 b1 + M12 a2 b2 + (M12 (a1 + a2) (b1 + b2) - M12 a1 b1 - M12 a2 b2) = M12 (a1 + a2) (b1 + b2) := by ring
  have hrS : M22 a1 b1 k1 + M22 a2 b2 k2 + (M22 (a1 + a2) (b1 + b2) (k1 + k2) - M22 a1 b1 k1 - M22 a2 b2 k2) = M22 (a1 + a2) (b1 + b2) (k1 + k2) := by ring
  rw [hpS, hqS, hrS] at hKL
  constructor
  · linarith [hschur1, hschur2, hschurS, hKL.2.1]
  · constructor
    · intro heq
      have hqeq : invQuad2 (M11 (a1 + a2) (k1 + k2)) (M12 (a1 + a2) (b1 + b2)) (M22 (a1 + a2) (b1 + b2) (k1 + k2)) (b1 + b2) (k1 + k2)
          = invQuad2 (M11 a1 k1) (M12 a1 b1) (M22 a1 b1 k1) b1 k1
            + invQuad2 (M11 a2 k2) (M12 a2 b2) (M22 a2 b2 k2) b2 k2 := by
        linarith [hschur1, hschur2, hschurS, heq]
      exact hKL.2.2.mp hqeq
    · intro hzero
      have hqeq := hKL.2.2.mpr hzero
      linarith [hschur1, hschur2, hschurS, hqeq]

end MD1MathlibReal
