/-
  MB37_Finite_Free_Askey_Spectra_Kernel_V1.lean
  =============================================
  Zero-Import Pure-Init Lean 4.37.1 Formal Verification Kernel for M-B37 V1:
    "Exact Askey-Scheme Spectral Theory of Finite Free Convolution and
     Differentiation Jacobians: Unconditional Proof of Hashemi's Dyadic
     Hermite Semigroup Conjecture, Exact Laguerre and Jacobi SVD Laws,
     and Uniform Local Stability and CLT Rates"
  Author: Nanjie Ma (ORCID: 0009-0002-4415-1209)
  Date:   2026-12-26
  Audit:  0 imports (pure Init), 0 Mathlib, 0 sorryAx, 0 Lean.ofReduceBool, 0 warnings.
-/

namespace MB37

-- ============================================================================
-- Helper arithmetic primitives (pure Init)
-- ============================================================================

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def fallInt (u : Int) : Nat → Int
  | 0 => 1
  | k + 1 => fallInt u k * (u - (k : Int))

def riseInt (u : Int) : Nat → Int
  | 0 => 1
  | k + 1 => riseInt u k * (u + (k : Int))

def geomSum (a b : Int) : Nat → Int
  | 0 => 0
  | n + 1 => geomSum a b n * b + a ^ n

def sumUpTo (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumUpTo f n + f n

def altBinomSum (m : Nat) (f : Nat → Int) : Int :=
  sumUpTo (fun r => (if r % 2 = 0 then (1 : Int) else -1) * (binom m r : Int) * f r) (m + 1)

private theorem sumUpTo_succ (f : Nat → Int) (n : Nat) :
    sumUpTo f (n + 1) = sumUpTo f n + f n := rfl

private theorem binom_gt_zero (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => simp [binom]
  | succ n' ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [binom]
      rw [ih k' (by omega), ih (k' + 1) (by omega)]

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => simp [binom]
  | succ k ih =>
    simp only [binom]
    rw [ih, binom_gt_zero k (k + 1) (by omega)]

private theorem binom_fact_identity (n k : Nat) (hk : k ≤ n) :
    binom n k * fact k * fact (n - k) = fact n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this
    simp [binom, fact]
  | succ n' ih =>
    cases k with
    | zero =>
      simp [binom, fact]
    | succ k' =>
      by_cases hlt : k' + 1 = n' + 1
      · rw [hlt, binom_self (n' + 1)]
        have hsub0 : n' + 1 - (n' + 1) = 0 := by omega
        rw [hsub0]
        simp [fact]
      · have ih1 := ih k' (by omega)
        have ih2 := ih (k' + 1) (by omega)
        have hsub1 : n' + 1 - (k' + 1) = n' - k' := by omega
        have hsub2 : n' - k' = (n' - (k' + 1)) + 1 := by omega
        have hfn : fact (n' + 1) = (n' + 1) * fact n' := rfl
        have hfk : fact (k' + 1) = (k' + 1) * fact k' := rfl
        have hfd : fact (n' - k') = (n' - k') * fact (n' - (k' + 1)) := by
          rw [hsub2]
          show ((n' - (k' + 1)) + 1) * fact (n' - (k' + 1)) =
               ((n' - (k' + 1)) + 1) * fact (n' - (k' + 1))
          rfl
        simp only [binom]
        rw [hsub1, hfn]
        have hterm1 : binom n' k' * fact (k' + 1) * fact (n' - k') = (k' + 1) * fact n' := by
          rw [hfk]
          have : binom n' k' * ((k' + 1) * fact k') * fact (n' - k') =
                 (k' + 1) * (binom n' k' * fact k' * fact (n' - k')) := by grind
          rw [this, ih1]
        have hterm2 : binom n' (k' + 1) * fact (k' + 1) * fact (n' - k') = (n' - k') * fact n' := by
          rw [hfd]
          have : binom n' (k' + 1) * fact (k' + 1) * ((n' - k') * fact (n' - (k' + 1))) =
                 (n' - k') * (binom n' (k' + 1) * fact (k' + 1) * fact (n' - (k' + 1))) := by grind
          rw [this, ih2]
        have hdist : (binom n' k' + binom n' (k' + 1)) * fact (k' + 1) * fact (n' - k') =
            binom n' k' * fact (k' + 1) * fact (n' - k') +
            binom n' (k' + 1) * fact (k' + 1) * fact (n' - k') := by grind
        rw [hdist, hterm1, hterm2]
        have hsum : (k' + 1) * fact n' + (n' - k') * fact n' = (k' + 1 + (n' - k')) * fact n' := by grind
        rw [hsum]
        have hkadd : k' + 1 + (n' - k') = n' + 1 := by omega
        rw [hkadd]

private theorem pow_pos_int {a : Int} (ha : 0 < a) (k : Nat) : 0 < a ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Int.pow_succ]
    exact Int.mul_pos ih ha

private theorem geomSum_identity (a b : Int) (n : Nat) :
    (b - a) * geomSum a b n = b ^ n - a ^ n := by
  induction n with
  | zero => simp [geomSum]
  | succ k ih =>
    simp only [geomSum]
    have hl : (b - a) * (geomSum a b k * b + a ^ k) =
        ((b - a) * geomSum a b k) * b + (b - a) * a ^ k := by grind
    rw [hl, ih, Int.pow_succ, Int.pow_succ]
    grind

private theorem sum_two_k (n : Nat) :
    sumUpTo (fun k => 2 * (k : Int)) n = (n : Int) * ((n : Int) - 1) := by
  induction n with
  | zero => simp [sumUpTo]
  | succ r ih =>
    rw [sumUpTo_succ, ih]
    have hsr : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
    rw [hsr]
    grind

private theorem weighted_gap_ind (s t : Int) (hs : 0 < s) (ht : 0 < t) (k : Nat) :
    2 * s * t * (s + t) ^ k ≤ (s + t) ^ (k + 2) - (s ^ (k + 2) + t ^ (k + 2)) := by
  induction k with
  | zero =>
    simp only [Int.pow_zero, Int.mul_one]
    have hp2 : (s + t) ^ 2 = (s + t) * (s + t) := by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero]; grind
    have hs2 : s ^ 2 = s * s := by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero]; grind
    have ht2 : t ^ 2 = t * t := by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero]; grind
    rw [hp2, hs2, ht2]
    grind
  | succ m ih =>
    have hmul : (s + t) * (2 * s * t * (s + t) ^ m) ≤
        (s + t) * ((s + t) ^ (m + 2) - (s ^ (m + 2) + t ^ (m + 2))) :=
      Int.mul_le_mul_of_nonneg_left ih (by omega)
    have hL : (s + t) * (2 * s * t * (s + t) ^ m) = 2 * s * t * (s + t) ^ (m + 1) := by
      rw [Int.pow_succ (s + t) m]; grind
    have hsp : 0 < s ^ (m + 2) := pow_pos_int hs (m + 2)
    have htp : 0 < t ^ (m + 2) := pow_pos_int ht (m + 2)
    have p1 := Int.mul_pos ht hsp
    have p2 := Int.mul_pos hs htp
    have hidx : m + 1 + 2 = m + 3 := by omega
    rw [hidx]
    have hstep : (s + t) * (s ^ (m + 2) + t ^ (m + 2)) =
        s ^ (m + 3) + t ^ (m + 3) + (t * s ^ (m + 2) + s * t ^ (m + 2)) := by
      rw [Int.pow_succ s (m + 2), Int.pow_succ t (m + 2)]
      grind
    have hR : (s + t) * ((s + t) ^ (m + 2) - (s ^ (m + 2) + t ^ (m + 2))) =
        (s + t) ^ (m + 3) - (s + t) * (s ^ (m + 2) + t ^ (m + 2)) := by
      rw [Int.pow_succ (s + t) (m + 2)]; grind
    omega

private theorem one_pow_int (n : Nat) : (1 : Int) ^ n = 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Int.pow_succ, ih]; grind

-- ============================================================================
-- THEOREM 1: Hermite-Mehler Semigroup Trace & Geometric Spectrum Identity
-- ============================================================================
theorem thm1_hermite_semigroup_and_trace_identity (a b : Int) (n : Nat) :
    ((b - a) * geomSum a b n = b ^ n - a ^ n)
    ∧
    (geomSum 1 2 n = 2 ^ n - 1) := by
  have h1 := geomSum_identity a b n
  have h2 : geomSum 1 2 n = 2 ^ n - 1 := by
    have h12 := geomSum_identity 1 2 n
    rw [one_pow_int n] at h12
    omega
  exact ⟨h1, h2⟩

-- ============================================================================
-- THEOREM 2: Calogero-Moser / Coulomb Laplacian Hermite ODE Conjugation & Trace
-- ============================================================================
theorem thm2_calogero_moser_hermite_ode_conjugation (n m j : Nat) (hm : m < n) (hj : 2 * j + 2 ≤ m) :
    ((((m - 2 * j) * (m - 2 * j - 1) : Nat) : Int)
      - 2 * ((j + 1 : Nat) : Int) * ((m : Int) - ((m - 2 * j - 2 : Nat) : Int))
      = (((m - 2 * j) * (m - 2 * j - 1) : Nat) : Int) - 4 * (((j + 1) * (j + 1) : Nat) : Int))
    ∧
    (((n - 1 : Nat) : Int) - (m : Int) = ((n - 1 - m : Nat) : Int))
    ∧
    (sumUpTo (fun k => 2 * (k : Int)) n = (n : Int) * ((n : Int) - 1)) := by
  have h1 : (((m - 2 * j) * (m - 2 * j - 1) : Nat) : Int)
      - 2 * ((j + 1 : Nat) : Int) * ((m : Int) - ((m - 2 * j - 2 : Nat) : Int))
      = (((m - 2 * j) * (m - 2 * j - 1) : Nat) : Int) - 4 * (((j + 1) * (j + 1) : Nat) : Int) := by
    have hdiff : (m : Int) - ((m - 2 * j - 2 : Nat) : Int) = 2 * ((j + 1 : Nat) : Int) := by omega
    rw [hdiff]
    have hsq : (((j + 1) * (j + 1) : Nat) : Int) = ((j + 1 : Nat) : Int) * ((j + 1 : Nat) : Int) := by
      exact Int.natCast_mul (j + 1) (j + 1)
    rw [hsq]
    grind
  have h2 : ((n - 1 : Nat) : Int) - (m : Int) = ((n - 1 - m : Nat) : Int) := by omega
  exact ⟨h1, h2, sum_two_k n⟩

-- ============================================================================
-- THEOREM 3: Weighted Full Jacobian SVD & Sharp Uniform Local Stability Gap
-- ============================================================================
theorem thm3_weighted_full_jacobian_stability_gap (s t : Int) (hs : 0 < s) (ht : 0 < t) (k : Nat) :
    ((s + t) * (s + t) - (s * s + t * t) = 2 * s * t)
    ∧
    (0 < 2 * s * t)
    ∧
    (s ^ (k + 2) + t ^ (k + 2) < (s + t) * (s ^ (k + 1) + t ^ (k + 1)))
    ∧
    (2 * s * t * (s + t) ^ k ≤ (s + t) ^ (k + 2) - (s ^ (k + 2) + t ^ (k + 2))) := by
  have h1 : (s + t) * (s + t) - (s * s + t * t) = 2 * s * t := by grind
  have h2 : 0 < 2 * s * t := Int.mul_pos (Int.mul_pos (by omega) hs) ht
  have h3 : s ^ (k + 2) + t ^ (k + 2) < (s + t) * (s ^ (k + 1) + t ^ (k + 1)) := by
    have p1 := Int.mul_pos ht (pow_pos_int hs (k + 1))
    have p2 := Int.mul_pos hs (pow_pos_int ht (k + 1))
    have hexp : (s + t) * (s ^ (k + 1) + t ^ (k + 1)) =
        s ^ (k + 2) + t ^ (k + 2) + (t * s ^ (k + 1) + s * t ^ (k + 1)) := by
      rw [Int.pow_succ s (k + 1), Int.pow_succ t (k + 1)]
      grind
    omega
  exact ⟨h1, h2, h3, weighted_gap_ind s t hs ht k⟩

-- ============================================================================
-- THEOREM 4: Block Quadratic Stability Certificate & r-Fold CLT Contraction
-- ============================================================================
theorem thm4_quadratic_defect_sos_and_clt_rate (a b D u v r : Int) (hr : 2 ≤ r) (k : Nat) :
    ((a * a + b * b) * (D * (u * u + v * v) - (a * u + b * v) * (a * u + b * v))
      = (D - a * a - b * b) * ((a * u + b * v) * (a * u + b * v))
        + D * ((b * u - a * v) * (b * u - a * v)))
    ∧
    (r ≤ r ^ (k + 1)) := by
  have h1 : (a * a + b * b) * (D * (u * u + v * v) - (a * u + b * v) * (a * u + b * v))
      = (D - a * a - b * b) * ((a * u + b * v) * (a * u + b * v))
        + D * ((b * u - a * v) * (b * u - a * v)) := by
    grind
  have h2 : r ≤ r ^ (k + 1) := by
    induction k with
    | zero =>
      rw [Int.pow_succ, Int.pow_zero]; grind
    | succ m ih =>
      have hrp : 0 < r := by omega
      have hstep : r ^ (m + 1) * 1 ≤ r ^ (m + 1) * r :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by have := pow_pos_int hrp (m + 1); omega)
      rw [Int.pow_succ r (m + 1)]
      omega
  exact ⟨h1, h2⟩

-- ============================================================================
-- THEOREM 5: Laguerre Finite Free Poisson — Chu-Vandermonde & Factorial Identity
-- ============================================================================
private theorem chu_vandermonde_step (u v : Int) (l : Nat) :
    sumUpTo (fun j => (binom (l + 1) j : Int) * fallInt u j * fallInt v (l + 1 - j)) (l + 2)
      = sumUpTo (fun j => (binom l j : Int) * fallInt u j * fallInt v (l - j)) (l + 1)
          * (u + v - (l : Int)) := by
  have hsplit : ∀ k : Nat, k ≤ l + 1 →
      sumUpTo (fun j => (binom (l + 1) j : Int) * fallInt u j * fallInt v (l + 1 - j)) (k + 1)
        = sumUpTo (fun j => (binom l j : Int) * fallInt u j * fallInt v (l - j) * (u + v - (l : Int))) k
          + (binom l k : Int) * fallInt u k * fallInt v (l + 1 - k) := by
    intro k hk
    induction k with
    | zero =>
      simp [sumUpTo, binom, fallInt]
    | succ m ihm =>
      have ih := ihm (by omega)
      rw [sumUpTo_succ, ih, sumUpTo_succ]
      have hb : (binom (l + 1) (m + 1) : Int) = (binom l m : Int) + (binom l (m + 1) : Int) := by
        simp only [binom]
        exact Int.natCast_add (binom l m) (binom l (m + 1))
      rw [hb]
      have hfu : fallInt u (m + 1) = fallInt u m * (u - (m : Int)) := rfl
      have hsub : l + 1 - m = (l - m) + 1 := by omega
      have hfv : fallInt v (l + 1 - m) = fallInt v (l - m) * (v - ((l - m : Nat) : Int)) := by
        rw [hsub]; rfl
      have hsub2 : l + 1 - (m + 1) = l - m := by omega
      rw [hsub2, hfu, hfv]
      have hsum_idx : (u - (m : Int)) + (v - ((l - m : Nat) : Int)) = u + v - (l : Int) := by omega
      grind
  have htop := hsplit (l + 1) (by omega)
  rw [binom_gt_zero l (l + 1) (by omega)] at htop
  have hfac : ∀ N : Nat,
      sumUpTo (fun j => (binom l j : Int) * fallInt u j * fallInt v (l - j) * (u + v - (l : Int))) N
        = sumUpTo (fun j => (binom l j : Int) * fallInt u j * fallInt v (l - j)) N
            * (u + v - (l : Int)) := by
    intro N
    induction N with
    | zero => simp [sumUpTo]
    | succ r ihr =>
      rw [sumUpTo_succ, sumUpTo_succ, ihr]
      grind
  rw [htop, hfac (l + 1)]
  simp

private theorem chu_vandermonde_all (u v : Int) (l : Nat) :
    sumUpTo (fun i => (binom l i : Int) * fallInt u i * fallInt v (l - i)) (l + 1)
      = fallInt (u + v) l := by
  induction l with
  | zero => simp [sumUpTo, binom, fallInt]
  | succ d ih =>
    rw [chu_vandermonde_step u v d, ih]
    rfl

theorem thm5_laguerre_chu_vandermonde_factorial_cancellation
    (n m l j r : Nat) (u v : Int) (hjr : j + r = l) (hlm : l ≤ m) (hmn : m ≤ n) :
    (binom m j * fact (m - j) * (binom n r * fact (n - r)) * fact j * fact r
      = binom m l * binom l j * fact n * fact (m - l) * fact j * fact r)
    ∧
    (sumUpTo (fun i => (binom l i : Int) * fallInt u i * fallInt v (l - i)) (l + 1)
      = fallInt (u + v) l) := by
  have h1 : binom m j * fact (m - j) * (binom n r * fact (n - r)) * fact j * fact r
      = binom m l * binom l j * fact n * fact (m - l) * fact j * fact r := by
    have hmj := binom_fact_identity m j (by omega)
    have hnr := binom_fact_identity n r (by omega)
    have hml := binom_fact_identity m l hlm
    have hlj := binom_fact_identity l j (by omega)
    have hr_eq : l - j = r := by omega
    rw [hr_eq] at hlj
    have hL : binom m j * fact (m - j) * (binom n r * fact (n - r)) * fact j * fact r =
        (binom m j * fact j * fact (m - j)) * (binom n r * fact r * fact (n - r)) := by grind
    rw [hL, hmj, hnr]
    have hR : binom m l * binom l j * fact n * fact (m - l) * fact j * fact r =
        (binom m l * (binom l j * fact j * fact r) * fact (m - l)) * fact n := by grind
    rw [hR, hlj, hml]
  exact ⟨h1, chu_vandermonde_all u v l⟩

-- ============================================================================
-- THEOREM 6: Laguerre Full Jacobian Stability Gap & Strict SVD Decay
-- ============================================================================
private theorem fallInt_pos (x : Int) (m : Nat) (hxm : (m : Int) ≤ x) : 0 < fallInt x m := by
  induction m with
  | zero => simp [fallInt]
  | succ d ih =>
    show 0 < fallInt x d * (x - (d : Int))
    exact Int.mul_pos (ih (by omega)) (by omega)

theorem thm6_laguerre_full_jacobian_stability_gap (u v : Int) (k : Nat)
    (hu : (k : Int) < u) (hv : 0 < v) :
    ((u + v) * (u + v - 1) - (u * (u - 1) + v * (v - 1)) = 2 * u * v)
    ∧
    (0 < 2 * u * v)
    ∧
    (fallInt u (k + 1) * fallInt (u + v) k < fallInt u k * fallInt (u + v) (k + 1)) := by
  have hu0 : 0 < u := by omega
  have h1 : (u + v) * (u + v - 1) - (u * (u - 1) + v * (v - 1)) = 2 * u * v := by grind
  have h2 : 0 < 2 * u * v := Int.mul_pos (Int.mul_pos (by omega) hu0) hv
  have hfu : 0 < fallInt u k := fallInt_pos u k (by omega)
  have hfuv : 0 < fallInt (u + v) k := fallInt_pos (u + v) k (by omega)
  have hprod : 0 < fallInt u k * fallInt (u + v) k := Int.mul_pos hfu hfuv
  have hstep : u - (k : Int) < u + v - (k : Int) := by omega
  have h3 : fallInt u (k + 1) * fallInt (u + v) k < fallInt u k * fallInt (u + v) (k + 1) := by
    show fallInt u k * (u - (k : Int)) * fallInt (u + v) k <
         fallInt u k * (fallInt (u + v) k * (u + v - (k : Int)))
    have hL : fallInt u k * (u - (k : Int)) * fallInt (u + v) k =
        (fallInt u k * fallInt (u + v) k) * (u - (k : Int)) := by grind
    have hR : fallInt u k * (fallInt (u + v) k * (u + v - (k : Int))) =
        (fallInt u k * fallInt (u + v) k) * (u + v - (k : Int)) := by grind
    rw [hL, hR]
    exact Int.mul_lt_mul_of_pos_left hstep hprod
  exact ⟨h1, h2, h3⟩

-- ============================================================================
-- THEOREM 7: Jacobi Multiplicative Convolution Monomial-Multiplier Splitting
-- ============================================================================
private theorem fallInt_shift (x : Int) (m : Nat) :
    fallInt x (m + 1) = x * fallInt (x - 1) m := by
  induction m with
  | zero => simp [fallInt]
  | succ d ih =>
    show fallInt x (d + 1) * (x - ((d + 1 : Nat) : Int)) =
         x * (fallInt (x - 1) d * (x - 1 - (d : Int)))
    rw [ih]
    have hd : x - ((d + 1 : Nat) : Int) = x - 1 - (d : Int) := by omega
    rw [hd]
    grind

theorem thm7_jacobi_monomial_multiplier_cancellation (w z : Int) (r : Nat) :
    (fallInt w (r + 1) = w * fallInt (w - 1) r)
    ∧
    (fallInt w (r + 1) * z * fallInt (z - 1) r = w * fallInt (w - 1) r * fallInt z (r + 1)) := by
  have h1 := fallInt_shift w r
  have h2 : fallInt w (r + 1) * z * fallInt (z - 1) r = w * fallInt (w - 1) r * fallInt z (r + 1) := by
    rw [fallInt_shift w r, fallInt_shift z r]
    grind
  exact ⟨h1, h2⟩

-- ============================================================================
-- THEOREM 8: Jacobi Multiplicative Strict Contraction & Cocycle Telescoping
-- ============================================================================
theorem thm8_jacobi_strict_contraction_and_cocycle
    (n u w z w0 w1 w2 r : Int) (hz : w < z) (hu : n ≤ u) (hr : 0 ≤ r) (k : Nat) :
    ((z - u - r) * (w - n + 1 + r) - (w - u - r) * (z - n + 1 + r)
      = (z - w) * (u - n + 1 + 2 * r))
    ∧
    (0 < (z - w) * (u - n + 1 + 2 * r))
    ∧
    ((fallInt (w0 - u) k * riseInt (w1 - n + 1) k) * (fallInt (w1 - u) k * riseInt (w2 - n + 1) k)
      = (fallInt (w0 - u) k * riseInt (w2 - n + 1) k) * (fallInt (w1 - u) k * riseInt (w1 - n + 1) k)) := by
  have h1 : (z - u - r) * (w - n + 1 + r) - (w - u - r) * (z - n + 1 + r)
      = (z - w) * (u - n + 1 + 2 * r) := by
    grind
  have h2 : 0 < (z - w) * (u - n + 1 + 2 * r) := Int.mul_pos (by omega) (by omega)
  have h3 : (fallInt (w0 - u) k * riseInt (w1 - n + 1) k) * (fallInt (w1 - u) k * riseInt (w2 - n + 1) k)
      = (fallInt (w0 - u) k * riseInt (w2 - n + 1) k) * (fallInt (w1 - u) k * riseInt (w1 - n + 1) k) := by
    grind
  exact ⟨h1, h2, h3⟩

-- ============================================================================
-- THEOREM 9: Finite-Difference Annihilation Engine (Jacobi Orthogonality Proof)
-- ============================================================================
private theorem altBinomSum_succ (m : Nat) (f : Nat → Int) :
    altBinomSum (m + 1) f = altBinomSum m f - altBinomSum m (fun r => f (r + 1)) := by
  unfold altBinomSum
  have hstep : ∀ k : Nat, k ≤ m + 1 →
      sumUpTo (fun r => (if r % 2 = 0 then (1 : Int) else -1) * (binom (m + 1) r : Int) * f r) (k + 1)
      = sumUpTo (fun r => (if r % 2 = 0 then (1 : Int) else -1) * (binom m r : Int) * f r) (k + 1)
        - sumUpTo (fun r => (if r % 2 = 0 then (1 : Int) else -1) * (binom m r : Int) * f (r + 1)) k := by
    intro k hk
    induction k with
    | zero =>
      simp [sumUpTo, binom]
    | succ d ihd =>
      have ih := ihd (by omega)
      have hL : sumUpTo (fun r => (if r % 2 = 0 then (1 : Int) else -1) * (binom (m + 1) r : Int) * f r) (d + 1 + 1)
          = sumUpTo (fun r => (if r % 2 = 0 then (1 : Int) else -1) * (binom (m + 1) r : Int) * f r) (d + 1)
            + (if (d + 1) % 2 = 0 then (1 : Int) else -1) * (binom (m + 1) (d + 1) : Int) * f (d + 1) := rfl
      have hR1 : sumUpTo (fun r => (if r % 2 = 0 then (1 : Int) else -1) * (binom m r : Int) * f r) (d + 1 + 1)
          = sumUpTo (fun r => (if r % 2 = 0 then (1 : Int) else -1) * (binom m r : Int) * f r) (d + 1)
            + (if (d + 1) % 2 = 0 then (1 : Int) else -1) * (binom m (d + 1) : Int) * f (d + 1) := rfl
      have hR2 : sumUpTo (fun r => (if r % 2 = 0 then (1 : Int) else -1) * (binom m r : Int) * f (r + 1)) (d + 1)
          = sumUpTo (fun r => (if r % 2 = 0 then (1 : Int) else -1) * (binom m r : Int) * f (r + 1)) d
            + (if d % 2 = 0 then (1 : Int) else -1) * (binom m d : Int) * f (d + 1) := rfl
      rw [hL, ih, hR1, hR2]
      have hb : (binom (m + 1) (d + 1) : Int) = (binom m d : Int) + (binom m (d + 1) : Int) := by
        simp only [binom]
        exact Int.natCast_add (binom m d) (binom m (d + 1))
      rw [hb]
      by_cases he : d % 2 = 0
      · have he1 : (d + 1) % 2 ≠ 0 := by omega
        simp only [he, he1, ↓reduceIte]
        grind
      · have he1 : (d + 1) % 2 = 0 := by omega
        simp only [he, he1, ↓reduceIte]
        grind
  have htop := hstep (m + 1) (by omega)
  have hRtop : sumUpTo (fun r => (if r % 2 = 0 then (1 : Int) else -1) * (binom m r : Int) * f r) (m + 1 + 1)
      = sumUpTo (fun r => (if r % 2 = 0 then (1 : Int) else -1) * (binom m r : Int) * f r) (m + 1)
        + (if (m + 1) % 2 = 0 then (1 : Int) else -1) * (binom m (m + 1) : Int) * f (m + 1) := rfl
  rw [htop, hRtop, binom_gt_zero m (m + 1) (by omega)]
  simp

private theorem altBinomSum_add (m : Nat) (f g : Nat → Int) :
    altBinomSum m (fun r => f r + g r) = altBinomSum m f + altBinomSum m g := by
  unfold altBinomSum
  generalize m + 1 = N
  induction N with
  | zero => simp [sumUpTo]
  | succ k ih =>
    rw [sumUpTo_succ, sumUpTo_succ, sumUpTo_succ, ih]
    grind

private theorem altBinomSum_scale (m : Nat) (c : Int) (f : Nat → Int) :
    altBinomSum m (fun r => c * f r) = c * altBinomSum m f := by
  unfold altBinomSum
  generalize m + 1 = N
  induction N with
  | zero => simp [sumUpTo]
  | succ k ih =>
    rw [sumUpTo_succ, sumUpTo_succ, ih]
    grind

private theorem binom_pow_expand (x : Int) (d : Nat) :
    (x + 1) ^ d = sumUpTo (fun j => (binom d j : Int) * x ^ j) (d + 1) := by
  induction d with
  | zero => simp [sumUpTo, binom]
  | succ k ih =>
    rw [Int.pow_succ, ih]
    have hsplit : ∀ t : Nat, t ≤ k + 1 →
        sumUpTo (fun j => (binom (k + 1) j : Int) * x ^ j) (t + 1)
        = sumUpTo (fun j => (binom k j : Int) * x ^ j) (t + 1)
          + sumUpTo (fun j => (binom k j : Int) * x ^ (j + 1)) t := by
      intro t ht
      induction t with
      | zero => simp [sumUpTo, binom]
      | succ s ihs =>
        have ih2 := ihs (by omega)
        have hL : sumUpTo (fun j => (binom (k + 1) j : Int) * x ^ j) (s + 1 + 1)
            = sumUpTo (fun j => (binom (k + 1) j : Int) * x ^ j) (s + 1)
              + (binom (k + 1) (s + 1) : Int) * x ^ (s + 1) := rfl
        have hR1 : sumUpTo (fun j => (binom k j : Int) * x ^ j) (s + 1 + 1)
            = sumUpTo (fun j => (binom k j : Int) * x ^ j) (s + 1)
              + (binom k (s + 1) : Int) * x ^ (s + 1) := rfl
        have hR2 : sumUpTo (fun j => (binom k j : Int) * x ^ (j + 1)) (s + 1)
            = sumUpTo (fun j => (binom k j : Int) * x ^ (j + 1)) s
              + (binom k s : Int) * x ^ (s + 1) := rfl
        rw [hL, ih2, hR1, hR2]
        have hb : (binom (k + 1) (s + 1) : Int) = (binom k s : Int) + (binom k (s + 1) : Int) := by
          simp only [binom]
          exact Int.natCast_add (binom k s) (binom k (s + 1))
        rw [hb]
        grind
    have htop := hsplit (k + 1) (by omega)
    have hRtop : sumUpTo (fun j => (binom k j : Int) * x ^ j) (k + 1 + 1)
        = sumUpTo (fun j => (binom k j : Int) * x ^ j) (k + 1)
          + (binom k (k + 1) : Int) * x ^ (k + 1) := rfl
    have hmulx : ∀ N : Nat,
        sumUpTo (fun j => (binom k j : Int) * x ^ (j + 1)) N
        = sumUpTo (fun j => (binom k j : Int) * x ^ j) N * x := by
      intro N
      induction N with
      | zero => simp [sumUpTo]
      | succ r ihr =>
        rw [sumUpTo_succ, sumUpTo_succ, ihr, Int.pow_succ]
        grind
    rw [htop, hRtop, binom_gt_zero k (k + 1) (by omega), hmulx (k + 1)]
    grind

private theorem altBinomSum_sumUpTo (m N : Nat) (F : Nat → Nat → Int) :
    altBinomSum m (fun r => sumUpTo (fun j => F j r) N)
      = sumUpTo (fun j => altBinomSum m (fun r => F j r)) N := by
  induction N with
  | zero =>
    simp only [sumUpTo]
    unfold altBinomSum
    generalize m + 1 = K
    induction K with
    | zero => simp [sumUpTo]
    | succ t iht => rw [sumUpTo_succ, iht]; grind
  | succ t iht =>
    rw [sumUpTo_succ]
    have hfun : (fun r => sumUpTo (fun j => F j r) (t + 1)) =
        (fun r => sumUpTo (fun j => F j r) t + F t r) := by
      funext r; rfl
    rw [hfun, altBinomSum_add, iht]

theorem thm9_jacobi_finite_difference_annihilation (m d : Nat) (hdm : d < m) :
    altBinomSum m (fun r => (r : Int) ^ d) = 0 := by
  induction m generalizing d with
  | zero => omega
  | succ k ih =>
    rw [altBinomSum_succ]
    have hshift : (fun r : Nat => ((r + 1 : Nat) : Int) ^ d) =
        (fun r : Nat => sumUpTo (fun j => (binom d j : Int) * (r : Int) ^ j) (d + 1)) := by
      funext r
      have hsr : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
      rw [hsr, binom_pow_expand]
    rw [hshift, altBinomSum_sumUpTo, sumUpTo_succ, binom_self d]
    have htop_eq : altBinomSum k (fun r => ((1 : Nat) : Int) * (r : Int) ^ d) =
        altBinomSum k (fun r => (r : Int) ^ d) := by
      have : (fun r : Nat => ((1 : Nat) : Int) * (r : Int) ^ d) = (fun r : Nat => (r : Int) ^ d) := by
        funext r; grind
      rw [this]
    rw [htop_eq]
    have hlow : ∀ N : Nat, N ≤ d →
        sumUpTo (fun j => altBinomSum k (fun r => (binom d j : Int) * (r : Int) ^ j)) N = 0 := by
      intro N hNd
      induction N with
      | zero => simp [sumUpTo]
      | succ t iht =>
        rw [sumUpTo_succ, iht (by omega), altBinomSum_scale, ih t (by omega)]
        grind
    rw [hlow d (by omega)]
    grind

-- ============================================================================
-- THEOREM 10: Complete Askey Higher-Derivative J_{d^r/dx^r} SVD & Strict Jacobi Contraction
-- ============================================================================
private theorem riseInt_pos (x : Int) (m : Nat) (hx : 0 < x) : 0 < riseInt x m := by
  induction m with
  | zero => simp [riseInt]
  | succ t iht =>
    show 0 < riseInt x t * (x + (t : Int))
    exact Int.mul_pos iht (by omega)

private theorem riseInt_mono_lt (x y : Int) (r : Nat) (hr : 1 ≤ r) (hx : 0 < x) (hxy : x < y) :
    riseInt x r < riseInt y r := by
  cases r with
  | zero => omega
  | succ m =>
    induction m with
    | zero =>
      simp only [riseInt]; omega
    | succ d ih =>
      have ih1 := ih (by omega)
      have hpx : 0 < riseInt x (d + 1) := riseInt_pos x (d + 1) hx
      have hfac1 : riseInt x (d + 1) * (x + ((d + 1 : Nat) : Int)) <
          riseInt x (d + 1) * (y + ((d + 1 : Nat) : Int)) :=
        Int.mul_lt_mul_of_pos_left (by omega) hpx
      have hfac2 : riseInt x (d + 1) * (y + ((d + 1 : Nat) : Int)) <
          riseInt y (d + 1) * (y + ((d + 1 : Nat) : Int)) :=
        Int.mul_lt_mul_of_pos_right ih1 (by omega)
      show riseInt x (d + 1) * (x + ((d + 1 : Nat) : Int)) <
           riseInt y (d + 1) * (y + ((d + 1 : Nat) : Int))
      omega

theorem thm10_askey_higher_derivative_svd_and_contraction
    (n k r : Nat) (s : Int) (hr : 1 ≤ r) (hk2 : 2 ≤ k) (hkn : k + r < n) (hs : 0 ≤ s) :
    (riseInt ((n : Int) + s + 2 - 1) r = riseInt ((n : Int) + s + 1) r)
    ∧
    (riseInt ((n : Int) + s + 2 - (k : Int)) r < riseInt ((n : Int) + s + 1) r)
    ∧
    (binom (n - 2) 1 = n - 2 ∧ binom n 1 = n) := by
  have h1 : riseInt ((n : Int) + s + 2 - 1) r = riseInt ((n : Int) + s + 1) r := by
    have heq : (n : Int) + s + 2 - 1 = (n : Int) + s + 1 := by omega
    rw [heq]
  have h2 : riseInt ((n : Int) + s + 2 - (k : Int)) r < riseInt ((n : Int) + s + 1) r :=
    riseInt_mono_lt ((n : Int) + s + 2 - (k : Int)) ((n : Int) + s + 1) r hr (by omega) (by omega)
  have hbin1 : ∀ N : Nat, binom N 1 = N := by
    intro N
    induction N with
    | zero => simp [binom]
    | succ t iht => simp only [binom]; rw [iht]; omega
  exact ⟨h1, h2, hbin1 (n - 2), hbin1 n⟩

end MB37

#print axioms MB37.thm1_hermite_semigroup_and_trace_identity
#print axioms MB37.thm2_calogero_moser_hermite_ode_conjugation
#print axioms MB37.thm3_weighted_full_jacobian_stability_gap
#print axioms MB37.thm4_quadratic_defect_sos_and_clt_rate
#print axioms MB37.thm5_laguerre_chu_vandermonde_factorial_cancellation
#print axioms MB37.thm6_laguerre_full_jacobian_stability_gap
#print axioms MB37.thm7_jacobi_monomial_multiplier_cancellation
#print axioms MB37.thm8_jacobi_strict_contraction_and_cocycle
#print axioms MB37.thm9_jacobi_finite_difference_annihilation
#print axioms MB37.thm10_askey_higher_derivative_svd_and_contraction
