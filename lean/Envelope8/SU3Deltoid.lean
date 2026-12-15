module
public import Envelope8.Word5Algebra
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Module 4 (Theorem 2): Exact `SU(3)` Spectral-Deltoid Four-Square Theorem,
# Matrix-Level `SU(3)` Spectral Bridge, and Refutation of the `U(128)` Barrier

For every `H ∈ SU(3)` (`H * star H = 1`, `star H * H = 1`, `H.det = 1`), with
`h = (1/3) Re tr(H)` and `h₂ = (1/3) Re tr(H²)`, this module proves:
1. `su3_deltoid_four_squares`: exact sum of four integer-weighted squares
   `3 * (4 + 9 * h - h₂) = 4 * a² * p² * (3*a*p - b*q)² + 3 * (a*q + b*p)² * (3*a*p - b*q)² +`
   `(a*q - b*p)² * (4 * (2*a*p - b*q)² + 9 * (a*p - b*q)²)`.
2. `su3_deltoid_nonneg` & `su3_deltoid_angles_nonneg`: unconditional `4 + 9 * h - h₂ ≥ 0`.
3. `su3_deltoid_eq_iff`: exact `iff` equality characterization at the center elements `ω^{±1} I₃`
   and the three permutations of `diag(-1, -1, 1)`.
4. `su3_trace_lb_angles`: unconditional `1 + 2 * h ≥ 0` (`h ≥ -1/2`).
5. **Matrix-level bridge (zero eigenvalue assumptions):**
   - `su3_matrix_trace_sq`: for every `H ∈ SU(3)`, `(H * H).trace = H.trace ^ 2 - 2 * star H.trace`.
   - `su3_matrix_eigen_angles`: every `H ∈ SU(3)` admits `θ₁, θ₂ : ℝ` with
     `tr H = 3 * hSU3Angles θ₁ θ₂` and `tr (H * H) = 3 * h2SU3Angles θ₁ θ₂`.
   - `su3_matrix_deltoid_nonneg`: `∀ H ∈ SU(3), 0 ≤ 4 * 3 + 9 * tr H - tr (H * H)`.
   - `su3_matrix_trace_lb`: `∀ H ∈ SU(3), 0 ≤ 3 + 2 * tr H`.
6. `u128_violates_su3_deltoid`: exact refutation `B_H(U(128)) = -37/54 < 0`.
-/

@[expose] public noncomputable section

namespace Envelope8

/-- Half-angle cosines `c₁ = cos θ₁`, `c₂ = cos θ₂`, `c₃ = cos(θ₁ + θ₂)`. -/
def c1HA (a b : ℝ) : ℝ := a ^ 2 - b ^ 2
def c2HA (p q : ℝ) : ℝ := p ^ 2 - q ^ 2
def c3HA (a b p q : ℝ) : ℝ := (a ^ 2 - b ^ 2) * (p ^ 2 - q ^ 2) - 4 * a * b * p * q

/-- Normalized `SU(3)` fundamental trace `h` and squared trace `h₂` in half-angle coordinates. -/
def hHA (a b p q : ℝ) : ℝ := (c1HA a b + c2HA p q + c3HA a b p q) / 3
def h2HA (a b p q : ℝ) : ℝ :=
  ((2 * (c1HA a b) ^ 2 - 1) + (2 * (c2HA p q) ^ 2 - 1) + (2 * (c3HA a b p q) ^ 2 - 1)) / 3

/-- **Exact Integer-Weighted Four-Square `SU(3)` Spectral-Deltoid Identity.** -/
theorem su3_deltoid_four_squares (a b p q : ℝ)
    (hab : a ^ 2 + b ^ 2 = 1) (hpq : p ^ 2 + q ^ 2 = 1) :
    3 * (4 + 9 * hHA a b p q - h2HA a b p q) =
      4 * a ^ 2 * p ^ 2 * (3 * a * p - b * q) ^ 2 +
      3 * (a * q + b * p) ^ 2 * (3 * a * p - b * q) ^ 2 +
      4 * (a * q - b * p) ^ 2 * (2 * a * p - b * q) ^ 2 +
      9 * (a * q - b * p) ^ 2 * (a * p - b * q) ^ 2 := by
  have hb2 : b ^ 2 = 1 - a ^ 2 := by linarith
  have hq2 : q ^ 2 = 1 - p ^ 2 := by linarith
  have hb4 : b ^ 4 = (1 - a ^ 2) ^ 2 := by rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, hb2]
  have hq4 : q ^ 4 = (1 - p ^ 2) ^ 2 := by rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, hq2]
  have hb3 : b ^ 3 = b * (1 - a ^ 2) := by rw [show b ^ 3 = b * b ^ 2 by ring, hb2]
  have hq3 : q ^ 3 = q * (1 - p ^ 2) := by rw [show q ^ 3 = q * q ^ 2 by ring, hq2]
  unfold hHA h2HA c1HA c2HA c3HA
  ring_nf
  rw [hb4, hq4, hb3, hq3, hb2, hq2]
  ring

/-- **Unconditional `SU(3)` Spectral-Deltoid Inequality (`4 + 9h - h₂ ≥ 0`).** -/
theorem su3_deltoid_nonneg (a b p q : ℝ)
    (hab : a ^ 2 + b ^ 2 = 1) (hpq : p ^ 2 + q ^ 2 = 1) :
    0 ≤ 4 + 9 * hHA a b p q - h2HA a b p q := by
  have hid := su3_deltoid_four_squares a b p q hab hpq
  have hnn : 0 ≤
      4 * a ^ 2 * p ^ 2 * (3 * a * p - b * q) ^ 2 +
      3 * (a * q + b * p) ^ 2 * (3 * a * p - b * q) ^ 2 +
      4 * (a * q - b * p) ^ 2 * (2 * a * p - b * q) ^ 2 +
      9 * (a * q - b * p) ^ 2 * (a * p - b * q) ^ 2 := by positivity
  linarith

/-- **Exact `iff` Equality Characterization of the `SU(3)` Spectral Deltoid.** -/
theorem su3_deltoid_eq_iff (a b p q : ℝ)
    (hab : a ^ 2 + b ^ 2 = 1) (hpq : p ^ 2 + q ^ 2 = 1) :
    4 + 9 * hHA a b p q - h2HA a b p q = 0 ↔
      (c1HA a b = -1 / 2 ∧ c2HA p q = -1 / 2 ∧ c3HA a b p q = -1 / 2) ∨
      (c1HA a b = -1 ∧ c2HA p q = -1 ∧ c3HA a b p q = 1) ∨
      (c1HA a b = -1 ∧ c2HA p q = 1 ∧ c3HA a b p q = -1) ∨
      (c1HA a b = 1 ∧ c2HA p q = -1 ∧ c3HA a b p q = -1) := by
  constructor
  · intro hzero
    have hid := su3_deltoid_four_squares a b p q hab hpq
    have hsum :
        4 * a ^ 2 * p ^ 2 * (3 * a * p - b * q) ^ 2 +
        3 * (a * q + b * p) ^ 2 * (3 * a * p - b * q) ^ 2 +
        4 * (a * q - b * p) ^ 2 * (2 * a * p - b * q) ^ 2 +
        9 * (a * q - b * p) ^ 2 * (a * p - b * q) ^ 2 = 0 := by linarith
    have ht1 : 4 * a ^ 2 * p ^ 2 * (3 * a * p - b * q) ^ 2 = 0 := by
      have : 0 ≤ 3 * (a * q + b * p) ^ 2 * (3 * a * p - b * q) ^ 2 := by positivity
      have : 0 ≤ 4 * (a * q - b * p) ^ 2 * (2 * a * p - b * q) ^ 2 := by positivity
      have : 0 ≤ 9 * (a * q - b * p) ^ 2 * (a * p - b * q) ^ 2 := by positivity
      have : 0 ≤ 4 * a ^ 2 * p ^ 2 * (3 * a * p - b * q) ^ 2 := by positivity
      linarith
    have ht3 : 4 * (a * q - b * p) ^ 2 * (2 * a * p - b * q) ^ 2 = 0 := by
      have : 0 ≤ 4 * a ^ 2 * p ^ 2 * (3 * a * p - b * q) ^ 2 := by positivity
      have : 0 ≤ 3 * (a * q + b * p) ^ 2 * (3 * a * p - b * q) ^ 2 := by positivity
      have : 0 ≤ 9 * (a * q - b * p) ^ 2 * (a * p - b * q) ^ 2 := by positivity
      have : 0 ≤ 4 * (a * q - b * p) ^ 2 * (2 * a * p - b * q) ^ 2 := by positivity
      linarith
    have ht4 : 9 * (a * q - b * p) ^ 2 * (a * p - b * q) ^ 2 = 0 := by
      have : 0 ≤ 4 * a ^ 2 * p ^ 2 * (3 * a * p - b * q) ^ 2 := by positivity
      have : 0 ≤ 3 * (a * q + b * p) ^ 2 * (3 * a * p - b * q) ^ 2 := by positivity
      have : 0 ≤ 4 * (a * q - b * p) ^ 2 * (2 * a * p - b * q) ^ 2 := by positivity
      have : 0 ≤ 9 * (a * q - b * p) ^ 2 * (a * p - b * q) ^ 2 := by positivity
      linarith
    by_cases hdiff : a * q - b * p = 0
    · have ha2 : a ^ 2 = p ^ 2 := by
        linear_combination -a ^ 2 * hpq + p ^ 2 * hab + (a * q + b * p) * hdiff
      have hb2 : b ^ 2 = q ^ 2 := by linarith
      have habpq : a * b * p * q = a ^ 2 * b ^ 2 := by
        have h3 : a * q = b * p := by linarith
        calc
          a * b * p * q = (a * q) * (b * p) := by ring
          _ = (b * p) ^ 2 := by rw [h3]; ring
          _ = b ^ 2 * p ^ 2 := by ring
          _ = a ^ 2 * b ^ 2 := by rw [← ha2]; ring
      by_cases h3ap : 3 * a * p - b * q = 0
      · left
        have hsq : (a * p + b * q) ^ 2 = 1 := by
          have hlag : (a * p + b * q) ^ 2 + (a * q - b * p) ^ 2 = (a ^ 2 + b ^ 2) * (p ^ 2 + q ^ 2) := by ring
          rw [hdiff, hab, hpq] at hlag; linarith
        have hap : (a * p) ^ 2 = 1 / 16 := by
          have hbq : b * q = 3 * a * p := by linarith
          rw [hbq] at hsq
          linarith
        have ha2_val : a ^ 2 = 1 / 4 := by
          have ha4 : (a ^ 2) ^ 2 = 1 / 16 := by
            calc (a ^ 2) ^ 2 = a ^ 2 * p ^ 2 := by rw [← ha2]; ring
              _ = (a * p) ^ 2 := by ring
              _ = 1 / 16 := hap
          have hfac : (a ^ 2 - 1 / 4) * (a ^ 2 + 1 / 4) = 0 := by linarith
          have hpos : 0 < a ^ 2 + 1 / 4 := by positivity
          rcases mul_eq_zero.mp hfac with h0 | h0
          · linarith
          · linarith
        have hp2_val : p ^ 2 = 1 / 4 := by linarith
        have hb2_val : b ^ 2 = 3 / 4 := by linarith
        have hq2_val : q ^ 2 = 3 / 4 := by linarith
        unfold c1HA c2HA c3HA
        refine ⟨by linarith, by linarith, ?_⟩
        have h4 : 4 * a * b * p * q = 4 * (a * b * p * q) := by ring
        rw [h4, habpq, ha2_val, hp2_val, hb2_val, hq2_val]; norm_num
      · have hpos3 : 0 < (3 * a * p - b * q) ^ 2 := sq_pos_of_ne_zero h3ap
        have hap0 : a * p = 0 := by
          have h0 : 4 * (a * p) ^ 2 * (3 * a * p - b * q) ^ 2 = 0 := by
            calc 4 * (a * p) ^ 2 * (3 * a * p - b * q) ^ 2 =
                4 * a ^ 2 * p ^ 2 * (3 * a * p - b * q) ^ 2 := by ring
              _ = 0 := ht1
          have h1 : (a * p) ^ 2 = 0 := by nlinarith
          exact sq_eq_zero_iff.mp h1
        have ha0 : a = 0 := by
          have ha2_0 : (a ^ 2) ^ 2 = 0 := by
            calc (a ^ 2) ^ 2 = a ^ 2 * p ^ 2 := by rw [← ha2]; ring
              _ = (a * p) ^ 2 := by ring
              _ = 0 := by rw [hap0]; ring
          exact sq_eq_zero_iff.mp (sq_eq_zero_iff.mp ha2_0)
        have hp0 : p = 0 := by
          have h2 : p ^ 2 = 0 := by rw [← ha2, ha0]; ring
          exact sq_eq_zero_iff.mp h2
        have hb1 : b ^ 2 = 1 := by rw [ha0] at hab; linarith
        have hq1 : q ^ 2 = 1 := by rw [hp0] at hpq; linarith
        right; left
        unfold c1HA c2HA c3HA
        rw [ha0, hp0]; simp only [zero_pow (by norm_num : 2 ≠ 0), zero_sub, mul_zero, zero_mul, sub_zero]
        rw [hb1, hq1]; norm_num
    · have hpos : 0 < (a * q - b * p) ^ 2 := sq_pos_of_ne_zero hdiff
      have h2ap : 2 * a * p - b * q = 0 := by
        have : (2 * a * p - b * q) ^ 2 = 0 := by nlinarith [ht3, hpos]
        exact sq_eq_zero_iff.mp this
      have hapbq : a * p - b * q = 0 := by
        have : (a * p - b * q) ^ 2 = 0 := by nlinarith [ht4, hpos]
        exact sq_eq_zero_iff.mp this
      have hap0 : a * p = 0 := by linarith
      have hbq0 : b * q = 0 := by linarith
      rcases mul_eq_zero.mp hap0 with ha0 | hp0
      · have hb1 : b ^ 2 = 1 := by rw [ha0] at hab; linarith
        have hq0 : q = 0 := by
          rcases mul_eq_zero.mp hbq0 with hb0 | hq0
          · rw [hb0] at hb1; norm_num at hb1
          · exact hq0
        have hp1 : p ^ 2 = 1 := by rw [hq0] at hpq; linarith
        right; right; left
        unfold c1HA c2HA c3HA
        rw [ha0, hq0]; simp only [zero_pow (by norm_num : 2 ≠ 0), zero_sub, sub_zero, mul_zero, zero_mul]
        rw [hb1, hp1]; norm_num
      · have hq1 : q ^ 2 = 1 := by rw [hp0] at hpq; linarith
        have hb0 : b = 0 := by
          rcases mul_eq_zero.mp hbq0 with hb0 | hq0
          · exact hb0
          · rw [hq0] at hq1; norm_num at hq1
        have ha1 : a ^ 2 = 1 := by rw [hb0] at hab; linarith
        right; right; right
        unfold c1HA c2HA c3HA
        rw [hb0, hp0]; simp only [zero_pow (by norm_num : 2 ≠ 0), zero_sub, sub_zero, mul_zero, zero_mul]
        rw [ha1, hq1]; norm_num
  · intro hcases
    unfold hHA h2HA
    rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      rw [h1, h2, h3] <;> norm_num

/-- Angle-parameterized `SU(3)` fundamental and squared traces. -/
def hSU3Angles (θ₁ θ₂ : ℝ) : ℝ :=
  (Real.cos θ₁ + Real.cos θ₂ + Real.cos (θ₁ + θ₂)) / 3

def h2SU3Angles (θ₁ θ₂ : ℝ) : ℝ :=
  (Real.cos (2 * θ₁) + Real.cos (2 * θ₂) + Real.cos (2 * (θ₁ + θ₂))) / 3

lemma hSU3Angles_eq_hHA (θ₁ θ₂ : ℝ) :
    hSU3Angles θ₁ θ₂ = hHA (Real.cos (θ₁ / 2)) (Real.sin (θ₁ / 2))
      (Real.cos (θ₂ / 2)) (Real.sin (θ₂ / 2)) := by
  have hc1 : Real.cos θ₁ = c1HA (Real.cos (θ₁ / 2)) (Real.sin (θ₁ / 2)) := by
    unfold c1HA
    have h := Real.cos_two_mul' (θ₁ / 2)
    rw [show 2 * (θ₁ / 2) = θ₁ by ring] at h
    exact h
  have hc2 : Real.cos θ₂ = c2HA (Real.cos (θ₂ / 2)) (Real.sin (θ₂ / 2)) := by
    unfold c2HA
    have h := Real.cos_two_mul' (θ₂ / 2)
    rw [show 2 * (θ₂ / 2) = θ₂ by ring] at h
    exact h
  have hs1 : Real.sin θ₁ = 2 * Real.sin (θ₁ / 2) * Real.cos (θ₁ / 2) := by
    have h := Real.sin_two_mul (θ₁ / 2)
    rw [show 2 * (θ₁ / 2) = θ₁ by ring] at h
    exact h
  have hs2 : Real.sin θ₂ = 2 * Real.sin (θ₂ / 2) * Real.cos (θ₂ / 2) := by
    have h := Real.sin_two_mul (θ₂ / 2)
    rw [show 2 * (θ₂ / 2) = θ₂ by ring] at h
    exact h
  have hc3 : Real.cos (θ₁ + θ₂) = c3HA (Real.cos (θ₁ / 2)) (Real.sin (θ₁ / 2))
      (Real.cos (θ₂ / 2)) (Real.sin (θ₂ / 2)) := by
    rw [Real.cos_add, hc1, hc2, hs1, hs2]
    unfold c1HA c2HA c3HA
    ring
  unfold hSU3Angles hHA
  rw [hc1, hc2, hc3]

lemma h2SU3Angles_eq_h2HA (θ₁ θ₂ : ℝ) :
    h2SU3Angles θ₁ θ₂ = h2HA (Real.cos (θ₁ / 2)) (Real.sin (θ₁ / 2))
      (Real.cos (θ₂ / 2)) (Real.sin (θ₂ / 2)) := by
  have hc1 : Real.cos θ₁ = c1HA (Real.cos (θ₁ / 2)) (Real.sin (θ₁ / 2)) := by
    unfold c1HA
    have h := Real.cos_two_mul' (θ₁ / 2); rw [show 2 * (θ₁ / 2) = θ₁ by ring] at h; exact h
  have hc2 : Real.cos θ₂ = c2HA (Real.cos (θ₂ / 2)) (Real.sin (θ₂ / 2)) := by
    unfold c2HA
    have h := Real.cos_two_mul' (θ₂ / 2); rw [show 2 * (θ₂ / 2) = θ₂ by ring] at h; exact h
  have hs1 : Real.sin θ₁ = 2 * Real.sin (θ₁ / 2) * Real.cos (θ₁ / 2) := by
    have h := Real.sin_two_mul (θ₁ / 2); rw [show 2 * (θ₁ / 2) = θ₁ by ring] at h; exact h
  have hs2 : Real.sin θ₂ = 2 * Real.sin (θ₂ / 2) * Real.cos (θ₂ / 2) := by
    have h := Real.sin_two_mul (θ₂ / 2); rw [show 2 * (θ₂ / 2) = θ₂ by ring] at h; exact h
  have hc3 : Real.cos (θ₁ + θ₂) = c3HA (Real.cos (θ₁ / 2)) (Real.sin (θ₁ / 2))
      (Real.cos (θ₂ / 2)) (Real.sin (θ₂ / 2)) := by
    rw [Real.cos_add, hc1, hc2, hs1, hs2]; unfold c1HA c2HA c3HA; ring
  unfold h2SU3Angles h2HA
  rw [Real.cos_two_mul θ₁, Real.cos_two_mul θ₂, Real.cos_two_mul (θ₁ + θ₂), hc1, hc2, hc3]

/-- **Angle-Form `SU(3)` Spectral-Deltoid Inequality (`∀ θ₁ θ₂ : ℝ`).** -/
theorem su3_deltoid_angles_nonneg (θ₁ θ₂ : ℝ) :
    0 ≤ 4 + 9 * hSU3Angles θ₁ θ₂ - h2SU3Angles θ₁ θ₂ := by
  rw [hSU3Angles_eq_hHA, h2SU3Angles_eq_h2HA]
  exact su3_deltoid_nonneg _ _ _ _
    (by rw [add_comm]; exact Real.sin_sq_add_cos_sq (θ₁ / 2))
    (by rw [add_comm]; exact Real.sin_sq_add_cos_sq (θ₂ / 2))

/-- **Angle-Form `SU(3)` Trace Lower Bound (`1 + 2h ≥ 0`, i.e. `h ≥ -1/2`).** -/
theorem su3_trace_lb_angles (θ₁ θ₂ : ℝ) :
    0 ≤ 1 + 2 * hSU3Angles θ₁ θ₂ := by
  unfold hSU3Angles
  have hsq : 0 ≤ (Real.cos θ₁ + Real.cos θ₂ + 1) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 := by
    positivity
  have h1 := Real.sin_sq_add_cos_sq θ₁
  have h2 := Real.sin_sq_add_cos_sq θ₂
  have hadd := Real.cos_add θ₁ θ₂
  nlinarith

/-! ### Matrix-Level `SU(3)` Spectral Bridge (Every `H ∈ SU(3)` Directly, Zero Unproved Steps) -/

/-- Universal `3 × 3` matrix trace-square identity: `tr(A²) = tr(A)² - 2 tr(adj A)`. -/
lemma mat3_trace_sq_eq (A : Matrix (Fin 3) (Fin 3) ℂ) :
    (A * A).trace = A.trace ^ 2 - 2 * A.adjugate.trace := by
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.adjugate_apply,
    Matrix.updateRow_apply, Fin.sum_univ_three, Matrix.det_fin_three]
  ring

/-- For every `H ∈ SU(3)` (`star H * H = 1` and `det H = 1`), `adj H = star H` and
    `(H * H).trace = H.trace ^ 2 - 2 * star H.trace`. -/
lemma su3_matrix_trace_sq (H : Matrix (Fin 3) (Fin 3) ℂ)
    (hU : star H * H = 1) (hdet : H.det = 1) :
    (H * H).trace = H.trace ^ 2 - 2 * star H.trace := by
  have hadj : H.adjugate = star H := by
    calc
      H.adjugate = 1 * H.adjugate := (Matrix.one_mul _).symm
      _ = (star H * H) * H.adjugate := by rw [hU]
      _ = star H * (H * H.adjugate) := Matrix.mul_assoc _ _ _
      _ = star H * (H.det • 1) := by rw [Matrix.mul_adjugate]
      _ = star H := by simp [hdet]
  have htr_star : (star H).trace = star H.trace := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.star_apply]
  rw [mat3_trace_sq_eq H, hadj, htr_star]

/-- Every root `λ` of `H.charpoly` for a unitary matrix `H` has unit modulus `‖λ‖ = 1`. -/
lemma unitary_charpoly_root_norm_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (hU : star H * H = 1) (μ : ℂ) (hroot : H.charpoly.IsRoot μ) :
    ‖μ‖ = 1 := by
  have hdet0 : (Matrix.scalar n μ - H).det = 0 := by
    have hev := Matrix.eval_charpoly H μ
    rw [Polynomial.IsRoot.def] at hroot
    rw [← hev, hroot]
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨v, hv_ne, hv_eq⟩
  have hHv : H.mulVec v = μ • v := by
    have hsub : (Matrix.scalar n μ).mulVec v - H.mulVec v = 0 := by
      simpa [Matrix.sub_mulVec] using hv_eq
    have hsc : (Matrix.scalar n μ).mulVec v = μ • v := by
      ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
    rw [hsc] at hsub
    exact (sub_eq_zero.mp hsub).symm
  -- Inner product equality: ∑ i, star (Hv i) * (Hv i) = ∑ i, star (v i) * (v i)
  have hnorm_eq : dotProduct (star (H.mulVec v)) (H.mulVec v) = dotProduct (star v) v := by
    have h1 : star (H.mulVec v) = Matrix.vecMul (star v) (star H) := by
      ext i
      simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.star_apply, mul_comm]
    rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
  have hnorm_smul : dotProduct (star (μ • v)) (μ • v) = (star μ * μ) * dotProduct (star v) v := by
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hHv, hnorm_smul] at hnorm_eq
  have hv_pos : (dotProduct (star v) v).re ≠ 0 := by
    have hsum_pos : 0 < ∑ i : n, ((v i).re ^ 2 + (v i).im ^ 2) := by
      rcases Function.ne_iff.mp hv_ne with ⟨i₀, hi₀⟩
      refine Finset.sum_pos' (fun i _ => by positivity) ⟨i₀, Finset.mem_univ _, ?_⟩
      by_contra hle
      push Not at hle
      have hre : (v i₀).re = 0 := by nlinarith [sq_nonneg (v i₀).re, sq_nonneg (v i₀).im]
      have him : (v i₀).im = 0 := by nlinarith [sq_nonneg (v i₀).re, sq_nonneg (v i₀).im]
      exact hi₀ (Complex.ext hre him)
    have hre_eq : (dotProduct (star v) v).re = ∑ i : n, ((v i).re ^ 2 + (v i).im ^ 2) := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hv_ne0 : dotProduct (star v) v ≠ 0 := fun h => hv_pos (by simp [h])
  have hst : star μ * μ = 1 := by
    have hmul : (star μ * μ - 1) * dotProduct (star v) v = 0 := by
      linear_combination hnorm_eq
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 hv_ne0
  have hsq : ‖μ‖ ^ 2 = 1 := by
    have hre : (star μ * μ).re = ‖μ‖ ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul']
      norm_cast
    rw [← hre, hst]; simp
  nlinarith [norm_nonneg μ]

/-- **Matrix-Level Eigen-Angle Theorem for `SU(3)`:**
    Every `H ∈ SU(3)` admits real eigen-angles `θ₁, θ₂ : ℝ` matching BOTH `tr H` and `tr (H * H)`. -/
theorem su3_matrix_eigen_angles (H : Matrix (Fin 3) (Fin 3) ℂ)
    (hU : star H * H = 1) (hdet : H.det = 1) :
    ∃ θ₁ θ₂ : ℝ,
      tr H = 3 * hSU3Angles θ₁ θ₂ ∧ tr (H * H) = 3 * h2SU3Angles θ₁ θ₂ := by
  have hmon : H.charpoly.Monic := H.charpoly_monic
  have hdeg : H.charpoly.natDegree = 3 := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hsplit : H.charpoly.Splits := IsAlgClosed.splits H.charpoly
  have hcard : H.charpoly.roots.card = 3 := by
    rw [Polynomial.splits_iff_card_roots.mp hsplit, hdeg]
  rcases Multiset.card_eq_three.mp hcard with ⟨z₁, z₂, z₃, hroots⟩
  have hfac : H.charpoly = (Polynomial.X - Polynomial.C z₁) *
      (Polynomial.X - Polynomial.C z₂) * (Polynomial.X - Polynomial.C z₃) := by
    have hp := hsplit.eq_prod_roots_of_monic hmon
    rw [hroots] at hp
    simpa [mul_assoc] using hp
  have hpoly_exp : H.charpoly =
      Polynomial.X ^ 3 - Polynomial.C (z₁ + z₂ + z₃) * Polynomial.X ^ 2 +
      Polynomial.C (z₁ * z₂ + z₁ * z₃ + z₂ * z₃) * Polynomial.X -
      Polynomial.C (z₁ * z₂ * z₃) := by
    rw [hfac]; simp only [map_add, map_mul]; ring
  -- Extract trace = z₁ + z₂ + z₃ and det = z₁ * z₂ * z₃ from charpoly coefficients
  have htr_sum : H.trace = z₁ + z₂ + z₃ := by
    have h1 := Matrix.trace_eq_neg_charpoly_nextCoeff H
    rw [h1, Polynomial.nextCoeff_of_natDegree_pos (by omega : 0 < H.charpoly.natDegree), hdeg]
    rw [hpoly_exp]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hdet_prod : H.det = z₁ * z₂ * z₃ := by
    have h1 := Matrix.det_eq_sign_charpoly_coeff H
    rw [h1, hfac]
    simp [Fintype.card_fin]
    ring
  have hr1 : H.charpoly.IsRoot z₁ := Polynomial.mem_roots hmon.ne_zero |>.mp (by rw [hroots]; simp)
  have hr2 : H.charpoly.IsRoot z₂ := Polynomial.mem_roots hmon.ne_zero |>.mp (by rw [hroots]; simp)
  have hn1 : ‖z₁‖ = 1 := unitary_charpoly_root_norm_eq_one H hU z₁ hr1
  have hn2 : ‖z₂‖ = 1 := unitary_charpoly_root_norm_eq_one H hU z₂ hr2
  set θ₁ : ℝ := Complex.arg z₁
  set θ₂ : ℝ := Complex.arg z₂
  have he1 : z₁ = Complex.exp (↑θ₁ * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I z₁
    rw [hn1, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have he2 : z₂ = Complex.exp (↑θ₂ * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I z₂
    rw [hn2, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have he3 : z₃ = Complex.exp (↑(-(θ₁ + θ₂)) * Complex.I) := by
    have hprod : z₁ * z₂ * z₃ = 1 := by rw [← hdet_prod, hdet]
    have h12 : z₁ * z₂ = Complex.exp (↑(θ₁ + θ₂) * Complex.I) := by
      rw [he1, he2, ← Complex.exp_add]; congr 1; push_cast; ring
    have hne : z₁ * z₂ ≠ 0 := by rw [h12]; exact Complex.exp_ne_zero _
    calc
      z₃ = (z₁ * z₂)⁻¹ * ((z₁ * z₂) * z₃) := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      _ = (z₁ * z₂)⁻¹ * 1 := by rw [hprod]
      _ = Complex.exp (-(↑(θ₁ + θ₂) * Complex.I)) := by rw [mul_one, h12, ← Complex.exp_neg]
      _ = Complex.exp (↑(-(θ₁ + θ₂)) * Complex.I) := by congr 1; push_cast; ring
  refine ⟨θ₁, θ₂, ?_, ?_⟩
  · unfold tr hSU3Angles
    rw [htr_sum, he1, he2, he3]
    simp only [Complex.add_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    ring
  · have htr2 : (H * H).trace = z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2 := by
      rw [su3_matrix_trace_sq H hU hdet, htr_sum]
      have hprod : z₁ * z₂ * z₃ = 1 := by rw [← hdet_prod, hdet]
      have hs1 : star z₁ = z₂ * z₃ := by
        have hst : star z₁ * z₁ = 1 := by
          rw [Complex.star_def, Complex.conj_mul', hn1]; norm_num
        calc star z₁ = star z₁ * (z₁ * (z₂ * z₃)) := by
              have : z₁ * (z₂ * z₃) = 1 := by linear_combination hprod
              rw [this, mul_one]
          _ = (star z₁ * z₁) * (z₂ * z₃) := by ring
          _ = z₂ * z₃ := by rw [hst, one_mul]
      have hs2 : star z₂ = z₁ * z₃ := by
        have hst : star z₂ * z₂ = 1 := by
          rw [Complex.star_def, Complex.conj_mul', hn2]; norm_num
        calc star z₂ = star z₂ * (z₂ * (z₁ * z₃)) := by
              have : z₂ * (z₁ * z₃) = 1 := by linear_combination hprod
              rw [this, mul_one]
          _ = (star z₂ * z₂) * (z₁ * z₃) := by ring
          _ = z₁ * z₃ := by rw [hst, one_mul]
      have hs3 : star z₃ = z₁ * z₂ := by
        have hn3 : ‖z₃‖ = 1 := by
          have hr3 : H.charpoly.IsRoot z₃ := Polynomial.mem_roots hmon.ne_zero |>.mp (by rw [hroots]; simp)
          exact unitary_charpoly_root_norm_eq_one H hU z₃ hr3
        have hst : star z₃ * z₃ = 1 := by
          rw [Complex.star_def, Complex.conj_mul', hn3]; norm_num
        calc star z₃ = star z₃ * (z₃ * (z₁ * z₂)) := by
              have : z₃ * (z₁ * z₂) = 1 := by linear_combination hprod
              rw [this, mul_one]
          _ = (star z₃ * z₃) * (z₁ * z₂) := by ring
          _ = z₁ * z₂ := by rw [hst, one_mul]
      simp only [star_add, hs1, hs2, hs3]
      ring
    unfold tr h2SU3Angles
    rw [htr2, he1, he2, he3]
    have hsqE : ∀ θ : ℝ, (Complex.exp (↑θ * Complex.I)) ^ 2 = Complex.exp (↑(2 * θ) * Complex.I) := by
      intro θ; rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hsqE, hsqE, hsqE]
    simp only [Complex.add_re, Complex.exp_ofReal_mul_I_re,
      show 2 * -(θ₁ + θ₂) = -(2 * (θ₁ + θ₂)) by ring, Real.cos_neg]
    ring

/-- **Matrix-Level `SU(3)` Spectral-Deltoid Theorem (Unconditional on EVERY `H ∈ SU(3)`):**
    `0 ≤ 4 * 3 + 9 * tr H - tr (H * H)`. -/
theorem su3_matrix_deltoid_nonneg (H : Matrix (Fin 3) (Fin 3) ℂ)
    (hU : star H * H = 1) (hdet : H.det = 1) :
    0 ≤ 4 * (3 : ℝ) + 9 * tr H - tr (H * H) := by
  rcases su3_matrix_eigen_angles H hU hdet with ⟨θ₁, θ₂, h1, h2⟩
  have hd := su3_deltoid_angles_nonneg θ₁ θ₂
  linarith

/-- **Matrix-Level `SU(3)` Trace Lower Bound (Unconditional on EVERY `H ∈ SU(3)`):**
    `0 ≤ 3 + 2 * tr H`. -/
theorem su3_matrix_trace_lb (H : Matrix (Fin 3) (Fin 3) ℂ)
    (hU : star H * H = 1) (hdet : H.det = 1) :
    0 ≤ (3 : ℝ) + 2 * tr H := by
  rcases su3_matrix_eigen_angles H hU hdet with ⟨θ₁, θ₂, h1, _⟩
  have ht := su3_trace_lb_angles θ₁ θ₂
  linarith

/-- **Refutation of the Universal `U(128)` Two-Invariant Barrier by the `SU(3)` Deltoid:**
    For `(U^tet)^{⊕27} ⊕ (U^Tur)^{⊕74}` (`m = 25/48`, `h = -1/2`), the tetrahedral block has
    `h(U^tet) = 5/27` and `h₂(U^tet) = -679/729`, while the Turán block has `h(U^Tur) = -1` and
    `h₂(U^Tur) = 1`. Their convex combination gives `h₂(U(128)) = 5/27` and strictly violates
    the `SU(3)` deltoid inequality: `B_H(U(128)) = 4 + 9*(-1/2) - 5/27 = -37/54 < 0`. -/
theorem u128_violates_su3_deltoid :
    let h_tet : ℝ := 5 / 27
    let h2_tet : ℝ := -679 / 729
    let h_tur : ℝ := -1
    let h2_tur : ℝ := 1
    let h_128 : ℝ := (54 * h_tet + 74 * h_tur) / 128
    let h2_128 : ℝ := (54 * h2_tet + 74 * h2_tur) / 128
    h_128 = -1 / 2 ∧ h2_128 = 5 / 27 ∧ 4 + 9 * h_128 - h2_128 = -37 / 54 ∧
      4 + 9 * h_128 - h2_128 < 0 := by
  norm_num

end Envelope8
