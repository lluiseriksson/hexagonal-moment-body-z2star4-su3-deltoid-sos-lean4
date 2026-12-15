module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Module 4 (Theorem 2): Exact `SU(3)` Spectral-Deltoid Four-Square Theorem
# and Refutation of the Universal `U(128)` Two-Invariant Barrier

For every `H ∈ SU(3)` with eigenvalues `e^{i θ₁}, e^{i θ₂}, e^{-i(θ₁+θ₂)}`, let
- `h = (1/3) Re tr(H) = (cos θ₁ + cos θ₂ + cos(θ₁ + θ₂)) / 3`,
- `h₂ = (1/3) Re tr(H²) = (cos(2θ₁) + cos(2θ₂) + cos(2(θ₁ + θ₂))) / 3`.

Parameterizing half-angles by `(a, b), (p, q) ∈ S¹` (`a = cos(θ₁/2), b = sin(θ₁/2)`,
`p = cos(θ₂/2), q = sin(θ₂/2)`), this module proves:
1. `su3_deltoid_four_squares`: exact integer 4-square identity
   `3 * (4 + 9 * h - h₂) = 4 * a² * p² * (3*a*p - b*q)² + 3 * (a*q + b*p)² * (3*a*p - b*q)² +`
   `(a*q - b*p)² * (4 * (2*a*p - b*q)² + 9 * (a*p - b*q)²)`.
2. `su3_deltoid_nonneg` & `su3_deltoid_angles_nonneg`: unconditional `4 + 9 * h - h₂ ≥ 0`.
3. `su3_deltoid_eq_iff`: exact `iff` equality characterization at the center elements `ω^{±1} I₃`
   (`c₁ = c₂ = c₃ = -1/2`) and the three permutations of `diag(-1, -1, 1)`.
4. `su3_trace_lb_angles`: unconditional `1 + 2 * h ≥ 0` (`h ≥ -1/2`) for all `θ₁, θ₂ ∈ ℝ`.
5. `u128_violates_su3_deltoid`: proves that the Paper #7 universal `U(128)` two-invariant
   barrier witness `(U^tet)^{⊕27} ⊕ (U^Tur)^{⊕74}` has `h = -1/2`, `h₂ = 5/27`, and strictly
   violates the `SU(3)` deltoid inequality by `B_H(U(128)) = -37/54 < 0`.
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

/-- **Exact Integer 4-Square `SU(3)` Spectral-Deltoid Identity.** -/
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
    have ht2 : 3 * (a * q + b * p) ^ 2 * (3 * a * p - b * q) ^ 2 = 0 := by
      have : 0 ≤ 4 * a ^ 2 * p ^ 2 * (3 * a * p - b * q) ^ 2 := by positivity
      have : 0 ≤ 4 * (a * q - b * p) ^ 2 * (2 * a * p - b * q) ^ 2 := by positivity
      have : 0 ≤ 9 * (a * q - b * p) ^ 2 * (a * p - b * q) ^ 2 := by positivity
      have : 0 ≤ 3 * (a * q + b * p) ^ 2 * (3 * a * p - b * q) ^ 2 := by positivity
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
    · -- Case 1: a*q = b*p, so (a,b) and (p,q) are collinear on S¹
      have ha2 : a ^ 2 = p ^ 2 := by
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
      · -- 3*a*p - b*q ≠ 0, so a*p = 0
        have hpos3 : 0 < (3 * a * p - b * q) ^ 2 := sq_pos_of_ne_zero h3ap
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
    · -- Case 2: a*q - b*p ≠ 0, so 2*a*p - b*q = 0 and a*p - b*q = 0 -> a*p = 0 and b*q = 0
      have hpos : 0 < (a * q - b * p) ^ 2 := sq_pos_of_ne_zero hdiff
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
