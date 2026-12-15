module
public import Envelope8.SU3Deltoid
public import Envelope8.SU3BarrierBreak

/-!
# Module 7 (End-to-End Matrix-Level 4D `SU(3)` Bridge)

Connects the matrix-level `SU(3)` spectral-deltoid and trace lower-bound theorems
(`su3_matrix_deltoid_nonneg`, `su3_matrix_trace_lb` in `SU3Deltoid.lean`) through
`cell_hex_linear_of_pointwise` (`Word5Algebra.lean`) directly into `four_cell_su3_floor_breaks_u128`
(`SU3BarrierBreak.lean`), yielding `four_cell_su3_matrix_floor_breaks_u128` with **ZERO**
external `hBH` or `hCH` hypotheses: the ONLY link assumptions are `U v μ ∈ SU(3)`!
-/

@[expose] public noncomputable section

namespace Envelope8

lemma orientLink4_in_SU3 (U : V4 → Fin 4 → Matrix (Fin 3) (Fin 3) ℂ)
    (hU : ∀ v μ, U v μ * star (U v μ) = 1 ∧ star (U v μ) * U v μ = 1 ∧ (U v μ).det = 1)
    (v : V4) (μ : Fin 4) :
    orientLink4 U v μ * star (orientLink4 U v μ) = 1 ∧
    star (orientLink4 U v μ) * orientLink4 U v μ = 1 ∧
    (orientLink4 U v μ).det = 1 := by
  unfold orientLink4
  cases hv : v μ
  · simp [hU v μ]
  · simp only [Bool.true_eq_false, ↓reduceIte, star_star]
    refine ⟨(hU (flipBit4 v μ) μ).2.1, (hU (flipBit4 v μ) μ).1, ?_⟩
    rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, (hU (flipBit4 v μ) μ).2.2, star_one]

lemma mul_in_SU3 {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : A * star A = 1 ∧ star A * A = 1 ∧ A.det = 1)
    (hB : B * star B = 1 ∧ star B * B = 1 ∧ B.det = 1) :
    (A * B) * star (A * B) = 1 ∧ star (A * B) * (A * B) = 1 ∧ (A * B).det = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B (star B), hB.1, Matrix.one_mul, hA.1]
  · rw [star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star A) A, hA.2.1, Matrix.one_mul, hB.2.1]
  · rw [Matrix.det_mul, hA.2.2, hB.2.2, one_mul]

lemma hexHolonomy4_in_SU3 (U : V4 → Fin 4 → Matrix (Fin 3) (Fin 3) ℂ)
    (hU : ∀ v μ, U v μ * star (U v μ) = 1 ∧ star (U v μ) * U v μ = 1 ∧ (U v μ).det = 1)
    (v : V4) (i j k : Fin 4) :
    hexHolonomy4 U v i j k * star (hexHolonomy4 U v i j k) = 1 ∧
    star (hexHolonomy4 U v i j k) * hexHolonomy4 U v i j k = 1 ∧
    (hexHolonomy4 U v i j k).det = 1 := by
  unfold hexHolonomy4
  exact mul_in_SU3
    (mul_in_SU3
      (mul_in_SU3
        (mul_in_SU3
          (mul_in_SU3 (orientLink4_in_SU3 U hU _ _) (orientLink4_in_SU3 U hU _ _))
          (orientLink4_in_SU3 U hU _ _))
        (orientLink4_in_SU3 U hU _ _))
      (orientLink4_in_SU3 U hU _ _))
    (orientLink4_in_SU3 U hU _ _)

/-- **Cell-level `SU(3)` Deltoid Transfer (`B_H ≥ 0`) directly from `U v μ ∈ SU(3)`.** -/
theorem four_cell_su3_deltoid_nonneg (U : V4 → Fin 4 → Matrix (Fin 3) (Fin 3) ℂ)
    (hU : ∀ v μ, U v μ * star (U v μ) = 1 ∧ star (U v μ) * U v μ = 1 ∧ (U v μ).det = 1) :
    0 ≤ 4 + 9 * cellHexMean4 U - cellHexSqMean4 U := by
  have h := cell_hex_linear_of_pointwise (by norm_num : 0 < 3) U 4 9 (-1) fun v i j k _ _ _ => by
    have hH := hexHolonomy4_in_SU3 U hU v i j k
    have hd := su3_matrix_deltoid_nonneg (hexHolonomy4 U v i j k) hH.2.1 hH.2.2
    push_cast; linarith
  linarith

/-- **Cell-level `SU(3)` Trace Lower Bound Transfer (`C_H ≥ 0`) directly from `U v μ ∈ SU(3)`.** -/
theorem four_cell_su3_trace_lb (U : V4 → Fin 4 → Matrix (Fin 3) (Fin 3) ℂ)
    (hU : ∀ v μ, U v μ * star (U v μ) = 1 ∧ star (U v μ) * U v μ = 1 ∧ (U v μ).det = 1) :
    0 ≤ 1 + 2 * cellHexMean4 U := by
  have h := cell_hex_linear_of_pointwise (by norm_num : 0 < 3) U 1 2 0 fun v i j k _ _ _ => by
    have hH := hexHolonomy4_in_SU3 U hU v i j k
    have ht := su3_matrix_trace_lb (hexHolonomy4 U v i j k) hH.2.1 hH.2.2
    push_cast; linarith
  linarith

/-- **TRUE End-to-End Matrix-Level 4D Pure `SU(3)` Floor on `[0,1]^4` (`> -10.10`):**
    Assumes ONLY `U v μ ∈ SU(3)` (`U * U* = 1`, `U* * U = 1`, `det U = 1`) and `Pstar ≥ 0`!
    Internally proves `B_H ≥ 0` and `C_H ≥ 0` from the `SU(3)` link matrices via
    `su3_matrix_deltoid_nonneg`, `su3_matrix_trace_lb`, and `cell_hex_linear_of_pointwise`,
    then invokes `four_cell_su3_floor_breaks_u128`. -/
theorem four_cell_su3_matrix_floor_breaks_u128
    (U : V4 → Fin 4 → Matrix (Fin 3) (Fin 3) ℂ)
    (hU : ∀ v μ, U v μ * star (U v μ) = 1 ∧ star (U v μ) * U v μ = 1 ∧ (U v μ).det = 1)
    (Pstar : ℝ) (hP : 0 ≤ Pstar) :
    -(235611720179 : ℝ) / 23328000000 ≤
      4 * (4 * (1 - cellPlaqMean4 U ^ 3) - cellShBar4 U) + Pstar :=
  four_cell_su3_floor_breaks_u128 (by norm_num : 0 < 3) U
    (fun v μ => ⟨(hU v μ).1, (hU v μ).2.1⟩)
    (four_cell_su3_deltoid_nonneg U hU)
    (four_cell_su3_trace_lb U hU)
    Pstar hP

end Envelope8
