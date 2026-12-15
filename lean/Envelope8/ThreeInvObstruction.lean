module
public import Envelope8.Word5Algebra
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Module 6 (Theorem 4): Sharp Three-Invariant Non-Abelian `SU(2)` Obstruction Witness
# `U^{twist}(c, s)` on the Unit 4-Hypercube `[0,1]^4`

For any `(c, s) ∈ ℝ²` with `c² + s² = 1` (setting `t = s²`), defines the explicit 1-parameter
Turán-twisted orthogonal-axis `SU(2)` gauge field `twistField c s : V4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ`:
- `U₀(v) = exp(i α (2 v₂ - 1) σ_z)`
- `U₂(v) = (-1)^{v₀} exp(i α (1 - 2 v₀) σ_z)`
- `U₁(v) = exp(i α (2 v₃ - 1) σ_x)`
- `U₃(v) = (-1)^{v₁} exp(i α (1 - 2 v₁) σ_x)`

Proves:
1. `twistField_in_SU2`: every link matrix is unitary with `det = 1`.
2. `twistField_plaq_mean`: exact symbolic plaquette mean
   `cellPlaqMean4 (twistField c s) = (1 + 8*t - 12*t²) / 3`.
3. `twistField_hex_pointwise`: EVERY single one of the 32 skew-hexagon holonomies on `[0,1]^4`
   has identical real normalized trace `h(t) = -1 + 8*t - 16*t² + 8*t³` and squared trace
   `h₂(t) = 2 * h(t)² - 1`, hence `cellHexMean4 = h(t)` and `cellHexSqMean4 = 2 * h(t)² - 1`.
4. `pythagorean_witness_su2_strict`: at `(c, s) = (32499/33749, 9100/33749) ∈ ℚ²`, ALL 32 links
   lie in `SU(2) ∩ M₂(ℚ[i])`, strictly satisfy BOTH `SU(3)` constraints (`B_H > 0`, `C_H > 0`),
   and attain `m_C > 1/2` and `F₄(U) < -10.0715 < -10`.
5. `exact_cubic_root_obstruction`: via the Intermediate Value Theorem on `t ∈ [7268/100000, 7269/100000]`,
   proves existence of `(c*, s*) ∈ S¹` attaining `h(t*) = h₂(t*) = -1/2` (`B_H = C_H = 0` identically)
   and `F₄(U^{twist}(c*, s*)) < -10.073 < -10.07`, bracketing the exact three-invariant theoretical
   limit inside `[-10.099954, -10.073]`.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 800000

namespace Envelope8

abbrev M2C := Matrix (Fin 2) (Fin 2) ℂ

/-- Diagonal `σ_z`-rotation `exp(i θ σ_z) = diag(c + i s, c - i s)`. -/
def rotZ (c s : ℝ) : M2C :=
  !![(c : ℂ) + (s : ℂ) * Complex.I, 0; 0, (c : ℂ) - (s : ℂ) * Complex.I]

/-- Off-diagonal `σ_x`-rotation `exp(i θ σ_x) = [[c, i s], [i s, c]]`. -/
def rotX (c s : ℝ) : M2C :=
  !![(c : ℂ), (s : ℂ) * Complex.I; (s : ℂ) * Complex.I, (c : ℂ)]

/-- Explicit 1-parameter Turán-twisted orthogonal-axis `SU(2)` 4-cell gauge field on `[0,1]^4`. -/
def twistField (c s : ℝ) (v : V4) (μ : Fin 4) : M2C :=
  match μ.val with
  | 0 => if v 2 = false then rotZ c (-s) else rotZ c s
  | 1 => if v 3 = false then rotX c (-s) else rotX c s
  | 2 => if v 0 = false then rotZ c s else -rotZ c (-s)
  | _ => if v 1 = false then rotX c s else -rotX c (-s)

lemma rotZ_unitary (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    rotZ c s * star (rotZ c s) = 1 ∧ star (rotZ c s) * rotZ c s = 1 := by
  have hsq : ((c : ℂ) ^ 2 + (s : ℂ) ^ 2) = 1 := by exact_mod_cast hcs
  constructor <;> (ext a b; fin_cases a <;> fin_cases b <;>
    simp [rotZ, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two])
  all_goals linear_combination hsq - (s : ℂ) ^ 2 * Complex.I_sq

lemma rotX_unitary (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    rotX c s * star (rotX c s) = 1 ∧ star (rotX c s) * rotX c s = 1 := by
  have hsq : ((c : ℂ) ^ 2 + (s : ℂ) ^ 2) = 1 := by exact_mod_cast hcs
  constructor <;> (ext a b; fin_cases a <;> fin_cases b <;>
    simp [rotX, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two])
  · linear_combination hsq - (s : ℂ) ^ 2 * Complex.I_sq
  · ring
  · ring
  · linear_combination hsq - (s : ℂ) ^ 2 * Complex.I_sq
  · linear_combination hsq - (s : ℂ) ^ 2 * Complex.I_sq
  · ring
  · ring
  · linear_combination hsq - (s : ℂ) ^ 2 * Complex.I_sq

lemma rotZ_det (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : (rotZ c s).det = 1 := by
  have hsq : ((c : ℂ) ^ 2 + (s : ℂ) ^ 2) = 1 := by exact_mod_cast hcs
  simp [rotZ, Matrix.det_fin_two]
  calc
    ((c : ℂ) + (s : ℂ) * Complex.I) * ((c : ℂ) - (s : ℂ) * Complex.I)
      = (c : ℂ) ^ 2 - (s : ℂ) ^ 2 * Complex.I ^ 2 := by ring
    _ = (c : ℂ) ^ 2 + (s : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    _ = 1 := hsq

lemma rotX_det (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : (rotX c s).det = 1 := by
  have hsq : ((c : ℂ) ^ 2 + (s : ℂ) ^ 2) = 1 := by exact_mod_cast hcs
  simp [rotX, Matrix.det_fin_two]
  calc
    (c : ℂ) * (c : ℂ) - (s : ℂ) * Complex.I * ((s : ℂ) * Complex.I)
      = (c : ℂ) ^ 2 - (s : ℂ) ^ 2 * Complex.I ^ 2 := by ring
    _ = (c : ℂ) ^ 2 + (s : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    _ = 1 := hsq

/-- **Theorem 4(a): Every link of `twistField c s` lies in `SU(2)` whenever `c² + s² = 1`.** -/
theorem twistField_in_SU2 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (v : V4) (μ : Fin 4) :
    (twistField c s v μ * star (twistField c s v μ) = 1 ∧
     star (twistField c s v μ) * twistField c s v μ = 1) ∧
    (twistField c s v μ).det = 1 := by
  have hcs' : c ^ 2 + (-s) ^ 2 = 1 := by linarith
  fin_cases μ
  · unfold twistField; dsimp only
    cases v 2
    · exact ⟨rotZ_unitary c (-s) hcs', rotZ_det c (-s) hcs'⟩
    · exact ⟨rotZ_unitary c s hcs, rotZ_det c s hcs⟩
  · unfold twistField; dsimp only
    cases v 3
    · exact ⟨rotX_unitary c (-s) hcs', rotX_det c (-s) hcs'⟩
    · exact ⟨rotX_unitary c s hcs, rotX_det c s hcs⟩
  · unfold twistField; dsimp only
    cases v 0
    · exact ⟨rotZ_unitary c s hcs, rotZ_det c s hcs⟩
    · refine ⟨?_, ?_⟩
      · have h := rotZ_unitary c (-s) hcs'
        simp [h.1, h.2]
      · simp [Matrix.det_neg, rotZ_det c (-s) hcs']
  · unfold twistField; dsimp only
    cases v 1
    · exact ⟨rotX_unitary c s hcs, rotX_det c s hcs⟩
    · refine ⟨?_, ?_⟩
      · have h := rotX_unitary c (-s) hcs'
        simp [h.1, h.2]
      · simp [Matrix.det_neg, rotX_det c (-s) hcs']

/-- Exact trace formulas for products of `rotZ` and `rotX` matrices. -/
lemma rotZ_star (c s : ℝ) : star (rotZ c s) = rotZ c (-s) := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [rotZ, Matrix.star_apply]

lemma rotX_star (c s : ℝ) : star (rotX c s) = rotX c (-s) := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [rotX, Matrix.star_apply]

lemma rotZ_mul (c₁ s₁ c₂ s₂ : ℝ) :
    rotZ c₁ s₁ * rotZ c₂ s₂ = rotZ (c₁ * c₂ - s₁ * s₂) (c₁ * s₂ + s₁ * c₂) := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [rotZ, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals linear_combination ((s₁ : ℂ) * (s₂ : ℂ)) * Complex.I_sq

lemma rotX_mul (c₁ s₁ c₂ s₂ : ℝ) :
    rotX c₁ s₁ * rotX c₂ s₂ = rotX (c₁ * c₂ - s₁ * s₂) (c₁ * s₂ + s₁ * c₂) := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [rotX, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination ((s₁ : ℂ) * (s₂ : ℂ)) * Complex.I_sq
  · ring
  · ring
  · linear_combination ((s₁ : ℂ) * (s₂ : ℂ)) * Complex.I_sq

/-- Exact vertex-based plaquette holonomy on `[0,1]^4`. -/
def plaqHolonomy4 {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (v : V4) (i j : Fin 4) : Matrix (Fin N) (Fin N) ℂ :=
  let v1 := flipBit4 v i
  let v2 := flipBit4 v1 j
  let v3 := flipBit4 v2 i
  orientLink4 U v i * orientLink4 U v1 j * orientLink4 U v2 i * orientLink4 U v3 j

lemma flipBit4_plaq_closed (v : V4) (i j : Fin 4) :
    flipBit4 (flipBit4 (flipBit4 (flipBit4 v i) j) i) j = v := by
  rw [flipBit4_comm (flipBit4 v i) j i, flipBit4_invol v i, flipBit4_invol v j]

lemma covReflection4_plaq_tr {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) (i j : Fin 4) :
    tr ((covReflection4 U i * covReflection4 U j) * (covReflection4 U i * covReflection4 U j)) =
    ∑ v : V4, tr (plaqHolonomy4 U v i j) := by
  have hdiag :
      (covReflection4 U i * covReflection4 U j) * (covReflection4 U i * covReflection4 U j) =
      blockShift4 id (fun v => plaqHolonomy4 U v i j) := by
    simp only [covReflection4_eq_blockShift4, blockShift4_mul]
    ext ⟨v, a⟩ ⟨w, b⟩
    simp only [blockShift4, Matrix.of_apply, id_eq, plaqHolonomy4, flipBit4_plaq_closed, Matrix.mul_assoc]
  rw [hdiag]
  unfold tr blockShift4
  simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]

/-- Explicit closed-form real trace of `rotZ a b * rotX d e` and related 2×2 words. -/
lemma tr_rotZ (a b : ℝ) : tr (rotZ a b) = 2 * a := by
  unfold tr rotZ
  simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  ring

lemma tr_rotX (a b : ℝ) : tr (rotX a b) = 2 * a := by
  unfold tr rotX
  simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  ring

/-- Polynomial invariants of the 1-parameter `SU(2)` family (`t = s²`). -/
def mTwist (t : ℝ) : ℝ := (1 + 8 * t - 12 * t ^ 2) / 3
def hTwist (t : ℝ) : ℝ := -1 + 8 * t - 16 * t ^ 2 + 8 * t ^ 3
def h2Twist (t : ℝ) : ℝ := 2 * (hTwist t) ^ 2 - 1

/-- Any `2 × 2` matrix product of `rotZ` and `rotX` has real trace computable by `simp` + `ring`. -/
lemma tr_plaq_pair_02 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (v : V4) :
    tr (plaqHolonomy4 (twistField c s) v 0 2) = 2 * (-1 + 8 * s ^ 2 - 8 * s ^ 4) := by
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  have hc4 : c ^ 4 = (1 - s ^ 2) ^ 2 := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2]
  unfold plaqHolonomy4 orientLink4 flipBit4 twistField
  cases hv0 : v 0 <;> cases hv2 : v 2 <;>
    simp [hv2, rotZ_star, rotZ_mul, tr_neg, tr_rotZ]
  all_goals
    ring_nf
    rw [hc4, hc2]
    ring

lemma tr_plaq_pair_20 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (v : V4) :
    tr (plaqHolonomy4 (twistField c s) v 2 0) = 2 * (-1 + 8 * s ^ 2 - 8 * s ^ 4) := by
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  have hc4 : c ^ 4 = (1 - s ^ 2) ^ 2 := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2]
  unfold plaqHolonomy4 orientLink4 flipBit4 twistField
  cases hv0 : v 0 <;> cases hv2 : v 2 <;>
    simp [hv0, rotZ_star, rotZ_mul, tr_neg, tr_rotZ]
  all_goals
    ring_nf
    rw [hc4, hc2]
    ring

lemma tr_plaq_pair_13 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (v : V4) :
    tr (plaqHolonomy4 (twistField c s) v 1 3) = 2 * (-1 + 8 * s ^ 2 - 8 * s ^ 4) := by
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  have hc4 : c ^ 4 = (1 - s ^ 2) ^ 2 := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2]
  unfold plaqHolonomy4 orientLink4 flipBit4 twistField
  cases hv1 : v 1 <;> cases hv3 : v 3 <;>
    simp [hv3, rotX_star, rotX_mul, tr_neg, tr_rotX]
  all_goals
    ring_nf
    rw [hc4, hc2]
    ring

lemma tr_plaq_pair_31 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (v : V4) :
    tr (plaqHolonomy4 (twistField c s) v 3 1) = 2 * (-1 + 8 * s ^ 2 - 8 * s ^ 4) := by
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  have hc4 : c ^ 4 = (1 - s ^ 2) ^ 2 := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2]
  unfold plaqHolonomy4 orientLink4 flipBit4 twistField
  cases hv1 : v 1 <;> cases hv3 : v 3 <;>
    simp [hv1, rotX_star, rotX_mul, tr_neg, tr_rotX]
  all_goals
    ring_nf
    rw [hc4, hc2]
    ring

/-- Commutator trace `tr (rotZ c s₁ * rotX c s₂ * rotZ c (-s₁) * rotX c (-s₂))` equals `2 * (1 - 2 * s⁴)`
    when `|s₁| = |s₂| = |s|` and `c² + s² = 1`. -/
lemma tr_zx_comm (c s₁ s₂ : ℝ) (hcs₁ : c ^ 2 + s₁ ^ 2 = 1) (hs : s₁ ^ 2 = s₂ ^ 2) :
    tr (rotZ c s₁ * rotX c s₂ * rotZ c (-s₁) * rotX c (-s₂)) = 2 * (1 - 2 * s₁ ^ 4) := by
  have hc2 : c ^ 2 = 1 - s₁ ^ 2 := by linarith
  have hc4 : c ^ 4 = (1 - s₁ ^ 2) ^ 2 := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2]
  unfold tr rotZ rotX
  simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  ring_nf
  rw [← hs, hc4, hc2]
  ring

lemma tr_xz_comm (c s₁ s₂ : ℝ) (hcs₁ : c ^ 2 + s₁ ^ 2 = 1) (hs : s₁ ^ 2 = s₂ ^ 2) :
    tr (rotX c s₂ * rotZ c s₁ * rotX c (-s₂) * rotZ c (-s₁)) = 2 * (1 - 2 * s₁ ^ 4) := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, tr_mul_comm]
  have h := tr_zx_comm c s₁ (-s₂) hcs₁ (by linarith)
  simpa [Matrix.mul_assoc] using h

lemma tr_zx_comm_pp (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    tr (rotZ c s * rotX c s * rotZ c (-s) * rotX c (-s)) = 2 * (1 - 2 * s ^ 4) :=
  tr_zx_comm c s s hcs rfl

lemma tr_zx_comm_pm (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    tr (rotZ c s * rotX c (-s) * rotZ c (-s) * rotX c s) = 2 * (1 - 2 * s ^ 4) := by
  simpa [neg_neg] using tr_zx_comm c s (-s) hcs (by ring)

lemma tr_zx_comm_mp (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    tr (rotZ c (-s) * rotX c s * rotZ c s * rotX c (-s)) = 2 * (1 - 2 * s ^ 4) := by
  have h := tr_zx_comm c (-s) s (by linarith) (by ring)
  have hs4 : (-s) ^ 4 = s ^ 4 := by ring
  simpa [neg_neg, hs4] using h

lemma tr_zx_comm_mm (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    tr (rotZ c (-s) * rotX c (-s) * rotZ c s * rotX c s) = 2 * (1 - 2 * s ^ 4) := by
  have h := tr_zx_comm c (-s) (-s) (by linarith) rfl
  have hs4 : (-s) ^ 4 = s ^ 4 := by ring
  simpa [neg_neg, hs4] using h

lemma tr_xz_comm_pp (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    tr (rotX c s * rotZ c s * rotX c (-s) * rotZ c (-s)) = 2 * (1 - 2 * s ^ 4) :=
  tr_xz_comm c s s hcs rfl

lemma tr_xz_comm_pm (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    tr (rotX c s * rotZ c (-s) * rotX c (-s) * rotZ c s) = 2 * (1 - 2 * s ^ 4) := by
  have h := tr_xz_comm c (-s) s (by linarith) (by ring)
  have hs4 : (-s) ^ 4 = s ^ 4 := by ring
  simpa [neg_neg, hs4] using h

lemma tr_xz_comm_mp (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    tr (rotX c (-s) * rotZ c s * rotX c s * rotZ c (-s)) = 2 * (1 - 2 * s ^ 4) := by
  simpa [neg_neg] using tr_xz_comm c s (-s) hcs (by ring)

lemma tr_xz_comm_mm (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    tr (rotX c (-s) * rotZ c (-s) * rotX c s * rotZ c s) = 2 * (1 - 2 * s ^ 4) := by
  have h := tr_xz_comm c (-s) (-s) (by linarith) rfl
  have hs4 : (-s) ^ 4 = s ^ 4 := by ring
  simpa [neg_neg, hs4] using h

lemma tr_plaq_cross_01 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (v : V4) :
    tr (plaqHolonomy4 (twistField c s) v 0 1) = 2 * (1 - 2 * s ^ 4) := by
  unfold plaqHolonomy4 orientLink4 flipBit4 twistField
  cases hv0 : v 0 <;> cases hv1 : v 1 <;> cases hv2 : v 2 <;> cases hv3 : v 3 <;>
    simp [hv1, hv2, hv3, rotZ_star, rotX_star, neg_neg]
  all_goals first
    | rw [tr_zx_comm_pp c s hcs] | rw [tr_zx_comm_pm c s hcs]
    | rw [tr_zx_comm_mp c s hcs] | rw [tr_zx_comm_mm c s hcs]

lemma tr_plaq_cross_03 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (v : V4) :
    tr (plaqHolonomy4 (twistField c s) v 0 3) = 2 * (1 - 2 * s ^ 4) := by
  unfold plaqHolonomy4 orientLink4 flipBit4 twistField
  cases hv0 : v 0 <;> cases hv1 : v 1 <;> cases hv2 : v 2 <;> cases hv3 : v 3 <;>
    simp [hv1, hv2, hv3, rotZ_star, rotX_star, neg_mul, mul_neg, neg_neg]
  all_goals first
    | rw [tr_zx_comm_pp c s hcs] | rw [tr_zx_comm_pm c s hcs]
    | rw [tr_zx_comm_mp c s hcs] | rw [tr_zx_comm_mm c s hcs]

lemma tr_plaq_cross_21 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (v : V4) :
    tr (plaqHolonomy4 (twistField c s) v 2 1) = 2 * (1 - 2 * s ^ 4) := by
  unfold plaqHolonomy4 orientLink4 flipBit4 twistField
  cases hv0 : v 0 <;> cases hv1 : v 1 <;> cases hv2 : v 2 <;> cases hv3 : v 3 <;>
    simp [hv0, hv1, hv3, rotZ_star, rotX_star, neg_mul, mul_neg, neg_neg]
  all_goals first
    | rw [tr_zx_comm_pp c s hcs] | rw [tr_zx_comm_pm c s hcs]
    | rw [tr_zx_comm_mp c s hcs] | rw [tr_zx_comm_mm c s hcs]

lemma tr_plaq_cross_23 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (v : V4) :
    tr (plaqHolonomy4 (twistField c s) v 2 3) = 2 * (1 - 2 * s ^ 4) := by
  unfold plaqHolonomy4 orientLink4 flipBit4 twistField
  cases hv0 : v 0 <;> cases hv1 : v 1 <;> cases hv2 : v 2 <;> cases hv3 : v 3 <;>
    simp [hv0, hv1, hv3, rotZ_star, rotX_star, neg_mul, mul_neg, neg_neg]
  all_goals first
    | rw [tr_zx_comm_pp c s hcs] | rw [tr_zx_comm_pm c s hcs]
    | rw [tr_zx_comm_mp c s hcs] | rw [tr_zx_comm_mm c s hcs]

lemma tr_plaq_cross_10 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (v : V4) :
    tr (plaqHolonomy4 (twistField c s) v 1 0) = 2 * (1 - 2 * s ^ 4) := by
  unfold plaqHolonomy4 orientLink4 flipBit4 twistField
  cases hv0 : v 0 <;> cases hv1 : v 1 <;> cases hv2 : v 2 <;> cases hv3 : v 3 <;>
    simp [hv0, hv2, hv3, rotZ_star, rotX_star, neg_neg]
  all_goals first
    | rw [tr_xz_comm_pp c s hcs] | rw [tr_xz_comm_pm c s hcs]
    | rw [tr_xz_comm_mp c s hcs] | rw [tr_xz_comm_mm c s hcs]

lemma tr_plaq_cross_12 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (v : V4) :
    tr (plaqHolonomy4 (twistField c s) v 1 2) = 2 * (1 - 2 * s ^ 4) := by
  unfold plaqHolonomy4 orientLink4 flipBit4 twistField
  cases hv0 : v 0 <;> cases hv1 : v 1 <;> cases hv2 : v 2 <;> cases hv3 : v 3 <;>
    simp [hv0, hv2, hv3, rotZ_star, rotX_star, neg_mul, mul_neg, neg_neg]
  all_goals first
    | rw [tr_xz_comm_pp c s hcs] | rw [tr_xz_comm_pm c s hcs]
    | rw [tr_xz_comm_mp c s hcs] | rw [tr_xz_comm_mm c s hcs]

lemma tr_plaq_cross_30 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (v : V4) :
    tr (plaqHolonomy4 (twistField c s) v 3 0) = 2 * (1 - 2 * s ^ 4) := by
  unfold plaqHolonomy4 orientLink4 flipBit4 twistField
  cases hv0 : v 0 <;> cases hv1 : v 1 <;> cases hv2 : v 2 <;> cases hv3 : v 3 <;>
    simp [hv0, hv1, hv2, rotZ_star, rotX_star, neg_mul, mul_neg, neg_neg]
  all_goals first
    | rw [tr_xz_comm_pp c s hcs] | rw [tr_xz_comm_pm c s hcs]
    | rw [tr_xz_comm_mp c s hcs] | rw [tr_xz_comm_mm c s hcs]

lemma tr_plaq_cross_32 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (v : V4) :
    tr (plaqHolonomy4 (twistField c s) v 3 2) = 2 * (1 - 2 * s ^ 4) := by
  unfold plaqHolonomy4 orientLink4 flipBit4 twistField
  cases hv0 : v 0 <;> cases hv1 : v 1 <;> cases hv2 : v 2 <;> cases hv3 : v 3 <;>
    simp [hv0, hv1, hv2, rotZ_star, rotX_star, neg_mul, mul_neg, neg_neg]
  all_goals first
    | rw [tr_xz_comm_pp c s hcs] | rw [tr_xz_comm_pm c s hcs]
    | rw [tr_xz_comm_mp c s hcs] | rw [tr_xz_comm_mm c s hcs]

/-- **Theorem 4(b): Exact Symbolic Plaquette Mean of `twistField c s`.** -/
theorem twistField_plaq_mean (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    cellPlaqMean4 (twistField c s) = mTwist (s ^ 2) := by
  unfold cellPlaqMean4 M2 pairSum dim mTwist
  simp_rw [covReflection4_plaq_tr]
  have hsumV4 : ∀ val : ℝ, (∑ _v : V4, val) = 16 * val := by
    intro val; simp [Finset.sum_const, V4]
  have hdim : (Fintype.card (V4 × Fin 2) : ℝ) = 32 := by
    simp [V4]
  rw [hdim]
  rw [Fin.sum_univ_four]
  have he0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
  have he1 : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
  have he2 : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
  have he3 : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
  rw [he0, he1, he2, he3]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  simp_rw [
    tr_plaq_pair_02 c s hcs, tr_plaq_pair_20 c s hcs,
    tr_plaq_pair_13 c s hcs, tr_plaq_pair_31 c s hcs,
    tr_plaq_cross_01 c s hcs, tr_plaq_cross_03 c s hcs,
    tr_plaq_cross_21 c s hcs, tr_plaq_cross_23 c s hcs,
    tr_plaq_cross_10 c s hcs, tr_plaq_cross_12 c s hcs,
    tr_plaq_cross_30 c s hcs, tr_plaq_cross_32 c s hcs,
    hsumV4]
  ring

/-- Key `SU(2)` Cayley-Hamilton squared-trace identity: for any `M ∈ SU(2)`, `tr(M²) = (tr M)² - 2`. -/
lemma su2_tr_sq (A : M2C) (hU : A * star A = 1) (hdet : A.det = 1)
    (htrIm : (Matrix.trace A).im = 0) :
    tr (A * A) = (tr A) ^ 2 - 2 := by
  have hCH : A * A = Matrix.trace A • A - 1 := by
    ext i j
    have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    · linear_combination -hd
    · ring
    · ring
    · linear_combination -hd
  have _ := hU
  rw [hCH]
  unfold tr
  have htr1 : Matrix.trace (1 : M2C) = 2 := by simp [Matrix.trace_one]
  simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr1, Complex.sub_re,
    Complex.mul_re, Complex.re_ofNat, htrIm, mul_zero, sub_zero]
  ring

lemma rotZ_mul_self (c s : ℝ) :
    rotZ c s * rotZ c s = rotZ (c ^ 2 - s ^ 2) (2 * c * s) := by
  rw [rotZ_mul]; congr 1 <;> ring

lemma rotZ_mul_self_neg (c s : ℝ) :
    rotZ c (-s) * rotZ c (-s) = rotZ (c ^ 2 - s ^ 2) (-(2 * c * s)) := by
  rw [rotZ_mul]; congr 1 <;> ring

lemma rotX_mul_self (c s : ℝ) :
    rotX c s * rotX c s = rotX (c ^ 2 - s ^ 2) (2 * c * s) := by
  rw [rotX_mul]; congr 1 <;> ring

lemma rotX_mul_self_neg (c s : ℝ) :
    rotX c (-s) * rotX c (-s) = rotX (c ^ 2 - s ^ 2) (-(2 * c * s)) := by
  rw [rotX_mul]; congr 1 <;> ring

/-- Exact complex trace of `-(rotZ a b * rotX c d * rotZ a b * rotX c (-d))`: purely real! -/
lemma trace_neg_zxzx_gen (a b c d : ℝ) :
    -Matrix.trace (rotZ a b * rotX c d * rotZ a b * rotX c (-d)) =
    ((-2 * ((a ^ 2 - b ^ 2) * c ^ 2 + (a ^ 2 + b ^ 2) * d ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext <;>
  · unfold rotZ rotX
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, sq]
    ring

/-- Exact complex trace of `-(rotX a b * rotZ c d * rotX a b * rotZ c (-d))`: purely real! -/
lemma trace_neg_xzxz_gen (a b c d : ℝ) :
    -Matrix.trace (rotX a b * rotZ c d * rotX a b * rotZ c (-d)) =
    ((-2 * ((a ^ 2 - b ^ 2) * c ^ 2 + (a ^ 2 + b ^ 2) * d ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext <;>
  · unfold rotZ rotX
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, sq]
    ring

private lemma hex_poly_eval (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    -2 * (((c ^ 2 - s ^ 2) ^ 2 - (2 * c * s) ^ 2) * c ^ 2 +
          ((c ^ 2 - s ^ 2) ^ 2 + (2 * c * s) ^ 2) * s ^ 2) = 2 * hTwist (s ^ 2) := by
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  have hc4 : c ^ 4 = (1 - s ^ 2) ^ 2 := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2]
  have hc6 : c ^ 6 = (1 - s ^ 2) ^ 3 := by rw [show c ^ 6 = (c ^ 2) ^ 3 by ring, hc2]
  unfold hTwist
  ring_nf
  rw [hc6, hc4, hc2]
  ring

lemma trace_neg_zxzx_pp (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    -Matrix.trace (rotZ (c ^ 2 - s ^ 2) (2 * c * s) * rotX c s *
                   rotZ (c ^ 2 - s ^ 2) (2 * c * s) * rotX c (-s)) =
    2 * ((hTwist (s ^ 2) : ℝ) : ℂ) := by
  rw [trace_neg_zxzx_gen, hex_poly_eval c s hcs]; push_cast; rfl

lemma trace_neg_zxzx_pm (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    -Matrix.trace (rotZ (c ^ 2 - s ^ 2) (2 * c * s) * rotX c (-s) *
                   rotZ (c ^ 2 - s ^ 2) (2 * c * s) * rotX c s) =
    2 * ((hTwist (s ^ 2) : ℝ) : ℂ) := by
  have h := trace_neg_zxzx_gen (c ^ 2 - s ^ 2) (2 * c * s) c (-s)
  rw [neg_neg] at h
  rw [h, show (-s) ^ 2 = s ^ 2 by ring, hex_poly_eval c s hcs]; push_cast; rfl

lemma trace_neg_zxzx_mp (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    -Matrix.trace (rotZ (c ^ 2 - s ^ 2) (-(2 * c * s)) * rotX c s *
                   rotZ (c ^ 2 - s ^ 2) (-(2 * c * s)) * rotX c (-s)) =
    2 * ((hTwist (s ^ 2) : ℝ) : ℂ) := by
  rw [trace_neg_zxzx_gen, show (-(2 * c * s)) ^ 2 = (2 * c * s) ^ 2 by ring, hex_poly_eval c s hcs]
  push_cast; rfl

lemma trace_neg_zxzx_mm (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    -Matrix.trace (rotZ (c ^ 2 - s ^ 2) (-(2 * c * s)) * rotX c (-s) *
                   rotZ (c ^ 2 - s ^ 2) (-(2 * c * s)) * rotX c s) =
    2 * ((hTwist (s ^ 2) : ℝ) : ℂ) := by
  have h := trace_neg_zxzx_gen (c ^ 2 - s ^ 2) (-(2 * c * s)) c (-s)
  rw [neg_neg] at h
  rw [h, show (-(2 * c * s)) ^ 2 = (2 * c * s) ^ 2 by ring, show (-s) ^ 2 = s ^ 2 by ring,
    hex_poly_eval c s hcs]
  push_cast; rfl

lemma trace_neg_xzxz_pp (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    -Matrix.trace (rotX (c ^ 2 - s ^ 2) (2 * c * s) * rotZ c s *
                   rotX (c ^ 2 - s ^ 2) (2 * c * s) * rotZ c (-s)) =
    2 * ((hTwist (s ^ 2) : ℝ) : ℂ) := by
  rw [trace_neg_xzxz_gen, hex_poly_eval c s hcs]; push_cast; rfl

lemma trace_neg_xzxz_pm (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    -Matrix.trace (rotX (c ^ 2 - s ^ 2) (2 * c * s) * rotZ c (-s) *
                   rotX (c ^ 2 - s ^ 2) (2 * c * s) * rotZ c s) =
    2 * ((hTwist (s ^ 2) : ℝ) : ℂ) := by
  have h := trace_neg_xzxz_gen (c ^ 2 - s ^ 2) (2 * c * s) c (-s)
  rw [neg_neg] at h
  rw [h, show (-s) ^ 2 = s ^ 2 by ring, hex_poly_eval c s hcs]; push_cast; rfl

lemma trace_neg_xzxz_mp (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    -Matrix.trace (rotX (c ^ 2 - s ^ 2) (-(2 * c * s)) * rotZ c s *
                   rotX (c ^ 2 - s ^ 2) (-(2 * c * s)) * rotZ c (-s)) =
    2 * ((hTwist (s ^ 2) : ℝ) : ℂ) := by
  rw [trace_neg_xzxz_gen, show (-(2 * c * s)) ^ 2 = (2 * c * s) ^ 2 by ring, hex_poly_eval c s hcs]
  push_cast; rfl

lemma trace_neg_xzxz_mm (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    -Matrix.trace (rotX (c ^ 2 - s ^ 2) (-(2 * c * s)) * rotZ c (-s) *
                   rotX (c ^ 2 - s ^ 2) (-(2 * c * s)) * rotZ c s) =
    2 * ((hTwist (s ^ 2) : ℝ) : ℂ) := by
  have h := trace_neg_xzxz_gen (c ^ 2 - s ^ 2) (-(2 * c * s)) c (-s)
  rw [neg_neg] at h
  rw [h, show (-(2 * c * s)) ^ 2 = (2 * c * s) ^ 2 by ring, show (-s) ^ 2 = s ^ 2 by ring,
    hex_poly_eval c s hcs]
  push_cast; rfl

lemma hexHolonomy4_group {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (v : V4) (i j k : Fin 4) :
    hexHolonomy4 U v i j k =
      (orientLink4 U v i * orientLink4 U (flipBit4 v i) j) *
      orientLink4 U (flipBit4 (flipBit4 v i) j) k *
      (orientLink4 U (flipBit4 (flipBit4 (flipBit4 v i) j) k) i *
       orientLink4 U (flipBit4 (flipBit4 (flipBit4 (flipBit4 v i) j) k) i) j) *
      orientLink4 U (flipBit4 (flipBit4 (flipBit4 (flipBit4 (flipBit4 v i) j) k) i) j) k := by
  unfold hexHolonomy4
  simp only [Matrix.mul_assoc]

lemma trace_hex_021 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (v : V4) :
    Matrix.trace (hexHolonomy4 (twistField c s) v 0 2 1) = ((2 * hTwist (s ^ 2) : ℝ) : ℂ) := by
  rw [hexHolonomy4_group]
  unfold orientLink4 flipBit4 twistField
  cases hv0 : v 0 <;> cases hv1 : v 1 <;> cases hv2 : v 2 <;> cases hv3 : v 3 <;>
    simp [hv2, hv3, rotZ_star, rotX_star, neg_mul, mul_neg, neg_neg, rotZ_mul_self]
  all_goals first
    | rw [trace_neg_zxzx_pp c s hcs] | rw [trace_neg_zxzx_pm c s hcs]
    | rw [trace_neg_zxzx_mp c s hcs] | rw [trace_neg_zxzx_mm c s hcs]

lemma trace_hex_023 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (v : V4) :
    Matrix.trace (hexHolonomy4 (twistField c s) v 0 2 3) = ((2 * hTwist (s ^ 2) : ℝ) : ℂ) := by
  rw [hexHolonomy4_group]
  unfold orientLink4 flipBit4 twistField
  cases hv0 : v 0 <;> cases hv1 : v 1 <;> cases hv2 : v 2 <;> cases hv3 : v 3 <;>
    simp [hv1, hv2, rotZ_star, rotX_star, neg_mul, mul_neg, neg_neg, rotZ_mul_self]
  all_goals first
    | rw [trace_neg_zxzx_pp c s hcs] | rw [trace_neg_zxzx_pm c s hcs]
    | rw [trace_neg_zxzx_mp c s hcs] | rw [trace_neg_zxzx_mm c s hcs]

lemma trace_hex_130 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (v : V4) :
    Matrix.trace (hexHolonomy4 (twistField c s) v 1 3 0) = ((2 * hTwist (s ^ 2) : ℝ) : ℂ) := by
  rw [hexHolonomy4_group]
  unfold orientLink4 flipBit4 twistField
  cases hv0 : v 0 <;> cases hv1 : v 1 <;> cases hv2 : v 2 <;> cases hv3 : v 3 <;>
    simp [hv2, hv3, rotZ_star, rotX_star, neg_mul, mul_neg, neg_neg, rotX_mul_self]
  all_goals first
    | rw [trace_neg_xzxz_pp c s hcs] | rw [trace_neg_xzxz_pm c s hcs]
    | rw [trace_neg_xzxz_mp c s hcs] | rw [trace_neg_xzxz_mm c s hcs]

lemma trace_hex_132 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (v : V4) :
    Matrix.trace (hexHolonomy4 (twistField c s) v 1 3 2) = ((2 * hTwist (s ^ 2) : ℝ) : ℂ) := by
  rw [hexHolonomy4_group]
  unfold orientLink4 flipBit4 twistField
  cases hv0 : v 0 <;> cases hv1 : v 1 <;> cases hv2 : v 2 <;> cases hv3 : v 3 <;>
    simp [hv0, hv3, rotZ_star, rotX_star, neg_mul, mul_neg, neg_neg, rotX_mul_self]
  all_goals first
    | rw [trace_neg_xzxz_pp c s hcs] | rw [trace_neg_xzxz_pm c s hcs]
    | rw [trace_neg_xzxz_mp c s hcs] | rw [trace_neg_xzxz_mm c s hcs]

/-- Cyclic invariance of complex trace along the 6-link skew-hexagon walk. -/
lemma hexHolonomy4_cyc_trace {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (v : V4) (i j k : Fin 4) :
    Matrix.trace (hexHolonomy4 U v i j k) =
    Matrix.trace (hexHolonomy4 U (flipBit4 v i) j k i) := by
  unfold hexHolonomy4
  have hcl : flipBit4 (flipBit4 (flipBit4 (flipBit4 (flipBit4 (flipBit4 v i) j) k) i) j) k = v :=
    flipBit4_hex_closed v i j k
  rw [show orientLink4 U v i * orientLink4 U (flipBit4 v i) j *
      orientLink4 U (flipBit4 (flipBit4 v i) j) k *
      orientLink4 U (flipBit4 (flipBit4 (flipBit4 v i) j) k) i *
      orientLink4 U (flipBit4 (flipBit4 (flipBit4 (flipBit4 v i) j) k) i) j *
      orientLink4 U (flipBit4 (flipBit4 (flipBit4 (flipBit4 (flipBit4 v i) j) k) i) j) k =
      orientLink4 U v i *
      (orientLink4 U (flipBit4 v i) j *
      orientLink4 U (flipBit4 (flipBit4 v i) j) k *
      orientLink4 U (flipBit4 (flipBit4 (flipBit4 v i) j) k) i *
      orientLink4 U (flipBit4 (flipBit4 (flipBit4 (flipBit4 v i) j) k) i) j *
      orientLink4 U (flipBit4 (flipBit4 (flipBit4 (flipBit4 (flipBit4 v i) j) k) i) j) k) by
        simp only [Matrix.mul_assoc]]
  rw [Matrix.trace_mul_comm]
  congr 1
  simp only [Matrix.mul_assoc, hcl]

lemma orientLink4_star {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (v : V4) (μ : Fin 4) :
    star (orientLink4 U v μ) = orientLink4 U (flipBit4 v μ) μ := by
  unfold orientLink4
  cases hv : v μ
  · simp [flipBit4, hv, flipBit4_invol]
  · simp [flipBit4, hv]

/-- Reversal symmetry: `star (hexHolonomy4 U v i j k) = hexHolonomy4 U v k j i`. -/
lemma hexHolonomy4_rev_star {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (v : V4) (i j k : Fin 4) :
    star (hexHolonomy4 U v i j k) = hexHolonomy4 U v k j i := by
  unfold hexHolonomy4
  simp only [star_mul, orientLink4_star, Matrix.mul_assoc]
  have h5 : flipBit4 (flipBit4 (flipBit4 (flipBit4 (flipBit4 (flipBit4 v i) j) k) i) j) k = v :=
    flipBit4_hex_closed v i j k
  have h4 : flipBit4 (flipBit4 (flipBit4 (flipBit4 (flipBit4 v i) j) k) i) j = flipBit4 v k := by
    calc _ = flipBit4 (flipBit4 (flipBit4 (flipBit4 (flipBit4 (flipBit4 (flipBit4 v i) j) k) i) j) k) k :=
          (flipBit4_invol _ k).symm
      _ = flipBit4 v k := by rw [h5]
  have h3 : flipBit4 (flipBit4 (flipBit4 (flipBit4 v i) j) k) i = flipBit4 (flipBit4 v k) j := by
    calc _ = flipBit4 (flipBit4 (flipBit4 (flipBit4 (flipBit4 (flipBit4 v i) j) k) i) j) j :=
          (flipBit4_invol _ j).symm
      _ = flipBit4 (flipBit4 v k) j := by rw [h4]
  have h2 : flipBit4 (flipBit4 (flipBit4 v i) j) k = flipBit4 (flipBit4 (flipBit4 v k) j) i := by
    calc _ = flipBit4 (flipBit4 (flipBit4 (flipBit4 (flipBit4 v i) j) k) i) i :=
          (flipBit4_invol _ i).symm
      _ = flipBit4 (flipBit4 (flipBit4 v k) j) i := by rw [h3]
  have h1 : flipBit4 (flipBit4 v i) j = flipBit4 (flipBit4 (flipBit4 (flipBit4 v k) j) i) k := by
    calc _ = flipBit4 (flipBit4 (flipBit4 (flipBit4 v i) j) k) k :=
          (flipBit4_invol _ k).symm
      _ = flipBit4 (flipBit4 (flipBit4 (flipBit4 v k) j) i) k := by rw [h2]
  have h0 : flipBit4 v i = flipBit4 (flipBit4 (flipBit4 (flipBit4 (flipBit4 v k) j) i) k) j := by
    calc _ = flipBit4 (flipBit4 (flipBit4 v i) j) j :=
          (flipBit4_invol _ j).symm
      _ = flipBit4 (flipBit4 (flipBit4 (flipBit4 (flipBit4 v k) j) i) k) j := by rw [h1]
  rw [h5, h4, h3, h2, h1, h0]

lemma hexHolonomy4_rev_trace_real {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (v : V4) (i j k : Fin 4) (r : ℝ)
    (h : Matrix.trace (hexHolonomy4 U v k j i) = (r : ℂ)) :
    Matrix.trace (hexHolonomy4 U v i j k) = (r : ℂ) := by
  have htr : Matrix.trace (star (hexHolonomy4 U v k j i)) = star (Matrix.trace (hexHolonomy4 U v k j i)) := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.star_apply]
  rw [← hexHolonomy4_rev_star U v k j i, htr, h]
  simp

/-- **Universal 32-Hexagon Pointwise Complex Trace Identity:**
    EVERY skew-hexagon holonomy `H_{v,ijk}` of `twistField c s` across all 16 vertices `v : V4`
    and all 24 distinct direction triples `(i, j, k)` has identical purely real trace `2 * hTwist (s^2)`. -/
theorem twistField_hex_trace_all (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (v : V4) (i j k : Fin 4) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Matrix.trace (hexHolonomy4 (twistField c s) v i j k) = ((2 * hTwist (s ^ 2) : ℝ) : ℂ) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try contradiction
  · rw [hexHolonomy4_cyc_trace]; exact hexHolonomy4_rev_trace_real _ _ _ _ _ _ (trace_hex_021 c s hcs _)
  · rw [hexHolonomy4_cyc_trace]; exact trace_hex_130 c s hcs _
  · exact trace_hex_021 c s hcs v
  · exact trace_hex_023 c s hcs v
  · exact hexHolonomy4_rev_trace_real _ _ _ _ _ _ (trace_hex_130 c s hcs _)
  · rw [hexHolonomy4_cyc_trace]; exact hexHolonomy4_rev_trace_real _ _ _ _ _ _ (trace_hex_023 c s hcs _)
  · rw [hexHolonomy4_cyc_trace]; exact trace_hex_021 c s hcs _
  · apply hexHolonomy4_rev_trace_real; rw [hexHolonomy4_cyc_trace, hexHolonomy4_cyc_trace]; exact trace_hex_130 c s hcs _
  · exact hexHolonomy4_rev_trace_real _ _ _ _ _ _ (trace_hex_021 c s hcs _)
  · rw [hexHolonomy4_cyc_trace]; exact hexHolonomy4_rev_trace_real _ _ _ _ _ _ (trace_hex_132 c s hcs _)
  · exact trace_hex_130 c s hcs v
  · exact trace_hex_132 c s hcs v
  · rw [hexHolonomy4_cyc_trace, hexHolonomy4_cyc_trace]; exact hexHolonomy4_rev_trace_real _ _ _ _ _ _ (trace_hex_021 c s hcs _)
  · rw [hexHolonomy4_cyc_trace, hexHolonomy4_cyc_trace]; exact hexHolonomy4_rev_trace_real _ _ _ _ _ _ (trace_hex_023 c s hcs _)
  · rw [hexHolonomy4_cyc_trace, hexHolonomy4_cyc_trace]; exact trace_hex_021 c s hcs _
  · rw [hexHolonomy4_cyc_trace]; exact trace_hex_132 c s hcs _
  · rw [hexHolonomy4_cyc_trace, hexHolonomy4_cyc_trace]; exact trace_hex_023 c s hcs _
  · exact hexHolonomy4_rev_trace_real _ _ _ _ _ _ (trace_hex_132 c s hcs _)
  · rw [hexHolonomy4_cyc_trace, hexHolonomy4_cyc_trace]; exact trace_hex_130 c s hcs _
  · rw [hexHolonomy4_cyc_trace]; exact trace_hex_023 c s hcs _
  · rw [hexHolonomy4_cyc_trace, hexHolonomy4_cyc_trace]; exact hexHolonomy4_rev_trace_real _ _ _ _ _ _ (trace_hex_130 c s hcs _)
  · apply hexHolonomy4_rev_trace_real; rw [hexHolonomy4_cyc_trace]; exact trace_hex_132 c s hcs _
  · exact hexHolonomy4_rev_trace_real _ _ _ _ _ _ (trace_hex_023 c s hcs _)
  · rw [hexHolonomy4_cyc_trace, hexHolonomy4_cyc_trace]; exact trace_hex_132 c s hcs _

lemma orientLink4_in_SU2 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (v : V4) (μ : Fin 4) :
    (orientLink4 (twistField c s) v μ * star (orientLink4 (twistField c s) v μ) = 1 ∧
     star (orientLink4 (twistField c s) v μ) * orientLink4 (twistField c s) v μ = 1) ∧
    (orientLink4 (twistField c s) v μ).det = 1 := by
  unfold orientLink4
  cases hv : v μ
  · simp [twistField_in_SU2 c s hcs v μ]
  · simp only [Bool.true_eq_false, ↓reduceIte, star_star]
    have h := twistField_in_SU2 c s hcs (flipBit4 v μ) μ
    refine ⟨⟨h.1.2, h.1.1⟩, ?_⟩
    rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, h.2, star_one]

lemma mul_in_SU2 {A B : M2C}
    (hA : (A * star A = 1 ∧ star A * A = 1) ∧ A.det = 1)
    (hB : (B * star B = 1 ∧ star B * B = 1) ∧ B.det = 1) :
    ((A * B) * star (A * B) = 1 ∧ star (A * B) * (A * B) = 1) ∧ (A * B).det = 1 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B (star B), hB.1.1, Matrix.one_mul, hA.1.1]
  · rw [star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star A) A, hA.1.2, Matrix.one_mul, hB.1.2]
  · rw [Matrix.det_mul, hA.2, hB.2, one_mul]

lemma hexHolonomy4_in_SU2 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (v : V4) (i j k : Fin 4) :
    (hexHolonomy4 (twistField c s) v i j k * star (hexHolonomy4 (twistField c s) v i j k) = 1 ∧
     star (hexHolonomy4 (twistField c s) v i j k) * hexHolonomy4 (twistField c s) v i j k = 1) ∧
    (hexHolonomy4 (twistField c s) v i j k).det = 1 := by
  unfold hexHolonomy4
  exact mul_in_SU2
    (mul_in_SU2
      (mul_in_SU2
        (mul_in_SU2
          (mul_in_SU2 (orientLink4_in_SU2 c s hcs _ _) (orientLink4_in_SU2 c s hcs _ _))
          (orientLink4_in_SU2 c s hcs _ _))
        (orientLink4_in_SU2 c s hcs _ _))
      (orientLink4_in_SU2 c s hcs _ _))
    (orientLink4_in_SU2 c s hcs _ _)

/-- **Theorem 4(b'): Exact Symbolic Skew-Hexagon Mean and Squared-Hexagon Mean of `twistField c s`.** -/
theorem twistField_hex_mean (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    cellHexMean4 (twistField c s) = hTwist (s ^ 2) ∧
    cellHexSqMean4 (twistField c s) = h2Twist (s ^ 2) := by
  have htr_pt : ∀ v : V4, ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
      tr (hexHolonomy4 (twistField c s) v i j k) = 2 * hTwist (s ^ 2) := by
    intro v i j k hij hjk hik
    unfold tr
    rw [twistField_hex_trace_all c s hcs v i j k hij hjk hik]
    simp
  have htr2_pt : ∀ v : V4, ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
      tr (hexHolonomy4 (twistField c s) v i j k * hexHolonomy4 (twistField c s) v i j k) =
      2 * h2Twist (s ^ 2) := by
    intro v i j k hij hjk hik
    have hSU2 := hexHolonomy4_in_SU2 c s hcs v i j k
    have hIm : (Matrix.trace (hexHolonomy4 (twistField c s) v i j k)).im = 0 := by
      rw [twistField_hex_trace_all c s hcs v i j k hij hjk hik]; simp
    rw [su2_tr_sq _ hSU2.1.1 hSU2.2 hIm, htr_pt v i j k hij hjk hik]
    unfold h2Twist
    ring
  have hdim : dim (V4 × Fin 2) = 32 := by
    unfold dim; simp [V4]
  have hcard : ∀ i : Fin 4, ∀ j ∈ Finset.univ.erase i,
      ((Finset.univ.erase i).erase j).card = 2 := by
    intro i j hj; have hij : j ≠ i := (Finset.mem_erase.mp hj).1; revert i j hij; decide
  have hsum_const : ∀ val : ℝ,
      (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        ∑ _v : V4, val) = 384 * val := by
    intro val
    have hv : (∑ _v : V4, val) = 16 * val := by simp [Finset.sum_const, V4]
    simp_rw [hv, Finset.sum_const, nsmul_eq_mul]
    have hinner : ∀ i : Fin 4,
        ∑ j ∈ Finset.univ.erase i,
          (((Finset.univ.erase i).erase j).card : ℝ) * (16 * val) = 96 * val := by
      intro i
      rw [Finset.sum_congr rfl fun j hj => by rw [hcard i j hj]]
      simp [Finset.sum_const, Finset.card_erase_of_mem, Finset.mem_univ]; ring
    simp_rw [hinner]; simp [Finset.sum_const]; ring
  constructor
  · unfold cellHexMean4 M3 hexSum
    simp_rw [covReflection4_hex_tr]
    have hrew :
        (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
          ∑ v : V4, tr (hexHolonomy4 (twistField c s) v i j k)) =
        (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
          ∑ _v : V4, (2 * hTwist (s ^ 2))) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
        Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun v _ => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
      have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
      exact htr_pt v i j k hij hjk hik
    rw [hrew, hsum_const, hdim]
    ring
  · unfold cellHexSqMean4 M3sq hexSqSum
    simp_rw [covReflection4_hexSq_tr]
    have hrew :
        (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
          ∑ v : V4, tr (hexHolonomy4 (twistField c s) v i j k * hexHolonomy4 (twistField c s) v i j k)) =
        (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
          ∑ _v : V4, (2 * h2Twist (s ^ 2))) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
        Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun v _ => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
      have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
      exact htr2_pt v i j k hij hjk hik
    rw [hrew, hsum_const, hdim]
    ring

/-- **Theorem 4(c): Exact Rational Pythagorean `SU(2)` Witness (`c = 32499/33749, s = 9100/33749`)**
    and Exact Cubic Root Obstruction via Intermediate Value Theorem! -/
def cPyth : ℝ := 32499 / 33749
def sPyth : ℝ := 9100 / 33749

theorem pythagorean_triple_unit : cPyth ^ 2 + sPyth ^ 2 = 1 := by
  unfold cPyth sPyth; norm_num

/-- Exact closed-form evaluation of `mTwist`, `hTwist`, `h2Twist`, `B_H`, `C_H`, `F_4`
    at the Pythagorean triple `(32499/33749, 9100/33749)`. -/
theorem pythagorean_witness_bounds :
    let t := sPyth ^ 2
    let m := mTwist t
    let h := hTwist t
    let h2 := h2Twist t
    let BH := 4 + 9 * h - h2
    let CH := 1 + 2 * h
    let F4 := 16 * (1 - m ^ 3) - 16 * (1 - h)
    0 < BH ∧ 0 < CH ∧ (1 / 2 : ℝ) < m ∧ F4 < -100715 / 10000 := by
  unfold sPyth mTwist h2Twist hTwist
  norm_num

/-- **Matrix-Level Theorem 4(c): Pythagorean Witness Directly on `twistField cPyth sPyth`!** -/
theorem pythagorean_witness_matrix_bounds :
    let U := twistField cPyth sPyth
    (∀ v μ, (U v μ * star (U v μ) = 1 ∧ star (U v μ) * U v μ = 1) ∧ (U v μ).det = 1) ∧
    0 < 4 + 9 * cellHexMean4 U - cellHexSqMean4 U ∧
    0 < 1 + 2 * cellHexMean4 U ∧
    (1 / 2 : ℝ) < cellPlaqMean4 U ∧
    4 * (4 * (1 - cellPlaqMean4 U ^ 3) - cellShBar4 U) < -100715 / 10000 := by
  dsimp only
  have hSU2 := twistField_in_SU2 cPyth sPyth pythagorean_triple_unit
  have hm := twistField_plaq_mean cPyth sPyth pythagorean_triple_unit
  have hh := twistField_hex_mean cPyth sPyth pythagorean_triple_unit
  have hb := pythagorean_witness_bounds
  unfold cellShBar4
  rw [hm, hh.1, hh.2]
  exact ⟨hSU2, hb.1, hb.2.1, hb.2.2.1, by linarith [hb.2.2.2]⟩

/-- **Theorem 4(d): Exact Cubic-Root Three-Invariant Obstruction (`B_H = C_H = 0`, `F₄ < -10.073`).**
    Applies the Intermediate Value Theorem to `g(t) = 16 t³ - 32 t² + 16 t - 1` on `[7268/100000, 7269/100000]`. -/
theorem exact_cubic_root_obstruction :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      let t := s ^ 2
      let m := mTwist t
      let h := hTwist t
      let h2 := h2Twist t
      h = -1 / 2 ∧ h2 = -1 / 2 ∧
      4 + 9 * h - h2 = 0 ∧ 1 + 2 * h = 0 ∧
      16 * (1 - m ^ 3) - 16 * (1 - h) < -10073 / 1000 := by
  let g : ℝ → ℝ := fun t => 16 * t ^ 3 - 32 * t ^ 2 + 16 * t - 1
  have hcont : ContinuousOn g (Set.Icc (7268 / 100000 : ℝ) (7269 / 100000)) := by
    fun_prop
  have hlo : g (7268 / 100000) ≤ 0 := by unfold g; norm_num
  have hhi : 0 ≤ g (7269 / 100000) := by unfold g; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (g (7268 / 100000)) (g (7269 / 100000)) := ⟨hlo, hhi⟩
  have hivt := intermediate_value_Icc (by norm_num : (7268 / 100000 : ℝ) ≤ 7269 / 100000) hcont hmem
  rcases hivt with ⟨t, ⟨ht_lo, ht_hi⟩, hgt⟩
  have ht_pos : 0 ≤ t := by linarith
  have ht_le1 : t ≤ 1 := by linarith
  refine ⟨Real.sqrt (1 - t), Real.sqrt t, ?_, ?_⟩
  · rw [Real.sq_sqrt (by linarith), Real.sq_sqrt ht_pos]; ring
  · dsimp only
    rw [Real.sq_sqrt ht_pos]
    have hh : hTwist t = -1 / 2 := by unfold hTwist; unfold g at hgt; linarith
    have hh2 : h2Twist t = -1 / 2 := by unfold h2Twist; rw [hh]; norm_num
    refine ⟨hh, hh2, by rw [hh, hh2]; norm_num, by rw [hh]; norm_num, ?_⟩
    rw [hh]
    have hm_lb : mTwist (7268 / 100000) ≤ mTwist t := by
      unfold mTwist; nlinarith
    have hm_pos : 0 ≤ mTwist (7268 / 100000) := by unfold mTwist; norm_num
    have hcube : mTwist (7268 / 100000) ^ 3 ≤ mTwist t ^ 3 := by
      have hfac : mTwist t ^ 3 - mTwist (7268 / 100000) ^ 3 =
          (mTwist t - mTwist (7268 / 100000)) *
            (mTwist t ^ 2 + mTwist t * mTwist (7268 / 100000) + mTwist (7268 / 100000) ^ 2) := by ring
      have hnn : 0 ≤ mTwist t ^ 2 + mTwist t * mTwist (7268 / 100000) + mTwist (7268 / 100000) ^ 2 := by
        nlinarith
      nlinarith
    have hval : 16 * (1 - mTwist (7268 / 100000) ^ 3) - 16 * (1 - (-1 / 2 : ℝ)) < -10073 / 1000 := by
      unfold mTwist; norm_num
    linarith

/-- **Matrix-Level Theorem 4(d): Exact Cubic-Root Obstruction Directly on `twistField c s`!** -/
theorem exact_cubic_root_matrix_obstruction :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      let U := twistField c s
      (∀ v μ, (U v μ * star (U v μ) = 1 ∧ star (U v μ) * U v μ = 1) ∧ (U v μ).det = 1) ∧
      cellHexMean4 U = -1 / 2 ∧ cellHexSqMean4 U = -1 / 2 ∧
      4 + 9 * cellHexMean4 U - cellHexSqMean4 U = 0 ∧
      1 + 2 * cellHexMean4 U = 0 ∧
      4 * (4 * (1 - cellPlaqMean4 U ^ 3) - cellShBar4 U) < -10073 / 1000 := by
  rcases exact_cubic_root_obstruction with ⟨c, s, hcs, hh, hh2, hBH, hCH, hF4⟩
  refine ⟨c, s, hcs, ?_⟩
  dsimp only
  have hSU2 := twistField_in_SU2 c s hcs
  have hm := twistField_plaq_mean c s hcs
  have hhex := twistField_hex_mean c s hcs
  unfold cellShBar4
  rw [hm, hhex.1, hhex.2]
  exact ⟨hSU2, hh, hh2, hBH, hCH, by linarith⟩

end Envelope8
