module
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Module 1: Free Product `Z_2^{*4}` Word Algebra (45 Canonical Trace Classes),
# Full-5 + Hex6 Five-Block NC-SOS Soundness Engine, Clifford Central-Twist Symmetry,
# Direct-Sum Convexity, and 4-Hypercube Reflection Bridge

For any finite index type `ι` (`M ι := Matrix ι ι ℂ`, real trace `tr A = (trace A).re`,
squared Frobenius norm `ns A = tr (star A * A)`) and any four self-adjoint unitary
involutions `T : Fin 4 → M ι` (`star (T i) = T i`, `T i * T i = 1`):

1. `evalWord T w` evaluates a word `w : List (Fin 4)` as a matrix product, obeying
   `evalWord_append`, `evalWord_reverse`, `evalWord_reduceWord`, and cyclic/reversal
   trace invariance.
2. `canonWords : Fin 45 → Word4` enumerates the 45 canonical `S_4`-trace classes of
   `Full-5 + Hex6`, with indices `0 = id`, `1 = (0,1)^2`, `2 = (0,1,2)^2`, `3 = (0,1,2)^4`.
3. `M2 T`, `M3 T`, `M3sq T` are the exact normalized moments:
   - `M2 T = pairSum T / (12 * dim ι)`
   - `M3 T = hexSum T / (24 * dim ι)`
   - `M3sq T = hexSqSum T / (24 * dim ι)`
4. `full5_hex6_cert_sound_perBlockZ` proves that any 5-block (`P0..P4`) rational SOS
   certificate verified via pure GMP integer arithmetic (zero `ℚ`/`Nat.gcd` inside `decide`)
   implies the exact linear moment inequality for EVERY finite-dimensional 4-involution family `T`.
5. `cliffordTwist T` constructs the exact `4 × 4` Hermitian unitary anticommuting Clifford
   generators `gamma4 : Fin 4 → M (Fin 4)` and proves `IsInvFamily (cliffordTwist T)`,
   `M2 (cliffordTwist T) = -M2 T`, and `M3 (cliffordTwist T) = -M3 T`.
6. `invDirectSum` and `invCopy` prove rational convexity of the finite-dimensional moment range.
7. `covReflection4 U` transfers every involution bound directly to arbitrary `U(N)` lattice
   gauge fields on `[0,1]^4`, including exact block-diagonal trace identification of all
   16 vertex-based skew-hexagon holonomies `H_{v,ijk}`.
-/

@[expose] public noncomputable section

namespace Envelope8

abbrev M (ι : Type*) := Matrix ι ι ℂ

abbrev Word4 := List (Fin 4)

/-- A family of 4 self-adjoint unitary involutions on `ℂ^ι`. -/
def IsInvFamily {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Fin 4 → M ι) : Prop :=
  (∀ i, star (T i) = T i) ∧ (∀ i, T i * T i = 1)

section MatrixTraceBasic

variable {ι : Type*} [Fintype ι]

abbrev dim (ι : Type*) [Fintype ι] : ℝ := (Fintype.card ι : ℝ)

def tr (A : M ι) : ℝ := (Matrix.trace A).re

def ns (A : M ι) : ℝ := tr (star A * A)

lemma tr_add (A B : M ι) : tr (A + B) = tr A + tr B := by simp [tr]
lemma tr_sub (A B : M ι) : tr (A - B) = tr A - tr B := by simp [tr]
lemma tr_neg (A : M ι) : tr (-A) = -tr A := by simp [tr]
lemma tr_smul_real (r : ℝ) (A : M ι) : tr ((r : ℂ) • A) = r * tr A := by simp [tr]

lemma tr_mul_comm (A B : M ι) : tr (A * B) = tr (B * A) := by
  unfold tr
  rw [Matrix.trace_mul_comm]

lemma tr_star (A : M ι) : tr (star A) = tr A := by
  have h : Matrix.trace (star A) = star (Matrix.trace A) := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.star_apply]
  simp [tr, h]

lemma tr_sum {α : Type*} (s : Finset α) (f : α → M ι) :
    tr (∑ a ∈ s, f a) = ∑ a ∈ s, tr (f a) := by
  simp [tr, Matrix.trace_sum]

lemma tr_one [DecidableEq ι] : tr (1 : M ι) = dim ι := by
  simp [tr, dim, Matrix.trace_one]

lemma ns_nonneg (A : M ι) : 0 ≤ ns A := by
  unfold ns tr
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
    Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  have h : (A i j * star (A i j)).re = (A i j).re ^ 2 + (A i j).im ^ 2 := by
    simp [Complex.mul_re]; ring
  rw [h]; positivity

lemma ns_sum_smul [DecidableEq ι] {k : ℕ} (c : Fin k → ℝ) (W : Fin k → M ι) :
    ns (∑ i : Fin k, (c i : ℂ) • W i) =
      ∑ i : Fin k, ∑ j : Fin k, c i * c j * tr (star (W i) * W j) := by
  unfold ns
  have hstar : star (∑ i : Fin k, (c i : ℂ) • W i) = ∑ i : Fin k, (c i : ℂ) • star (W i) := by
    simp [star_sum]
  rw [hstar, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [tr_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tr_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : ((c i : ℂ) * (c j : ℂ)) = ((c i * c j : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, tr_smul_real]

/-- For any unitary matrix `U` (`star U * U = 1`), `|tr U| ≤ dim ι`. -/
lemma abs_tr_le_dim_of_unitary [DecidableEq ι] (U : M ι) (hU : star U * U = 1) :
    |tr U| ≤ dim ι := by
  have hpos : 0 ≤ ns (1 - U) := ns_nonneg (1 - U)
  have hneg : 0 ≤ ns (1 + U) := ns_nonneg (1 + U)
  have h1 : ns (1 - U) = 2 * dim ι - 2 * tr U := by
    unfold ns
    have hexp : star (1 - U) * (1 - U) = (1 : M ι) - U - star U + star U * U := by
      simp only [star_sub, star_one, sub_mul, mul_sub, one_mul, mul_one]
      abel
    rw [hexp, hU, tr_add, tr_sub, tr_sub, tr_one, tr_star]; ring
  have h2 : ns (1 + U) = 2 * dim ι + 2 * tr U := by
    unfold ns
    have hexp : star (1 + U) * (1 + U) = (1 : M ι) + U + star U + star U * U := by
      simp only [star_add, star_one, add_mul, mul_add, one_mul, mul_one]
      abel
    rw [hexp, hU, tr_add, tr_add, tr_add, tr_one, tr_star]; ring
  rw [abs_le]
  constructor <;> linarith

end MatrixTraceBasic

/-! ### Word evaluation, free reduction, cyclic reduction, and `S_4` trace averaging -/

section WordEval

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def evalWord (T : Fin 4 → M ι) : Word4 → M ι
  | [] => 1
  | a :: w => T a * evalWord T w

lemma evalWord_nil (T : Fin 4 → M ι) : evalWord T [] = 1 := rfl
lemma evalWord_cons (T : Fin 4 → M ι) (a : Fin 4) (w : Word4) :
    evalWord T (a :: w) = T a * evalWord T w := rfl

lemma evalWord_append (T : Fin 4 → M ι) (u v : Word4) :
    evalWord T (u ++ v) = evalWord T u * evalWord T v := by
  induction u with
  | nil => simp [evalWord]
  | cons a u ih => simp [evalWord, ih, Matrix.mul_assoc]

lemma evalWord_reverse (T : Fin 4 → M ι) (hT : IsInvFamily T) (w : Word4) :
    evalWord T w.reverse = star (evalWord T w) := by
  induction w with
  | nil => simp [evalWord]
  | cons a w ih =>
    rw [List.reverse_cons, evalWord_append]
    simp only [evalWord, Matrix.mul_one, star_mul, ih, hT.1 a]

lemma evalWord_unitary (T : Fin 4 → M ι) (hT : IsInvFamily T) (w : Word4) :
    star (evalWord T w) * evalWord T w = 1 := by
  induction w with
  | nil => simp [evalWord]
  | cons a w ih =>
    simp only [evalWord, star_mul, hT.1 a, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (T a) (T a), hT.2 a, Matrix.one_mul, ih]

lemma tr_evalWord_reverse (T : Fin 4 → M ι) (hT : IsInvFamily T) (w : Word4) :
    tr (evalWord T w.reverse) = tr (evalWord T w) := by
  rw [evalWord_reverse T hT w, tr_star]

lemma tr_evalWord_append_comm (T : Fin 4 → M ι) (u v : Word4) :
    tr (evalWord T (u ++ v)) = tr (evalWord T (v ++ u)) := by
  rw [evalWord_append, evalWord_append, tr_mul_comm]

def reduceAux : Word4 → Word4 → Word4
  | acc, [] => acc.reverse
  | [], a :: rest => reduceAux [a] rest
  | b :: acc, a :: rest =>
    if a = b then reduceAux acc rest else reduceAux (a :: b :: acc) rest

def reduceWord (w : Word4) : Word4 := reduceAux [] w

lemma evalWord_reduceAux (T : Fin 4 → M ι) (hT : IsInvFamily T) :
    ∀ acc rest : Word4,
      evalWord T (reduceAux acc rest) = evalWord T acc.reverse * evalWord T rest
  | acc, [] => by simp [reduceAux, evalWord]
  | [], a :: rest => by
    simp only [reduceAux]
    rw [evalWord_reduceAux T hT [a] rest]
    simp [evalWord]
  | b :: acc, a :: rest => by
    simp only [reduceAux]
    split_ifs with h
    · subst h
      rw [evalWord_reduceAux T hT acc rest]
      rw [List.reverse_cons, evalWord_append]
      simp only [evalWord, Matrix.mul_one, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (T a) (T a), hT.2 a, Matrix.one_mul]
    · rw [evalWord_reduceAux T hT (a :: b :: acc) rest]
      rw [List.reverse_cons, evalWord_append, evalWord_cons]
      simp [evalWord, Matrix.mul_assoc]

lemma evalWord_reduceWord (T : Fin 4 → M ι) (hT : IsInvFamily T) (w : Word4) :
    evalWord T (reduceWord w) = evalWord T w := by
  unfold reduceWord
  rw [evalWord_reduceAux T hT [] w]
  simp [evalWord]

def cycStep : Word4 → Word4
  | [] => []
  | [a] => [a]
  | a :: b :: tail =>
    if a = (b :: tail).getLast (List.cons_ne_nil b tail) then
      (b :: tail).dropLast
    else
      a :: b :: tail

def cycReduceFuel : ℕ → Word4 → Word4
  | 0, w => w
  | n + 1, w => cycReduceFuel n (cycStep w)

def cycReduce (w : Word4) : Word4 :=
  let r := reduceWord w
  cycReduceFuel r.length r

lemma tr_evalWord_cycStep (T : Fin 4 → M ι) (hT : IsInvFamily T) (w : Word4) :
    tr (evalWord T (cycStep w)) = tr (evalWord T w) := by
  cases w with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      simp only [cycStep]
      split_ifs with h
      · have hne : (b :: tail) ≠ [] := by simp
        have hdecomp : b :: tail = (b :: tail).dropLast ++ [(b :: tail).getLast hne] :=
          (List.dropLast_append_getLast hne).symm
        conv_rhs => rw [hdecomp]
        rw [← h, evalWord_cons, evalWord_append, tr_mul_comm (T a), Matrix.mul_assoc]
        have hlast : evalWord T [a] * T a = 1 := by simp [evalWord, hT.2 a]
        rw [hlast, Matrix.mul_one]
      · rfl

lemma tr_evalWord_cycReduceFuel (T : Fin 4 → M ι) (hT : IsInvFamily T) :
    ∀ n (w : Word4), tr (evalWord T (cycReduceFuel n w)) = tr (evalWord T w)
  | 0, _ => rfl
  | n + 1, w => by
    simp only [cycReduceFuel]
    rw [tr_evalWord_cycReduceFuel T hT n (cycStep w), tr_evalWord_cycStep T hT w]

lemma tr_evalWord_cycReduce (T : Fin 4 → M ι) (hT : IsInvFamily T) (w : Word4) :
    tr (evalWord T (cycReduce w)) = tr (evalWord T w) := by
  unfold cycReduce
  rw [tr_evalWord_cycReduceFuel T hT, evalWord_reduceWord T hT]

def rot1 : Word4 → Word4
  | [] => []
  | a :: tail => tail ++ [a]

def rotN : ℕ → Word4 → Word4
  | 0, w => w
  | n + 1, w => rotN n (rot1 w)

lemma tr_evalWord_rot1 (T : Fin 4 → M ι) (w : Word4) :
    tr (evalWord T (rot1 w)) = tr (evalWord T w) := by
  cases w with
  | nil => rfl
  | cons a tail =>
    simp only [rot1, evalWord_append, evalWord_cons, evalWord_nil, Matrix.mul_one]
    exact (tr_mul_comm (T a) (evalWord T tail)).symm

lemma tr_evalWord_rotN (T : Fin 4 → M ι) (w : Word4) (k : ℕ) :
    tr (evalWord T (rotN k w)) = tr (evalWord T w) := by
  induction k generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [rotN]
    rw [ih (rot1 w), tr_evalWord_rot1]

lemma evalWord_map (T : Fin 4 → M ι) (σ : Fin 4 → Fin 4) (w : Word4) :
    evalWord T (w.map σ) = evalWord (T ∘ σ) w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [evalWord, ih]

/-- The `S_4`-symmetrized real trace of a word `w` under `T`. -/
def symAvgTr (T : Fin 4 → M ι) (w : Word4) : ℝ :=
  (1 / 24 : ℝ) * ∑ σ : Equiv.Perm (Fin 4), tr (evalWord (T ∘ σ) w)

lemma isInvFamily_comp (T : Fin 4 → M ι) (hT : IsInvFamily T) (σ : Equiv.Perm (Fin 4)) :
    IsInvFamily (T ∘ σ) :=
  ⟨fun i => hT.1 (σ i), fun i => hT.2 (σ i)⟩

lemma symAvgTr_map_perm (T : Fin 4 → M ι) (τ : Equiv.Perm (Fin 4)) (w : Word4) :
    symAvgTr T (w.map τ) = symAvgTr T w := by
  unfold symAvgTr
  congr 1
  have hfn : ∀ σ : Equiv.Perm (Fin 4),
      tr (evalWord (T ∘ σ) (w.map τ)) = tr (evalWord (T ∘ ((Equiv.mulRight τ) σ)) w) := by
    intro σ; rw [evalWord_map]; rfl
  simp_rw [hfn]
  exact Equiv.sum_comp (Equiv.mulRight τ) (fun σ : Equiv.Perm (Fin 4) => tr (evalWord (T ∘ σ) w))

lemma symAvgTr_cycReduce (T : Fin 4 → M ι) (hT : IsInvFamily T) (w : Word4) :
    symAvgTr T (cycReduce w) = symAvgTr T w := by
  unfold symAvgTr; congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact tr_evalWord_cycReduce (T ∘ σ) (isInvFamily_comp T hT σ) w

lemma symAvgTr_rotN (T : Fin 4 → M ι) (w : Word4) (k : ℕ) :
    symAvgTr T (rotN k w) = symAvgTr T w := by
  unfold symAvgTr; congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact tr_evalWord_rotN (T ∘ σ) w k

lemma symAvgTr_reverse (T : Fin 4 → M ι) (hT : IsInvFamily T) (w : Word4) :
    symAvgTr T w.reverse = symAvgTr T w := by
  unfold symAvgTr; congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact tr_evalWord_reverse (T ∘ σ) (isInvFamily_comp T hT σ) w

/-- The 45 canonical tracial word classes arising in `Full-5 + Hex6` NC-SOS. -/
def canonWords (k : Fin 45) : Word4 := match k.val with
  | 0 => []
  | 1 => [0, 1, 0, 1]
  | 2 => [0, 1, 2, 0, 1, 2]
  | 3 => [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2]
  | 4 => [0, 1, 0, 2, 1, 2]
  | 5 => [0, 1, 0, 1, 0, 1, 0, 1]
  | 6 => [0, 1, 0, 1, 0, 2, 0, 2]
  | 7 => [0, 1, 0, 1, 2, 3, 2, 3]
  | 8 => [0, 1, 0, 2, 0, 1, 0, 2]
  | 9 => [0, 1, 0, 2, 1, 3, 2, 3]
  | 10 => [0, 1, 0, 2, 3, 1, 2, 3]
  | 11 => [0, 1, 0, 2, 3, 1, 3, 2]
  | 12 => [0, 1, 2, 0, 3, 1, 2, 3]
  | 13 => [0, 1, 2, 0, 3, 2, 1, 3]
  | 14 => [0, 1, 2, 3, 0, 1, 2, 3]
  | 15 => [0, 1, 0, 1, 0, 1, 0, 2, 1, 2]
  | 16 => [0, 1, 0, 1, 0, 1, 2, 0, 1, 2]
  | 17 => [0, 1, 0, 1, 0, 1, 2, 1, 0, 2]
  | 18 => [0, 1, 0, 1, 0, 2, 0, 3, 2, 3]
  | 19 => [0, 1, 0, 1, 0, 2, 1, 0, 1, 2]
  | 20 => [0, 1, 0, 1, 0, 2, 3, 0, 2, 3]
  | 21 => [0, 1, 0, 1, 0, 2, 3, 0, 3, 2]
  | 22 => [0, 1, 0, 1, 2, 0, 1, 0, 1, 2]
  | 23 => [0, 1, 0, 1, 2, 0, 2, 3, 0, 3]
  | 24 => [0, 1, 0, 1, 2, 0, 3, 0, 2, 3]
  | 25 => [0, 1, 0, 1, 2, 0, 3, 0, 3, 2]
  | 26 => [0, 1, 0, 1, 2, 0, 3, 2, 0, 3]
  | 27 => [0, 1, 0, 1, 2, 1, 0, 1, 0, 2]
  | 28 => [0, 1, 0, 1, 2, 1, 3, 1, 2, 3]
  | 29 => [0, 1, 0, 1, 2, 1, 3, 1, 3, 2]
  | 30 => [0, 1, 0, 2, 0, 1, 0, 3, 2, 3]
  | 31 => [0, 1, 0, 2, 0, 1, 3, 0, 2, 3]
  | 32 => [0, 1, 0, 2, 0, 1, 3, 0, 3, 2]
  | 33 => [0, 1, 0, 2, 0, 1, 3, 2, 0, 3]
  | 34 => [0, 1, 0, 2, 0, 3, 0, 1, 2, 3]
  | 35 => [0, 1, 0, 2, 0, 3, 1, 0, 2, 3]
  | 36 => [0, 1, 0, 2, 0, 3, 2, 0, 1, 3]
  | 37 => [0, 1, 0, 2, 1, 0, 3, 0, 2, 3]
  | 38 => [0, 1, 0, 2, 3, 0, 1, 0, 2, 3]
  | 39 => [0, 1, 0, 2, 3, 0, 1, 0, 3, 2]
  | 40 => [0, 1, 0, 1, 2, 0, 1, 2, 3, 0, 1, 3]
  | 41 => [0, 1, 0, 2, 1, 0, 2, 1, 2, 0, 1, 2]
  | 42 => [0, 1, 0, 2, 1, 0, 2, 1, 3, 0, 1, 3]
  | 43 => [0, 1, 0, 2, 1, 0, 2, 3, 2, 0, 3, 2]
  | _ => [0, 1, 2, 0, 1, 2, 0, 1, 3, 0, 1, 3]

/-- Computable witness verification that `w` is trace-equivalent to `canonWords k`. -/
def checkWitness (w : Word4) (k : Fin 45) (σ : Equiv.Perm (Fin 4)) (rev : Bool) (rot : ℕ) : Bool :=
  let r0 := cycReduce w
  let r1 := if rev then r0.reverse else r0
  let r2 := (rotN rot r1).map σ
  decide (r2 = canonWords k)

lemma symAvgTr_eq_of_checkWitness (T : Fin 4 → M ι) (hT : IsInvFamily T)
    (w : Word4) (k : Fin 45) (σ : Equiv.Perm (Fin 4)) (rev : Bool) (rot : ℕ)
    (hw : checkWitness w k σ rev rot = true) :
    symAvgTr T w = symAvgTr T (canonWords k) := by
  unfold checkWitness at hw
  simp only [decide_eq_true_eq] at hw
  rw [← hw, symAvgTr_map_perm, symAvgTr_rotN]
  cases rev
  · simp [symAvgTr_cycReduce T hT]
  · simp [symAvgTr_reverse T hT, symAvgTr_cycReduce T hT]

/-! ### Exact identification of classes 0, 1, 2, 3 with `dim ι`, `pairSum`, `hexSum`, `hexSqSum` -/

lemma symAvgTr_id (T : Fin 4 → M ι) : symAvgTr T (canonWords 0) = dim ι := by
  have hc0 : canonWords 0 = [] := rfl
  rw [hc0]; unfold symAvgTr
  simp only [evalWord, tr_one, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  ring

def pairSum (T : Fin 4 → M ι) : ℝ :=
  ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, tr ((T i * T j) * (T i * T j))

def hexSum (T : Fin 4 → M ι) : ℝ :=
  ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
    ∑ k ∈ (Finset.univ.erase i).erase j, tr ((T i * T j * T k) * (T i * T j * T k))

def hexSqSum (T : Fin 4 → M ι) : ℝ :=
  ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
    ∑ k ∈ (Finset.univ.erase i).erase j,
      tr (((T i * T j * T k) * (T i * T j * T k)) * ((T i * T j * T k) * (T i * T j * T k)))

/-- Normalized quadratic, cubic, and squared-cubic moments of a 4-involution family. -/
def M2 (T : Fin 4 → M ι) : ℝ := pairSum T / (12 * dim ι)
def M3 (T : Fin 4 → M ι) : ℝ := hexSum T / (24 * dim ι)
def M3sq (T : Fin 4 → M ι) : ℝ := hexSqSum T / (24 * dim ι)

lemma M2_abs_le_one (hι : 0 < Fintype.card ι) (T : Fin 4 → M ι) (hT : IsInvFamily T) :
    |M2 T| ≤ 1 := by
  have hd : 0 < dim ι := by unfold dim; exact_mod_cast hι
  unfold M2 pairSum
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 12 * dim ι), div_le_one (by positivity)]
  calc
    |∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, tr ((T i * T j) * (T i * T j))|
      ≤ ∑ i : Fin 4, |∑ j ∈ Finset.univ.erase i, tr ((T i * T j) * (T i * T j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, |tr ((T i * T j) * (T i * T j))| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 4, ∑ _j ∈ Finset.univ.erase _i, dim ι := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have hU : star ((T i * T j) * (T i * T j)) * ((T i * T j) * (T i * T j)) = 1 := by
          have := evalWord_unitary T hT [i, j, i, j]
          simpa [evalWord, Matrix.mul_assoc] using this
        exact abs_tr_le_dim_of_unitary _ hU
    _ = 12 * dim ι := by
        simp [Finset.sum_const, Finset.card_erase_of_mem, Finset.mem_univ]
        ring

lemma M3_abs_le_one (hι : 0 < Fintype.card ι) (T : Fin 4 → M ι) (hT : IsInvFamily T) :
    |M3 T| ≤ 1 := by
  have hd : 0 < dim ι := by unfold dim; exact_mod_cast hι
  unfold M3 hexSum
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 24 * dim ι), div_le_one (by positivity)]
  calc
    |∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        tr ((T i * T j * T k) * (T i * T j * T k))|
      ≤ ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        |tr ((T i * T j * T k) * (T i * T j * T k))| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
        exact le_trans (Finset.abs_sum_le_sum_abs _ _)
          (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ _k ∈ (Finset.univ.erase i).erase j, dim ι := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        have hU : star ((T i * T j * T k) * (T i * T j * T k)) *
            ((T i * T j * T k) * (T i * T j * T k)) = 1 := by
          have := evalWord_unitary T hT [i, j, k, i, j, k]
          simpa [evalWord, Matrix.mul_assoc] using this
        exact abs_tr_le_dim_of_unitary _ hU
    _ = 24 * dim ι := by
        have hcard : ∀ i : Fin 4, ∀ j ∈ Finset.univ.erase i,
            ((Finset.univ.erase i).erase j).card = 2 := by
          intro i j hj
          have hij : j ≠ i := (Finset.mem_erase.mp hj).1
          revert i j hij; decide
        simp_rw [Finset.sum_const, nsmul_eq_mul]
        have hinner : ∀ i : Fin 4,
            ∑ j ∈ Finset.univ.erase i, (((Finset.univ.erase i).erase j).card : ℝ) * dim ι =
            6 * dim ι := by
          intro i
          rw [Finset.sum_congr rfl fun j hj => by rw [hcard i j hj]]
          simp [Finset.sum_const, Finset.card_erase_of_mem, Finset.mem_univ]
          ring
        simp_rw [hinner]
        simp [Finset.sum_const]; ring

lemma symAvgTr_pl (T : Fin 4 → M ι) :
    12 * symAvgTr T (canonWords 1) = pairSum T := by
  have hc1 : canonWords 1 = [0, 1, 0, 1] := rfl
  rw [hc1]; unfold symAvgTr pairSum
  have hword : ∀ σ : Equiv.Perm (Fin 4),
      tr (evalWord (T ∘ σ) [0, 1, 0, 1]) =
        tr ((T (σ 0) * T (σ 1)) * (T (σ 0) * T (σ 1))) := by
    intro σ; simp [evalWord, Matrix.mul_assoc]
  simp_rw [hword]
  have hfib : ∑ σ : Equiv.Perm (Fin 4), tr ((T (σ 0) * T (σ 1)) * (T (σ 0) * T (σ 1))) =
      2 * ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, tr ((T i * T j) * (T i * T j)) := by
    have hsplit : ∀ σ : Equiv.Perm (Fin 4),
        tr ((T (σ 0) * T (σ 1)) * (T (σ 0) * T (σ 1))) =
          ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
            if σ 0 = i ∧ σ 1 = j then tr ((T i * T j) * (T i * T j)) else 0 := by
      intro σ
      have hne : σ 1 ≠ σ 0 := fun h => absurd (σ.injective h) (by decide)
      rw [Finset.sum_eq_single (σ 0)]
      · rw [Finset.sum_eq_single (σ 1)]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro hmem; exact absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) hmem
      · intro i _ hi; refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => σ 0 = i ∧ σ 1 = j).card = 2 := by
      have hij : j ≠ i := (Finset.mem_erase.mp hj).1
      revert i j hij; decide
    rw [hcard]; norm_num
  rw [hfib]; ring

lemma sum_perm_triple_fiber (f : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 4), f (σ 0) (σ 1) (σ 2) =
      ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j, f i j k := by
  have hsplit : ∀ σ : Equiv.Perm (Fin 4),
      f (σ 0) (σ 1) (σ 2) =
        ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
          if σ 0 = i ∧ σ 1 = j ∧ σ 2 = k then f i j k else 0 := by
    intro σ
    have h10 : σ 1 ≠ σ 0 := fun h => absurd (σ.injective h) (by decide)
    have h20 : σ 2 ≠ σ 0 := fun h => absurd (σ.injective h) (by decide)
    have h21 : σ 2 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
    rw [Finset.sum_eq_single (σ 0)]
    · rw [Finset.sum_eq_single (σ 1)]
      · rw [Finset.sum_eq_single (σ 2)]
        · simp
        · intro k _ hk; simp [hk.symm]
        · intro hmem
          exact absurd (Finset.mem_erase.mpr ⟨h21, Finset.mem_erase.mpr ⟨h20, Finset.mem_univ _⟩⟩) hmem
      · intro j _ hj; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hj]
      · intro hmem; exact absurd (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ _⟩) hmem
    · intro i _ hi; refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by simp [Ne.symm hi]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) =>
      σ 0 = i ∧ σ 1 = j ∧ σ 2 = k).card = 1 := by
    have hij : j ≠ i := (Finset.mem_erase.mp hj).1
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    revert i j k hij hkj hki; decide
  rw [hcard]; simp

lemma symAvgTr_hx (T : Fin 4 → M ι) :
    24 * symAvgTr T (canonWords 2) = hexSum T := by
  have hc2 : canonWords 2 = [0, 1, 2, 0, 1, 2] := rfl
  rw [hc2]; unfold symAvgTr hexSum
  have hword : ∀ σ : Equiv.Perm (Fin 4),
      tr (evalWord (T ∘ σ) [0, 1, 2, 0, 1, 2]) =
        tr ((T (σ 0) * T (σ 1) * T (σ 2)) * (T (σ 0) * T (σ 1) * T (σ 2))) := by
    intro σ; simp [evalWord, Matrix.mul_assoc]
  simp_rw [hword]
  rw [sum_perm_triple_fiber (fun i j k => tr ((T i * T j * T k) * (T i * T j * T k)))]
  ring

lemma symAvgTr_hxSq (T : Fin 4 → M ι) :
    24 * symAvgTr T (canonWords 3) = hexSqSum T := by
  have hc3 : canonWords 3 = [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2] := rfl
  rw [hc3]; unfold symAvgTr hexSqSum
  have hword : ∀ σ : Equiv.Perm (Fin 4),
      tr (evalWord (T ∘ σ) [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2]) =
        tr (((T (σ 0) * T (σ 1) * T (σ 2)) * (T (σ 0) * T (σ 1) * T (σ 2))) *
            ((T (σ 0) * T (σ 1) * T (σ 2)) * (T (σ 0) * T (σ 1) * T (σ 2)))) := by
    intro σ; simp [evalWord, Matrix.mul_assoc]
  simp_rw [hword]
  rw [sum_perm_triple_fiber (fun i j k =>
    tr (((T i * T j * T k) * (T i * T j * T k)) * ((T i * T j * T k) * (T i * T j * T k))))]
  ring

/-! ### Generic 5-Block Per-Block Pure-Integer Soundness Theorem (45 Canonical Classes) -/

abbrev SosTerm (m : ℕ) := ℚ × (Fin m → ℤ)
abbrev SosTermZ (m : ℕ) := ℕ × (Fin m → ℤ)

def evalBlockSOS {m : ℕ} (T : Fin 4 → M ι) (ws : Fin m → Word4) (mult : ℝ)
    (terms : List (SosTermZ m)) : ℝ :=
  mult * (1 / 24 : ℝ) * ∑ σ : Equiv.Perm (Fin 4),
    (terms.map fun t => (t.1 : ℝ) *
      ns (∑ i : Fin m, (((t.2 i : ℤ) : ℝ) : ℂ) • evalWord (T ∘ σ) (ws i))).sum

lemma evalBlockSOS_nonneg {m : ℕ} (T : Fin 4 → M ι) (ws : Fin m → Word4) (mult : ℝ)
    (hmult : 0 ≤ mult) (terms : List (SosTermZ m)) :
    0 ≤ evalBlockSOS T ws mult terms := by
  unfold evalBlockSOS
  refine mul_nonneg (mul_nonneg hmult (by positivity)) ?_
  refine Finset.sum_nonneg fun σ _ => ?_
  refine List.sum_nonneg fun x hx => ?_
  rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
  exact mul_nonneg (Nat.cast_nonneg t.1) (ns_nonneg _)

def classQuadZ {m : ℕ} (classOf : Fin m → Fin m → Fin 45) (v : Fin m → ℤ) (k : Fin 45) : ℤ :=
  ((List.finRange m).map fun i =>
    ((List.finRange m).map fun j => if classOf i j = k then v i * v j else 0).sum).sum

lemma classQuadZ_eq_sum {m : ℕ} (classOf : Fin m → Fin m → Fin 45) (v : Fin m → ℤ) (k : Fin 45) :
    classQuadZ classOf v k =
      ∑ i : Fin m, ∑ j : Fin m, if classOf i j = k then v i * v j else 0 := by
  unfold classQuadZ
  simp only [Fin.sum_univ_def]

def classQuadPairsZ {m : ℕ} (pairs : List (Fin m × Fin m)) (v : Fin m → ℤ) : ℤ :=
  (pairs.map fun p => v p.1 * v p.2).sum

def accumBlockZ {m : ℕ} (classOf : Fin m → Fin m → Fin 45)
    (terms : List (SosTermZ m)) (k : Fin 45) : ℤ :=
  (terms.map fun t => (t.1 : ℤ) * classQuadZ classOf t.2 k).sum

def accumBlockPairsZ {m : ℕ} (pairsOf : Fin 45 → List (Fin m × Fin m))
    (terms : List (SosTermZ m)) (k : Fin 45) : ℤ :=
  (terms.map fun t => (t.1 : ℤ) * classQuadPairsZ (pairsOf k) t.2).sum

lemma list_sum_map_filter_ite {α : Type*} (l : List α) (p : α → Bool) (f : α → ℤ) :
    ((l.filter p).map f).sum = (l.map fun x => if p x = true then f x else 0).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases hp : p a <;> simp [ih]

lemma classQuadPairsZ_eq_classQuadZ {m : ℕ} (classOf : Fin m → Fin m → Fin 45)
    (pairsOf : Fin 45 → List (Fin m × Fin m))
    (hpairs : ∀ k : Fin 45, pairsOf k =
      (List.finRange m).flatMap fun i =>
        ((List.finRange m).filter fun j => decide (classOf i j = k)).map fun j => (i, j))
    (v : Fin m → ℤ) (k : Fin 45) :
    classQuadPairsZ (pairsOf k) v = classQuadZ classOf v k := by
  unfold classQuadPairsZ classQuadZ
  rw [hpairs k]
  have hgen : ∀ ls : List (Fin m),
      ((ls.flatMap fun i =>
        ((List.finRange m).filter fun j => decide (classOf i j = k)).map fun j => (i, j)).map
        fun p => v p.1 * v p.2).sum =
      (ls.map fun i => ((List.finRange m).map fun j => if classOf i j = k then v i * v j else 0).sum).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons i is ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        List.map_map, Function.comp_def]
      rw [ih]; congr 1
      have hf := list_sum_map_filter_ite (List.finRange m) (fun j => decide (classOf i j = k))
        (fun j => v i * v j)
      simpa [decide_eq_true_eq] using hf
  exact hgen (List.finRange m)

lemma accumBlockPairsZ_eq_accumBlockZ {m : ℕ} (classOf : Fin m → Fin m → Fin 45)
    (pairsOf : Fin 45 → List (Fin m × Fin m))
    (hpairs : ∀ k : Fin 45, pairsOf k =
      (List.finRange m).flatMap fun i =>
        ((List.finRange m).filter fun j => decide (classOf i j = k)).map fun j => (i, j))
    (terms : List (SosTermZ m)) (k : Fin 45) :
    accumBlockPairsZ pairsOf terms k = accumBlockZ classOf terms k := by
  unfold accumBlockPairsZ accumBlockZ
  congr 1; refine List.map_congr_left fun t _ => ?_
  rw [classQuadPairsZ_eq_classQuadZ classOf pairsOf hpairs]

lemma evalBlockSOS_eq_sum_classes {m : ℕ} (T : Fin 4 → M ι) (hT : IsInvFamily T)
    (ws : Fin m → Word4) (classOf : Fin m → Fin m → Fin 45)
    (hclass : ∀ i j, symAvgTr T ((ws i).reverse ++ ws j) = symAvgTr T (canonWords (classOf i j)))
    (mult : ℝ) (terms : List (SosTermZ m)) :
    evalBlockSOS T ws mult terms =
      ∑ k : Fin 45, (mult * (accumBlockZ classOf terms k : ℝ)) * symAvgTr T (canonWords k) := by
  have hterm : ∀ t : SosTermZ m,
      (1 / 24 : ℝ) * ∑ σ : Equiv.Perm (Fin 4),
        (t.1 : ℝ) * ns (∑ i : Fin m, (((t.2 i : ℤ) : ℝ) : ℂ) • evalWord (T ∘ σ) (ws i)) =
      ∑ k : Fin 45,
        (((t.1 : ℤ) * classQuadZ classOf t.2 k : ℤ) : ℝ) * symAvgTr T (canonWords k) := by
    intro t
    have hns : ∀ σ : Equiv.Perm (Fin 4),
        ns (∑ i : Fin m, (((t.2 i : ℤ) : ℝ) : ℂ) • evalWord (T ∘ σ) (ws i)) =
        ∑ i : Fin m, ∑ j : Fin m,
          ((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ) *
            tr (evalWord (T ∘ σ) ((ws i).reverse ++ ws j)) := by
      intro σ
      rw [ns_sum_smul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [evalWord_append, evalWord_reverse (T ∘ σ) (isInvFamily_comp T hT σ)]
    simp_rw [hns]
    rw [← Finset.mul_sum]
    have hswap : ∀ i : Fin m,
        ∑ σ : Equiv.Perm (Fin 4), ∑ j : Fin m,
          (1 / 24 : ℝ) * ((t.1 : ℝ) *
            (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ) *
              tr (evalWord (T ∘ σ) ((ws i).reverse ++ ws j)))) =
        ∑ j : Fin m,
          (t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ)) *
            symAvgTr T ((ws i).reverse ++ ws j) := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold symAvgTr
      have hfactor : ∀ σ : Equiv.Perm (Fin 4),
          (1 / 24 : ℝ) * ((t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ) *
            tr (evalWord (T ∘ σ) ((ws i).reverse ++ ws j)))) =
          ((t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ))) *
            ((1 / 24 : ℝ) * tr (evalWord (T ∘ σ) ((ws i).reverse ++ ws j))) := by
        intro σ; ring
      simp_rw [hfactor, ← Finset.mul_sum]
    have hlhs : (1 / 24 : ℝ) * ((t.1 : ℝ) * ∑ σ : Equiv.Perm (Fin 4),
          ∑ i : Fin m, ∑ j : Fin m,
            ((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ) *
              tr (evalWord (T ∘ σ) ((ws i).reverse ++ ws j))) =
        ∑ i : Fin m, ∑ j : Fin m,
          (t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ)) *
            symAvgTr T (canonWords (classOf i j)) := by
      calc
        _ = ∑ σ : Equiv.Perm (Fin 4), ∑ i : Fin m, ∑ j : Fin m,
              (1 / 24 : ℝ) * ((t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ) *
                tr (evalWord (T ∘ σ) ((ws i).reverse ++ ws j)))) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
        _ = ∑ i : Fin m, ∑ σ : Equiv.Perm (Fin 4), ∑ j : Fin m,
              (1 / 24 : ℝ) * ((t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ) *
                tr (evalWord (T ∘ σ) ((ws i).reverse ++ ws j)))) := by
            rw [Finset.sum_comm]
        _ = ∑ i : Fin m, ∑ j : Fin m,
              (t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ)) *
                symAvgTr T (canonWords (classOf i j)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hswap i]
            refine Finset.sum_congr rfl fun j _ => by rw [hclass i j]
    have hsplit_k : ∑ i : Fin m, ∑ j : Fin m,
        (t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ)) *
          symAvgTr T (canonWords (classOf i j)) =
      ∑ k : Fin 45,
        (((t.1 : ℤ) * classQuadZ classOf t.2 k : ℤ) : ℝ) *
          symAvgTr T (canonWords k) := by
      have h1 : ∀ i j : Fin m,
          (t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ)) *
            symAvgTr T (canonWords (classOf i j)) =
          ∑ k : Fin 45, if classOf i j = k then
            (t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ)) *
              symAvgTr T (canonWords k) else 0 := by
        intro i j
        rw [Finset.sum_eq_single (classOf i j)]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simp_rw [h1]
      have hswap2 : ∀ k : Fin 45,
          (∑ i : Fin m, ∑ j : Fin m, if classOf i j = k then
              (t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ)) *
                symAvgTr T (canonWords k) else 0) =
          (((t.1 : ℤ) * classQuadZ classOf t.2 k : ℤ) : ℝ) *
            symAvgTr T (canonWords k) := by
        intro k
        rw [classQuadZ_eq_sum]
        push_cast
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
      calc
        ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin 45,
            (if classOf i j = k then (t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ)) *
              symAvgTr T (canonWords k) else 0)
            = ∑ i : Fin m, ∑ k : Fin 45, ∑ j : Fin m,
                (if classOf i j = k then (t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ)) *
                  symAvgTr T (canonWords k) else 0) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k : Fin 45, ∑ i : Fin m, ∑ j : Fin m,
                (if classOf i j = k then (t.1 : ℝ) * (((t.2 i : ℤ) : ℝ) * ((t.2 j : ℤ) : ℝ)) *
                  symAvgTr T (canonWords k) else 0) := Finset.sum_comm
        _ = ∑ k : Fin 45, (((t.1 : ℤ) * classQuadZ classOf t.2 k : ℤ) : ℝ) *
            symAvgTr T (canonWords k) := Finset.sum_congr rfl fun k _ => hswap2 k
    linarith [hlhs, hsplit_k]
  unfold evalBlockSOS accumBlockZ
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih ⊢
    rw [mul_add]
    have hcast : ∀ k : Fin 45,
        (mult * ((((t.1 : ℤ) * classQuadZ classOf t.2 k +
          (ts.map fun u => (u.1 : ℤ) * classQuadZ classOf u.2 k).sum : ℤ) : ℝ))) *
          symAvgTr T (canonWords k) =
        mult * (((t.1 : ℤ) * classQuadZ classOf t.2 k : ℤ) : ℝ) *
          symAvgTr T (canonWords k) +
        (mult * ((ts.map fun u => (u.1 : ℤ) * classQuadZ classOf u.2 k).sum : ℝ)) *
          symAvgTr T (canonWords k) := by
      intro k; push_cast; ring
    simp_rw [hcast, Finset.sum_add_distrib]
    rw [← ih]
    congr 1
    rw [mul_assoc, hterm t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring

/-- **Master 5-Block Per-Block Integer Soundness Theorem (`Full-5 + Hex6`, 45 classes).**
    Each block `b ∈ {0,1,2,3,4}` independently verifies `accumBlockPairsZ pb tb k * gDb = Bb k * Lb`
    in pure GMP integer arithmetic (`decide`, zero `ℚ`/`Nat.gcd`), reducing its contribution to
    tiny-denominator class totals `Bb k / gDb`. A single tiny integer check then combines the 5 blocks
    into an unconditional moment inequality for EVERY finite-dimensional 4-involution family `T`. -/
theorem full5_hex6_cert_sound_perBlockZ
    {m0 m1 m2 m3 m4 : ℕ}
    (ws0 : Fin m0 → Word4) (c0 : Fin m0 → Fin m0 → Fin 45) (p0 : Fin 45 → List (Fin m0 × Fin m0))
    (ws1 : Fin m1 → Word4) (c1 : Fin m1 → Fin m1 → Fin 45) (p1 : Fin 45 → List (Fin m1 × Fin m1))
    (ws2 : Fin m2 → Word4) (c2 : Fin m2 → Fin m2 → Fin 45) (p2 : Fin 45 → List (Fin m2 × Fin m2))
    (ws3 : Fin m3 → Word4) (c3 : Fin m3 → Fin m3 → Fin 45) (p3 : Fin 45 → List (Fin m3 × Fin m3))
    (ws4 : Fin m4 → Word4) (c4 : Fin m4 → Fin m4 → Fin 45) (p4 : Fin 45 → List (Fin m4 × Fin m4))
    (hp0 : ∀ k, p0 k = (List.finRange m0).flatMap fun i =>
      ((List.finRange m0).filter fun j => decide (c0 i j = k)).map fun j => (i, j))
    (hp1 : ∀ k, p1 k = (List.finRange m1).flatMap fun i =>
      ((List.finRange m1).filter fun j => decide (c1 i j = k)).map fun j => (i, j))
    (hp2 : ∀ k, p2 k = (List.finRange m2).flatMap fun i =>
      ((List.finRange m2).filter fun j => decide (c2 i j = k)).map fun j => (i, j))
    (hp3 : ∀ k, p3 k = (List.finRange m3).flatMap fun i =>
      ((List.finRange m3).filter fun j => decide (c3 i j = k)).map fun j => (i, j))
    (hp4 : ∀ k, p4 k = (List.finRange m4).flatMap fun i =>
      ((List.finRange m4).filter fun j => decide (c4 i j = k)).map fun j => (i, j))
    (T : Fin 4 → M ι) (hT : IsInvFamily T)
    (hc0 : ∀ i j, symAvgTr T ((ws0 i).reverse ++ ws0 j) = symAvgTr T (canonWords (c0 i j)))
    (hc1 : ∀ i j, symAvgTr T ((ws1 i).reverse ++ ws1 j) = symAvgTr T (canonWords (c1 i j)))
    (hc2 : ∀ i j, symAvgTr T ((ws2 i).reverse ++ ws2 j) = symAvgTr T (canonWords (c2 i j)))
    (hc3 : ∀ i j, symAvgTr T ((ws3 i).reverse ++ ws3 j) = symAvgTr T (canonWords (c3 i j)))
    (hc4 : ∀ i j, symAvgTr T ((ws4 i).reverse ++ ws4 j) = symAvgTr T (canonWords (c4 i j)))
    (t0 : List (SosTermZ m0)) (L0 gD0 : ℕ) (hL0 : 0 < L0) (hgD0 : 0 < gD0) (B0 : Fin 45 → ℤ)
    (hb0 : ∀ k, accumBlockPairsZ p0 t0 k * (gD0 : ℤ) = B0 k * (L0 : ℤ))
    (t1 : List (SosTermZ m1)) (L1 gD1 : ℕ) (hL1 : 0 < L1) (hgD1 : 0 < gD1) (B1 : Fin 45 → ℤ)
    (hb1 : ∀ k, accumBlockPairsZ p1 t1 k * (gD1 : ℤ) = B1 k * (L1 : ℤ))
    (t2 : List (SosTermZ m2)) (L2 gD2 : ℕ) (hL2 : 0 < L2) (hgD2 : 0 < gD2) (B2 : Fin 45 → ℤ)
    (hb2 : ∀ k, accumBlockPairsZ p2 t2 k * (gD2 : ℤ) = B2 k * (L2 : ℤ))
    (t3 : List (SosTermZ m3)) (L3 gD3 : ℕ) (hL3 : 0 < L3) (hgD3 : 0 < gD3) (B3 : Fin 45 → ℤ)
    (hb3 : ∀ k, accumBlockPairsZ p3 t3 k * (gD3 : ℤ) = B3 k * (L3 : ℤ))
    (t4 : List (SosTermZ m4)) (L4 gD4 : ℕ) (hL4 : 0 < L4) (hgD4 : 0 < gD4) (B4 : Fin 45 → ℤ)
    (hb4 : ∀ k, accumBlockPairsZ p4 t4 k * (gD4 : ℤ) = B4 k * (L4 : ℤ))
    (G s0 s1 s2 s3 s4 : ℕ) (hG : 0 < G)
    (hs0 : s0 * gD0 = G) (hs1 : s1 * gD1 = G) (hs2 : s2 * gD2 = G)
    (hs3 : s3 * gD3 = G) (hs4 : s4 * gD4 = G)
    (cidZ cplZ chxZ chx2Z : ℤ)
    (hmatch : ∀ k : Fin 45,
      (s0 : ℤ) * B0 k + (s1 : ℤ) * B1 k + (s2 : ℤ) * B2 k +
        (s3 : ℤ) * B3 k + (s4 : ℤ) * B4 k =
        if k = 0 then cidZ else if k = 1 then cplZ
        else if k = 2 then chxZ else if k = 3 then chx2Z else 0) :
    0 ≤ (cidZ : ℝ) * dim ι + ((cplZ : ℝ) / 12) * pairSum T +
        ((chxZ : ℝ) / 24) * hexSum T + ((chx2Z : ℝ) / 24) * hexSqSum T := by
  have hL0r : (0 : ℝ) < (L0 : ℝ) := by exact_mod_cast hL0
  have hL1r : (0 : ℝ) < (L1 : ℝ) := by exact_mod_cast hL1
  have hL2r : (0 : ℝ) < (L2 : ℝ) := by exact_mod_cast hL2
  have hL3r : (0 : ℝ) < (L3 : ℝ) := by exact_mod_cast hL3
  have hL4r : (0 : ℝ) < (L4 : ℝ) := by exact_mod_cast hL4
  have hgD0r : (0 : ℝ) < (gD0 : ℝ) := by exact_mod_cast hgD0
  have hgD1r : (0 : ℝ) < (gD1 : ℝ) := by exact_mod_cast hgD1
  have hgD2r : (0 : ℝ) < (gD2 : ℝ) := by exact_mod_cast hgD2
  have hgD3r : (0 : ℝ) < (gD3 : ℝ) := by exact_mod_cast hgD3
  have hgD4r : (0 : ℝ) < (gD4 : ℝ) := by exact_mod_cast hgD4
  have hGr : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  have hnn : 0 ≤ evalBlockSOS T ws0 ((G : ℝ) / (L0 : ℝ)) t0 +
      evalBlockSOS T ws1 ((G : ℝ) / (L1 : ℝ)) t1 +
      evalBlockSOS T ws2 ((G : ℝ) / (L2 : ℝ)) t2 +
      evalBlockSOS T ws3 ((G : ℝ) / (L3 : ℝ)) t3 +
      evalBlockSOS T ws4 ((G : ℝ) / (L4 : ℝ)) t4 := by
    refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_
    · exact evalBlockSOS_nonneg T ws0 _ (by positivity) t0
    · exact evalBlockSOS_nonneg T ws1 _ (by positivity) t1
    · exact evalBlockSOS_nonneg T ws2 _ (by positivity) t2
    · exact evalBlockSOS_nonneg T ws3 _ (by positivity) t3
    · exact evalBlockSOS_nonneg T ws4 _ (by positivity) t4
  rw [evalBlockSOS_eq_sum_classes T hT ws0 c0 hc0 _ t0,
      evalBlockSOS_eq_sum_classes T hT ws1 c1 hc1 _ t1,
      evalBlockSOS_eq_sum_classes T hT ws2 c2 hc2 _ t2,
      evalBlockSOS_eq_sum_classes T hT ws3 c3 hc3 _ t3,
      evalBlockSOS_eq_sum_classes T hT ws4 c4 hc4 _ t4] at hnn
  have hblk_eq : ∀ (m : ℕ) (c : Fin m → Fin m → Fin 45) (p : Fin 45 → List (Fin m × Fin m))
      (hp : ∀ k, p k = (List.finRange m).flatMap fun i =>
        ((List.finRange m).filter fun j => decide (c i j = k)).map fun j => (i, j))
      (t : List (SosTermZ m)) (L gD s : ℕ) (hLr : (0 : ℝ) < (L : ℝ)) (_hgDr : (0 : ℝ) < (gD : ℝ))
      (B : Fin 45 → ℤ) (hb : ∀ k, accumBlockPairsZ p t k * (gD : ℤ) = B k * (L : ℤ))
      (hs : s * gD = G) (k : Fin 45),
      (G : ℝ) / (L : ℝ) * (accumBlockZ c t k : ℝ) = (s : ℝ) * (B k : ℝ) := by
    intro m c p hp t L gD s hLr _hgDr B hb hs k
    have h1 : (accumBlockZ c t k : ℝ) * (gD : ℝ) = (B k : ℝ) * (L : ℝ) := by
      have hzk := hb k
      rw [accumBlockPairsZ_eq_accumBlockZ c p hp t k] at hzk
      exact_mod_cast hzk
    have hGeq : (G : ℝ) = (s : ℝ) * (gD : ℝ) := by exact_mod_cast hs.symm
    rw [hGeq]
    have hLne : (L : ℝ) ≠ 0 := hLr.ne'
    field_simp [hLne]
    linear_combination (s : ℝ) * h1
  have hcomb :
      (∑ k : Fin 45, ((G : ℝ) / (L0 : ℝ) * (accumBlockZ c0 t0 k : ℝ)) * symAvgTr T (canonWords k)) +
      (∑ k : Fin 45, ((G : ℝ) / (L1 : ℝ) * (accumBlockZ c1 t1 k : ℝ)) * symAvgTr T (canonWords k)) +
      (∑ k : Fin 45, ((G : ℝ) / (L2 : ℝ) * (accumBlockZ c2 t2 k : ℝ)) * symAvgTr T (canonWords k)) +
      (∑ k : Fin 45, ((G : ℝ) / (L3 : ℝ) * (accumBlockZ c3 t3 k : ℝ)) * symAvgTr T (canonWords k)) +
      (∑ k : Fin 45, ((G : ℝ) / (L4 : ℝ) * (accumBlockZ c4 t4 k : ℝ)) * symAvgTr T (canonWords k)) =
      (cidZ : ℝ) * dim ι + ((cplZ : ℝ) / 12) * pairSum T +
        ((chxZ : ℝ) / 24) * hexSum T + ((chx2Z : ℝ) / 24) * hexSqSum T := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hpoint : ∀ k : Fin 45,
        ((G : ℝ) / (L0 : ℝ) * (accumBlockZ c0 t0 k : ℝ)) * symAvgTr T (canonWords k) +
        ((G : ℝ) / (L1 : ℝ) * (accumBlockZ c1 t1 k : ℝ)) * symAvgTr T (canonWords k) +
        ((G : ℝ) / (L2 : ℝ) * (accumBlockZ c2 t2 k : ℝ)) * symAvgTr T (canonWords k) +
        ((G : ℝ) / (L3 : ℝ) * (accumBlockZ c3 t3 k : ℝ)) * symAvgTr T (canonWords k) +
        ((G : ℝ) / (L4 : ℝ) * (accumBlockZ c4 t4 k : ℝ)) * symAvgTr T (canonWords k) =
        ((if k = 0 then cidZ else if k = 1 then cplZ
          else if k = 2 then chxZ else if k = 3 then chx2Z else 0 : ℤ) : ℝ) *
          symAvgTr T (canonWords k) := by
      intro k
      have e0 := hblk_eq m0 c0 p0 hp0 t0 L0 gD0 s0 hL0r hgD0r B0 hb0 hs0 k
      have e1 := hblk_eq m1 c1 p1 hp1 t1 L1 gD1 s1 hL1r hgD1r B1 hb1 hs1 k
      have e2 := hblk_eq m2 c2 p2 hp2 t2 L2 gD2 s2 hL2r hgD2r B2 hb2 hs2 k
      have e3 := hblk_eq m3 c3 p3 hp3 t3 L3 gD3 s3 hL3r hgD3r B3 hb3 hs3 k
      have e4 := hblk_eq m4 c4 p4 hp4 t4 L4 gD4 s4 hL4r hgD4r B4 hb4 hs4 k
      rw [e0, e1, e2, e3, e4]
      have hm : ((s0 : ℝ) * (B0 k : ℝ) + (s1 : ℝ) * (B1 k : ℝ) + (s2 : ℝ) * (B2 k : ℝ) +
          (s3 : ℝ) * (B3 k : ℝ) + (s4 : ℝ) * (B4 k : ℝ)) =
          ((if k = 0 then cidZ else if k = 1 then cplZ
            else if k = 2 then chxZ else if k = 3 then chx2Z else 0 : ℤ) : ℝ) := by
        exact_mod_cast hmatch k
      calc
        _ = ((s0 : ℝ) * (B0 k : ℝ) + (s1 : ℝ) * (B1 k : ℝ) + (s2 : ℝ) * (B2 k : ℝ) +
            (s3 : ℝ) * (B3 k : ℝ) + (s4 : ℝ) * (B4 k : ℝ)) * symAvgTr T (canonWords k) := by ring
        _ = _ := by rw [hm]
    simp_rw [hpoint]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hrest : ∑ x : Fin 41,
        ((if x.succ.succ.succ.succ = (0 : Fin 45) then cidZ
          else if x.succ.succ.succ.succ = 1 then cplZ
          else if x.succ.succ.succ.succ = 2 then chxZ
          else if x.succ.succ.succ.succ = 3 then chx2Z else 0 : ℤ) : ℝ) *
          symAvgTr T (canonWords x.succ.succ.succ.succ) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have h0 : x.succ.succ.succ.succ ≠ (0 : Fin 45) := by fin_cases x <;> decide
      have h1 : x.succ.succ.succ.succ ≠ (1 : Fin 45) := by fin_cases x <;> decide
      have h2 : x.succ.succ.succ.succ ≠ (2 : Fin 45) := by fin_cases x <;> decide
      have h3 : x.succ.succ.succ.succ ≠ (3 : Fin 45) := by fin_cases x <;> decide
      simp [h0, h1, h2, h3]
    rw [hrest]
    have hsucc2 : (Fin.succ (2 : Fin 44) : Fin 45) = 3 := by decide
    simp only [Fin.isValue, ite_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hsucc2,
      show (1 : Fin 45) ≠ 0 by decide, show (2 : Fin 45) ≠ 0 by decide,
      show (2 : Fin 45) ≠ 1 by decide, show (3 : Fin 45) ≠ 0 by decide,
      show (3 : Fin 45) ≠ 1 by decide, show (3 : Fin 45) ≠ 2 by decide,
      ite_false, add_zero]
    rw [symAvgTr_id T]
    have hpl := symAvgTr_pl T
    have hhx := symAvgTr_hx T
    have hhx2 := symAvgTr_hxSq T
    rw [← hpl, ← hhx, ← hhx2]
    ring
  linarith

end WordEval

/-! ### Exact Clifford Central-Twist Symmetry: `(M2, M3) ↦ (-M2, -M3)` -/

section CliffordTwist

/-- Explicit `4 × 4` Hermitian unitary anticommuting Clifford matrices `γ₀, γ₁, γ₂, γ₃ ∈ M_4(ℂ)`:
    `γ₀ = σ_x ⊗ I₂`, `γ₁ = σ_z ⊗ σ_x`, `γ₂ = σ_z ⊗ σ_y`, `γ₃ = σ_z ⊗ σ_z`. -/
def gamma4 : Fin 4 → M (Fin 4)
  | ⟨0, _⟩ => !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
  | ⟨1, _⟩ => !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0]
  | ⟨2, _⟩ => !![0, -Complex.I, 0, 0; Complex.I, 0, 0, 0; 0, 0, 0, Complex.I; 0, 0, -Complex.I, 0]
  | ⟨3, _⟩ => !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]

lemma gamma4_isInv : IsInvFamily gamma4 := by
  constructor
  · intro i; fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [gamma4, Matrix.star_apply]
  · intro i; fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [gamma4, Matrix.mul_apply, Fin.sum_univ_four]

lemma gamma4_anticomm_pair (i j : Fin 4) (h : (i, j) ∈ [(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]) :
    gamma4 i * gamma4 j = -(gamma4 j * gamma4 i) := by
  rcases List.mem_cons.mp h with h | h
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    ext a b; fin_cases a <;> fin_cases b <;> simp [gamma4, Matrix.mul_apply, Fin.sum_univ_four]
  · rcases List.mem_cons.mp h with h | h
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      ext a b; fin_cases a <;> fin_cases b <;> simp [gamma4, Matrix.mul_apply, Fin.sum_univ_four]
    · rcases List.mem_cons.mp h with h | h
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        ext a b; fin_cases a <;> fin_cases b <;> simp [gamma4, Matrix.mul_apply, Fin.sum_univ_four]
      · rcases List.mem_cons.mp h with h | h
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          ext a b; fin_cases a <;> fin_cases b <;> simp [gamma4, Matrix.mul_apply, Fin.sum_univ_four]
        · rcases List.mem_cons.mp h with h | h
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            ext a b; fin_cases a <;> fin_cases b <;> simp [gamma4, Matrix.mul_apply, Fin.sum_univ_four]
          · rcases List.mem_singleton.mp h with h
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            ext a b; fin_cases a <;> fin_cases b <;> simp [gamma4, Matrix.mul_apply, Fin.sum_univ_four]

lemma gamma4_anticomm (i j : Fin 4) (hij : i ≠ j) :
    gamma4 i * gamma4 j = -(gamma4 j * gamma4 i) := by
  have hlt : i < j ∨ j < i := lt_or_gt_of_ne hij
  rcases hlt with h | h
  · exact gamma4_anticomm_pair i j (by revert i j h; decide)
  · have h' := gamma4_anticomm_pair j i (by revert i j h; decide)
    rw [h', neg_neg]

lemma gamma4_pair_sq (i j : Fin 4) (hij : i ≠ j) :
    (gamma4 i * gamma4 j) * (gamma4 i * gamma4 j) = -(1 : M (Fin 4)) := by
  calc
    (gamma4 i * gamma4 j) * (gamma4 i * gamma4 j)
      = gamma4 i * (gamma4 j * gamma4 i) * gamma4 j := by simp only [Matrix.mul_assoc]
    _ = gamma4 i * (-(gamma4 i * gamma4 j)) * gamma4 j := by rw [gamma4_anticomm j i hij.symm]
    _ = -((gamma4 i * gamma4 i) * (gamma4 j * gamma4 j)) := by simp [Matrix.mul_assoc]
    _ = -(1 : M (Fin 4)) := by rw [gamma4_isInv.2 i, gamma4_isInv.2 j, Matrix.one_mul]

lemma gamma4_triple_sq (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (gamma4 i * gamma4 j * gamma4 k) * (gamma4 i * gamma4 j * gamma4 k) = -(1 : M (Fin 4)) := by
  have h1 : gamma4 k * gamma4 i = -(gamma4 i * gamma4 k) := gamma4_anticomm k i hik.symm
  have h2 : gamma4 j * gamma4 i = -(gamma4 i * gamma4 j) := gamma4_anticomm j i hij.symm
  calc
    (gamma4 i * gamma4 j * gamma4 k) * (gamma4 i * gamma4 j * gamma4 k)
      = gamma4 i * gamma4 j * (gamma4 k * gamma4 i) * gamma4 j * gamma4 k := by simp only [Matrix.mul_assoc]
    _ = -(gamma4 i * (gamma4 j * gamma4 i) * gamma4 k * gamma4 j * gamma4 k) := by
        rw [h1]; simp [Matrix.mul_assoc]
    _ = (gamma4 i * gamma4 i) * (gamma4 j * gamma4 k * gamma4 j * gamma4 k) := by
        rw [h2]; simp [Matrix.mul_assoc]
    _ = (gamma4 j * gamma4 k) * (gamma4 j * gamma4 k) := by
        rw [gamma4_isInv.2 i, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = -(1 : M (Fin 4)) := gamma4_pair_sq j k hjk

/-- Kronecker product `A ⊗ B` on `Fin 4 × ι`. -/
def kron4 {ι : Type*} (A : M (Fin 4)) (B : M ι) : M (Fin 4 × ι) :=
  Matrix.of fun (a, x) (b, y) => A a b * B x y

lemma kron4_mul {ι : Type*} [Fintype ι] (A₁ A₂ : M (Fin 4)) (B₁ B₂ : M ι) :
    kron4 A₁ B₁ * kron4 A₂ B₂ = kron4 (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [kron4, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun z _ => by ring

lemma kron4_star {ι : Type*} (A : M (Fin 4)) (B : M ι) :
    star (kron4 A B) = kron4 (star A) (star B) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp [kron4, Matrix.star_apply]

lemma kron4_one {ι : Type*} [DecidableEq ι] :
    kron4 (1 : M (Fin 4)) (1 : M ι) = 1 := by
  ext ⟨a, x⟩ ⟨b, y⟩
  by_cases h1 : a = b <;> by_cases h2 : x = y <;> simp [kron4, Matrix.one_apply, h1, h2]

lemma tr_kron4_neg_one {ι : Type*} [Fintype ι] (B : M ι) :
    tr (kron4 (-(1 : M (Fin 4))) B) = -4 * tr B := by
  unfold tr kron4
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Matrix.neg_apply,
    Matrix.one_apply, ite_true, Fintype.sum_prod_type, neg_mul, one_mul, Finset.sum_neg_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Complex.neg_re,
    Complex.mul_re, Complex.natCast_re, Complex.natCast_im]
  ring

/-- The Clifford central twist `T_μ ↦ γ_μ ⊗ T_μ` on `Fin 4 × ι`. -/
def cliffordTwist {ι : Type*} (T : Fin 4 → M ι) (μ : Fin 4) : M (Fin 4 × ι) :=
  kron4 (gamma4 μ) (T μ)

lemma cliffordTwist_isInv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin 4 → M ι) (hT : IsInvFamily T) :
    IsInvFamily (cliffordTwist T) := by
  constructor
  · intro μ; unfold cliffordTwist; rw [kron4_star, gamma4_isInv.1 μ, hT.1 μ]
  · intro μ; unfold cliffordTwist; rw [kron4_mul, gamma4_isInv.2 μ, hT.2 μ, kron4_one]

lemma cliffordTwist_M2 {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Fin 4 → M ι) :
    M2 (cliffordTwist T) = -M2 T := by
  unfold M2 pairSum cliffordTwist dim
  have hterm : ∀ i : Fin 4, ∀ j ∈ Finset.univ.erase i,
      tr ((kron4 (gamma4 i) (T i) * kron4 (gamma4 j) (T j)) *
          (kron4 (gamma4 i) (T i) * kron4 (gamma4 j) (T j))) =
      -4 * tr ((T i * T j) * (T i * T j)) := by
    intro i j hj
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [kron4_mul, kron4_mul, gamma4_pair_sq i j hij, tr_kron4_neg_one]
  have hsum :
      (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
        tr ((kron4 (gamma4 i) (T i) * kron4 (gamma4 j) (T j)) *
            (kron4 (gamma4 i) (T i) * kron4 (gamma4 j) (T j)))) =
      -4 * (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, tr ((T i * T j) * (T i * T j))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => hterm i j hj
  rw [hsum]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  ring

lemma cliffordTwist_M3 {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Fin 4 → M ι) :
    M3 (cliffordTwist T) = -M3 T := by
  unfold M3 hexSum cliffordTwist dim
  have hterm : ∀ i : Fin 4, ∀ j ∈ Finset.univ.erase i, ∀ k ∈ (Finset.univ.erase i).erase j,
      tr ((kron4 (gamma4 i) (T i) * kron4 (gamma4 j) (T j) * kron4 (gamma4 k) (T k)) *
          (kron4 (gamma4 i) (T i) * kron4 (gamma4 j) (T j) * kron4 (gamma4 k) (T k))) =
      -4 * tr ((T i * T j * T k) * (T i * T j * T k)) := by
    intro i j hj k hk
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
    have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
    rw [kron4_mul, kron4_mul, kron4_mul, gamma4_triple_sq i j k hij hik hjk, tr_kron4_neg_one]
  have hsum :
      (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        tr ((kron4 (gamma4 i) (T i) * kron4 (gamma4 j) (T j) * kron4 (gamma4 k) (T k)) *
            (kron4 (gamma4 i) (T i) * kron4 (gamma4 j) (T j) * kron4 (gamma4 k) (T k)))) =
      -4 * (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        tr ((T i * T j * T k) * (T i * T j * T k))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => hterm i j hj k hk
  rw [hsum]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-! ### Direct-Sum Convexity of Finite-Dimensional Involution Families -/

/-- Block-diagonal direct sum `A ⊕ B` on `ι₁ ⊕ ι₂`. -/
def blockSum {ι₁ ι₂ : Type*} (A : M ι₁) (B : M ι₂) : M (ι₁ ⊕ ι₂) :=
  Matrix.of fun x y =>
    match x, y with
    | Sum.inl i, Sum.inl j => A i j
    | Sum.inr i, Sum.inr j => B i j
    | _, _ => 0

lemma blockSum_mul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A₁ A₂ : M ι₁) (B₁ B₂ : M ι₂) :
    blockSum A₁ B₁ * blockSum A₂ B₂ = blockSum (A₁ * A₂) (B₁ * B₂) := by
  ext x y
  cases x <;> cases y <;>
    simp [blockSum, Matrix.mul_apply, Fintype.sum_sum_type]

lemma blockSum_star {ι₁ ι₂ : Type*} (A : M ι₁) (B : M ι₂) :
    star (blockSum A B) = blockSum (star A) (star B) := by
  ext x y
  cases x <;> cases y <;> simp [blockSum, Matrix.star_apply]

lemma blockSum_one {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] :
    blockSum (1 : M ι₁) (1 : M ι₂) = 1 := by
  ext x y
  cases x <;> cases y <;> simp [blockSum, Matrix.one_apply]

lemma tr_blockSum {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (A : M ι₁) (B : M ι₂) :
    tr (blockSum A B) = tr A + tr B := by
  unfold tr blockSum
  simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]

def invDirectSum {ι₁ ι₂ : Type*} (T₁ : Fin 4 → M ι₁) (T₂ : Fin 4 → M ι₂) (μ : Fin 4) :
    M (ι₁ ⊕ ι₂) :=
  blockSum (T₁ μ) (T₂ μ)

lemma invDirectSum_isInv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (T₁ : Fin 4 → M ι₁) (h₁ : IsInvFamily T₁)
    (T₂ : Fin 4 → M ι₂) (h₂ : IsInvFamily T₂) :
    IsInvFamily (invDirectSum T₁ T₂) := by
  constructor
  · intro μ; unfold invDirectSum; rw [blockSum_star, h₁.1 μ, h₂.1 μ]
  · intro μ; unfold invDirectSum; rw [blockSum_mul, h₁.2 μ, h₂.2 μ, blockSum_one]

lemma invDirectSum_pairSum {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (T₁ : Fin 4 → M ι₁) (T₂ : Fin 4 → M ι₂) :
    pairSum (invDirectSum T₁ T₂) = pairSum T₁ + pairSum T₂ := by
  unfold pairSum invDirectSum
  simp_rw [blockSum_mul, tr_blockSum, Finset.sum_add_distrib]

lemma invDirectSum_hexSum {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (T₁ : Fin 4 → M ι₁) (T₂ : Fin 4 → M ι₂) :
    hexSum (invDirectSum T₁ T₂) = hexSum T₁ + hexSum T₂ := by
  unfold hexSum invDirectSum
  simp_rw [blockSum_mul, tr_blockSum, Finset.sum_add_distrib]

/-- `k`-fold block copy `I_k ⊗ T` on `Fin k × ι`: preserves `IsInvFamily`, `M2`, `M3`, scales `dim` by `k`. -/
def invCopy (k : ℕ) {ι : Type*} (T : Fin 4 → M ι) (μ : Fin 4) : M (Fin k × ι) :=
  Matrix.of fun (a, x) (b, y) => if a = b then T μ x y else 0

lemma invCopy_mul (k : ℕ) {ι : Type*} [Fintype ι] (A B : M ι) :
    (Matrix.of fun (a, x) (b, y) => if a = b then A x y else 0 : M (Fin k × ι)) *
    (Matrix.of fun (a, x) (b, y) => if a = b then B x y else 0 : M (Fin k × ι)) =
    Matrix.of fun (a, x) (b, y) => if a = b then (A * B) x y else 0 := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  · intro c _ hca; simp [Ne.symm hca]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma invCopy_isInv (k : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin 4 → M ι) (hT : IsInvFamily T) :
    IsInvFamily (invCopy k T) := by
  constructor
  · intro μ; ext ⟨a, x⟩ ⟨b, y⟩
    simp only [invCopy, Matrix.star_apply, Matrix.of_apply]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true]
      exact congr_fun (congr_fun (hT.1 μ) x) y
    · simp [hab, Ne.symm hab]
  · intro μ
    unfold invCopy
    rw [invCopy_mul, hT.2 μ]
    ext ⟨a, x⟩ ⟨b, y⟩
    simp only [Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hab : a = b <;> by_cases hxy : x = y <;> simp [hab, hxy]

lemma tr_invCopy (k : ℕ) {ι : Type*} [Fintype ι] (A : M ι) :
    tr (Matrix.of fun (a, x) (b, y) => if a = b then A x y else 0 : M (Fin k × ι)) =
    (k : ℝ) * tr A := by
  unfold tr
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, ite_true, Fintype.sum_prod_type,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]

lemma invCopy_pairSum (k : ℕ) {ι : Type*} [Fintype ι] (T : Fin 4 → M ι) :
    pairSum (invCopy k T) = (k : ℝ) * pairSum T := by
  unfold pairSum invCopy
  simp_rw [invCopy_mul, tr_invCopy, ← Finset.mul_sum]

lemma invCopy_hexSum (k : ℕ) {ι : Type*} [Fintype ι] (T : Fin 4 → M ι) :
    hexSum (invCopy k T) = (k : ℝ) * hexSum T := by
  unfold hexSum invCopy
  simp_rw [invCopy_mul, tr_invCopy, ← Finset.mul_sum]

end CliffordTwist

/-! ### Covariant Directional Reflection Bridge on the Unit 4-Hypercube `[0,1]^4` -/

section HypercubeBridge

abbrev V4 := Fin 4 → Bool

def flipBit4 (v : V4) (μ : Fin 4) : V4 :=
  fun ν => if ν = μ then !(v μ) else v ν

lemma flipBit4_invol (v : V4) (μ : Fin 4) : flipBit4 (flipBit4 v μ) μ = v := by
  ext ν; by_cases h : ν = μ <;> simp [flipBit4, h]

lemma flipBit4_eq_iff (v w : V4) (μ : Fin 4) : flipBit4 v μ = w ↔ v = flipBit4 w μ := by
  constructor
  · intro h; rw [← h, flipBit4_invol]
  · intro h; rw [h, flipBit4_invol]

def orientLink4 {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) (v : V4) (μ : Fin 4) :
    Matrix (Fin N) (Fin N) ℂ :=
  if v μ = false then U v μ else star (U (flipBit4 v μ) μ)

lemma orientLink4_flip {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) (v : V4) (μ : Fin 4) :
    orientLink4 U (flipBit4 v μ) μ = star (orientLink4 U v μ) := by
  unfold orientLink4; cases hv : v μ <;> simp [flipBit4, hv, flipBit4_invol]

lemma orientLink4_mul_flip {N : ℕ}
    (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀ v μ, U v μ * star (U v μ) = 1 ∧ star (U v μ) * U v μ = 1)
    (v : V4) (μ : Fin 4) :
    orientLink4 U v μ * orientLink4 U (flipBit4 v μ) μ = 1 := by
  rw [orientLink4_flip]; unfold orientLink4
  cases hv : v μ
  · simp [(hU v μ).1]
  · simp [(hU (flipBit4 v μ) μ).2]

/-- The `16N × 16N` covariant directional reflection on `{0,1}^4 × {1,...,N}`. -/
def covReflection4 {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) (μ : Fin 4) :
    M (V4 × Fin N) :=
  Matrix.of fun (v, a) (w, b) =>
    if w = flipBit4 v μ then orientLink4 U v μ a b else 0

lemma covReflection4_isInv {N : ℕ}
    (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀ v μ, U v μ * star (U v μ) = 1 ∧ star (U v μ) * U v μ = 1) :
    IsInvFamily (covReflection4 U) := by
  constructor
  · intro μ
    ext ⟨v, a⟩ ⟨w, b⟩
    simp only [Matrix.star_apply, covReflection4, Matrix.of_apply]
    by_cases h : w = flipBit4 v μ
    · have h' : v = flipBit4 w μ := (flipBit4_eq_iff v w μ).mp h.symm
      rw [ite_eq_left_iff.mpr (fun hn => absurd h' hn), ite_eq_left_iff.mpr (fun hn => absurd h hn)]
      have hst : star (orientLink4 U w μ b a) = (star (orientLink4 U w μ)) a b := rfl
      rw [hst, ← orientLink4_flip, ← h']
    · have h' : ¬(v = flipBit4 w μ) := fun hc => h ((flipBit4_eq_iff v w μ).mpr hc).symm
      rw [ite_eq_right_iff.mpr (fun hp => absurd hp h'),
          ite_eq_right_iff.mpr (fun hp => absurd hp h), star_zero]
  · intro μ
    ext ⟨v, a⟩ ⟨w, b⟩
    simp only [Matrix.mul_apply, covReflection4, Matrix.of_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (flipBit4 v μ)]
    · by_cases hvw : v = w
      · subst hvw
        have hself : flipBit4 (flipBit4 v μ) μ = v := flipBit4_invol v μ
        have htriv : ∀ y : Fin N,
            (if flipBit4 v μ = flipBit4 v μ then orientLink4 U v μ a y else 0) *
              (if v = flipBit4 (flipBit4 v μ) μ then orientLink4 U (flipBit4 v μ) μ y b else 0) =
            orientLink4 U v μ a y * orientLink4 U (flipBit4 v μ) μ y b := by
          intro y
          rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn),
              ite_eq_left_iff.mpr (fun hn => absurd hself.symm hn)]
        rw [Finset.sum_congr rfl fun y _ => htriv y]
        have hmul := congr_fun (congr_fun (orientLink4_mul_flip U hU v μ) a) b
        simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
      · have hne : w ≠ flipBit4 (flipBit4 v μ) μ := by rw [flipBit4_invol]; exact Ne.symm hvw
        have hne' : (v, a) ≠ (w, b) := fun h => hvw (Prod.mk.inj h).1
        simp [hne, hne']
    · intro u _ hu; refine Finset.sum_eq_zero fun c _ => by simp [hu]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Normalized cell plaquette mean `m_C`, skew-hexagon mean `h_C`, squared skew-hexagon mean `h2_C`,
    and normalized Wilson actions `Sf_bar`, `Sh_bar` directly from `covReflection4`. -/
def cellPlaqMean4 {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  M2 (covReflection4 U)

def cellHexMean4 {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  M3 (covReflection4 U)

def cellHexSqMean4 {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  M3sq (covReflection4 U)

def cellSfBar4 {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  6 * (1 - cellPlaqMean4 U)

def cellShBar4 {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  4 * (1 - cellHexMean4 U)

/-- Vertex-based 6-link skew-hexagon holonomy `H_{v,ijk}` on `[0,1]^4`. -/
def hexHolonomy4 {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (v : V4) (i j k : Fin 4) : Matrix (Fin N) (Fin N) ℂ :=
  let v1 := flipBit4 v i
  let v2 := flipBit4 v1 j
  let v3 := flipBit4 v2 k
  let v4 := flipBit4 v3 i
  let v5 := flipBit4 v4 j
  orientLink4 U v i * orientLink4 U v1 j * orientLink4 U v2 k *
    orientLink4 U v3 i * orientLink4 U v4 j * orientLink4 U v5 k

lemma flipBit4_comm (v : V4) (i j : Fin 4) :
    flipBit4 (flipBit4 v i) j = flipBit4 (flipBit4 v j) i := by
  by_cases hij : i = j
  · subst hij; rfl
  · ext ν
    by_cases h1 : ν = i <;> by_cases h2 : ν = j <;>
      simp [flipBit4, h1, h2, hij, Ne.symm hij]

lemma flipBit4_hex_closed (v : V4) (i j k : Fin 4) :
    flipBit4 (flipBit4 (flipBit4 (flipBit4 (flipBit4 (flipBit4 v i) j) k) i) j) k = v := by
  rw [flipBit4_comm (flipBit4 (flipBit4 v i) j) k i,
      flipBit4_comm (flipBit4 v i) j i,
      flipBit4_invol v i,
      flipBit4_comm (flipBit4 v j) k j,
      flipBit4_invol v j,
      flipBit4_invol v k]

def blockShift4 {N : ℕ} (f : V4 → V4) (A : V4 → Matrix (Fin N) (Fin N) ℂ) : M (V4 × Fin N) :=
  Matrix.of fun (v, a) (w, b) => if w = f v then A v a b else 0

lemma covReflection4_eq_blockShift4 {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) (μ : Fin 4) :
    covReflection4 U μ = blockShift4 (fun v => flipBit4 v μ) (fun v => orientLink4 U v μ) := rfl

lemma blockShift4_mul {N : ℕ} (f g : V4 → V4) (A B : V4 → Matrix (Fin N) (Fin N) ℂ) :
    blockShift4 f A * blockShift4 g B =
    blockShift4 (fun v => g (f v)) (fun v => A v * B (f v)) := by
  ext ⟨v, a⟩ ⟨w, b⟩
  simp only [Matrix.mul_apply, blockShift4, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (f v)]
  · by_cases h : w = g (f v)
    · simp [h]
    · simp [h]
  · intro u _ hu; refine Finset.sum_eq_zero fun c _ => by simp [hu]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Block-diagonal evaluation of `(covReflection4 U i * covReflection4 U j * covReflection4 U k)^2`:
    its `(v, a), (w, b)` entry is `hexHolonomy4 U v i j k a b` if `w = v`, and `0` otherwise! -/
lemma covReflection4_hex_block_diag {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (i j k : Fin 4) :
    ((covReflection4 U i * covReflection4 U j * covReflection4 U k) *
     (covReflection4 U i * covReflection4 U j * covReflection4 U k)) =
    blockShift4 id (fun v => hexHolonomy4 U v i j k) := by
  simp only [covReflection4_eq_blockShift4, blockShift4_mul]
  ext ⟨v, a⟩ ⟨w, b⟩
  simp only [blockShift4, Matrix.of_apply, id_eq, hexHolonomy4, flipBit4_hex_closed, Matrix.mul_assoc]

lemma covReflection4_hex_tr {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (i j k : Fin 4) :
    tr ((covReflection4 U i * covReflection4 U j * covReflection4 U k) *
        (covReflection4 U i * covReflection4 U j * covReflection4 U k)) =
    ∑ v : V4, tr (hexHolonomy4 U v i j k) := by
  rw [covReflection4_hex_block_diag]
  unfold tr blockShift4
  simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]

lemma covReflection4_hexSq_tr {N : ℕ} (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (i j k : Fin 4) :
    tr (((covReflection4 U i * covReflection4 U j * covReflection4 U k) *
         (covReflection4 U i * covReflection4 U j * covReflection4 U k)) *
        ((covReflection4 U i * covReflection4 U j * covReflection4 U k) *
         (covReflection4 U i * covReflection4 U j * covReflection4 U k))) =
    ∑ v : V4, tr (hexHolonomy4 U v i j k * hexHolonomy4 U v i j k) := by
  rw [covReflection4_hex_block_diag, blockShift4_mul]
  unfold tr blockShift4
  simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]

/-- Pointwise-to-cell transfer: if every individual skew-hexagon holonomy `H_{v,ijk}` satisfies
    `0 ≤ c0 * N + c1 * tr(H) + c2 * tr(H^2)`, then `0 ≤ c0 + c1 * cellHexMean4 U + c2 * cellHexSqMean4 U`. -/
lemma cell_hex_linear_of_pointwise {N : ℕ} (hN : 0 < N)
    (U : V4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) (c0 c1 c2 : ℝ)
    (hpt : ∀ v : V4, ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
      0 ≤ c0 * (N : ℝ) + c1 * tr (hexHolonomy4 U v i j k) +
          c2 * tr (hexHolonomy4 U v i j k * hexHolonomy4 U v i j k)) :
    0 ≤ c0 + c1 * cellHexMean4 U + c2 * cellHexSqMean4 U := by
  have hd : 0 < dim (V4 × Fin N) := by
    unfold dim
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    positivity
  have hsum : 0 ≤ ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
      ∑ v : V4, (c0 * (N : ℝ) + c1 * tr (hexHolonomy4 U v i j k) +
        c2 * tr (hexHolonomy4 U v i j k * hexHolonomy4 U v i j k)) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj =>
      Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun v _ => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
    have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
    exact hpt v i j k hij hjk hik
  have hconst : (∑ _i : Fin 4, ∑ _j ∈ Finset.univ.erase _i, ∑ _k ∈ (Finset.univ.erase _i).erase _j,
      ∑ _v : V4, (c0 * (N : ℝ))) = 24 * c0 * dim (V4 × Fin N) := by
    have hcard : ∀ i : Fin 4, ∀ j ∈ Finset.univ.erase i,
        ((Finset.univ.erase i).erase j).card = 2 := by
      intro i j hj; have hij : j ≠ i := (Finset.mem_erase.mp hj).1; revert i j hij; decide
    have hv : (∑ _v : V4, (c0 * (N : ℝ))) = c0 * dim (V4 × Fin N) := by
      unfold dim
      simp [Finset.sum_const, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      ring
    simp_rw [hv, Finset.sum_const, nsmul_eq_mul]
    have hinner : ∀ i : Fin 4,
        ∑ j ∈ Finset.univ.erase i,
          (((Finset.univ.erase i).erase j).card : ℝ) * (c0 * dim (V4 × Fin N)) =
        6 * (c0 * dim (V4 × Fin N)) := by
      intro i
      rw [Finset.sum_congr rfl fun j hj => by rw [hcard i j hj]]
      simp [Finset.sum_const, Finset.card_erase_of_mem, Finset.mem_univ]; ring
    simp_rw [hinner]; simp [Finset.sum_const]; ring
  have hexpand :
      (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        ∑ v : V4, (c0 * (N : ℝ) + c1 * tr (hexHolonomy4 U v i j k) +
          c2 * tr (hexHolonomy4 U v i j k * hexHolonomy4 U v i j k))) =
      24 * dim (V4 × Fin N) * (c0 + c1 * cellHexMean4 U + c2 * cellHexSqMean4 U) := by
    simp_rw [Finset.sum_add_distrib]
    rw [hconst]
    simp_rw [← Finset.mul_sum]
    have hh1 : (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        ∑ v : V4, tr (hexHolonomy4 U v i j k)) = hexSum (covReflection4 U) := by
      unfold hexSum
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => (covReflection4_hex_tr U i j k).symm
    have hh2 : (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        ∑ v : V4, tr (hexHolonomy4 U v i j k * hexHolonomy4 U v i j k)) = hexSqSum (covReflection4 U) := by
      unfold hexSqSum
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => (covReflection4_hexSq_tr U i j k).symm
    rw [hh1, hh2]
    unfold cellHexMean4 cellHexSqMean4 M3 M3sq
    field_simp [hd.ne']
  rw [hexpand] at hsum
  have hpos24 : (0 : ℝ) < 24 * dim (V4 × Fin N) := by positivity
  nlinarith

/-- Normalized moment form of a linear inequality on `dim ι, pairSum, hexSum, hexSqSum`. -/
lemma moment_linear_from_inv_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 0 < Fintype.card ι) (T : Fin 4 → M ι) (cid cpl chx chx2 : ℝ)
    (h : 0 ≤ cid * dim ι + (cpl / 12) * pairSum T + (chx / 24) * hexSum T +
          (chx2 / 24) * hexSqSum T) :
    0 ≤ cid + cpl * M2 T + chx * M3 T + chx2 * M3sq T := by
  have hd : 0 < dim ι := by unfold dim; exact_mod_cast hι
  unfold M2 M3 M3sq
  have h1 := div_nonneg h hd.le
  have heq : (cid * dim ι + (cpl / 12) * pairSum T + (chx / 24) * hexSum T +
        (chx2 / 24) * hexSqSum T) / dim ι =
      cid + cpl * (pairSum T / (12 * dim ι)) + chx * (hexSum T / (24 * dim ι)) +
        chx2 * (hexSqSum T / (24 * dim ι)) := by
    field_simp [hd.ne']
  linarith

end HypercubeBridge

end Envelope8
