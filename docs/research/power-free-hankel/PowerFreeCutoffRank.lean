import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

open scoped BigOperators

namespace PowerFreeHankel

/-- The period associated with the divisor base is its (r)-th power.
The entries use the sum of the two one-based indices. -/
noncomputable def cutoffMatrix (n D r : ℕ) (weight : Fin D → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    ∑ d : Fin D, if (d.val + 1) ^ r ∣ i.val + j.val + 2 then weight d else 0

private def rowResidue {D : ℕ} (r : ℕ) (d : Fin D) (i : ℕ) : Fin (D ^ r) :=
  ⟨i % ((d.val + 1) ^ r), by
    have hmod := Nat.mod_lt i (pow_pos (Nat.succ_pos d.val) r)
    exact hmod.trans_le (Nat.pow_le_pow_left (Nat.succ_le_of_lt d.isLt) r)⟩

private theorem rowResidue_dvd_iff {D : ℕ} (r : ℕ) (d : Fin D) (i j : ℕ) :
    (d.val + 1) ^ r ∣ (rowResidue r d i).val + j + 2 ↔
      (d.val + 1) ^ r ∣ i + j + 2 := by
  simp only [rowResidue, Nat.dvd_iff_mod_eq_zero, Nat.add_assoc, Nat.mod_add_mod]

/-- Factor the cutoff through a box indexed by a divisor base and its row
residue. No restrictions on the weights are needed. -/
theorem cutoffMatrix_rank (n D r : ℕ) (weight : Fin D → ℝ) :
    (cutoffMatrix n D r weight).rank ≤ D ^ (r + 1) := by
  classical
  let A : Matrix (Fin n) (Fin D × Fin (D ^ r)) ℝ :=
    Matrix.of fun i u => if u.2 = rowResidue r u.1 i.val then weight u.1 else 0
  let B : Matrix (Fin D × Fin (D ^ r)) (Fin n) ℝ :=
    Matrix.of fun u j => if (u.1.val + 1) ^ r ∣ u.2.val + j.val + 2 then 1 else 0
  have factorization : cutoffMatrix n D r weight = A * B := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    unfold cutoffMatrix
    simp only [Matrix.of_apply, A, B]
    apply Finset.sum_congr rfl
    intro divisorBase _
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [rowResidue_dvd_iff, mul_ite]
  calc
    (cutoffMatrix n D r weight).rank = (A * B).rank := by rw [factorization]
    _ ≤ A.rank := Matrix.rank_mul_le_left A B
    _ ≤ Fintype.card (Fin D × Fin (D ^ r)) := A.rank_le_card_width
    _ = D ^ (r + 1) := by simp [pow_succ, Nat.mul_comm]

#print axioms cutoffMatrix_rank

end PowerFreeHankel
