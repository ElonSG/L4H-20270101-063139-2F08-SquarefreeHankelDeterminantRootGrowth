-- SPDX-License-Identifier: CC-BY-4.0
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic

open scoped BigOperators
open ArithmeticFunction (moebius)

namespace SquarefreeHankel

private theorem reciprocalSquare_le_telescoping (x : ℝ) (hx : 1 < x) :
    1 / x ^ 2 ≤ 1 / (x - 1 / 2) - 1 / (x + 1 / 2) := by
  have left_pos : 0 < x - 1 / 2 := by linarith
  have right_pos : 0 < x + 1 / 2 := by linarith
  calc
    1 / x ^ 2 ≤ 1 / ((x - 1 / 2) * (x + 1 / 2)) :=
      one_div_le_one_div_of_le (mul_pos left_pos right_pos) (by nlinarith)
    _ = 1 / (x - 1 / 2) - 1 / (x + 1 / 2) := by
      rw [div_sub_div 1 1 left_pos.ne' right_pos.ne']
      congr 1
      ring

/-- A finite signed reciprocal-square sum whose leading term is one. -/
theorem reciprocalSquare_sum_lower (w : ℕ → ℝ) (first : w 1 = 1)
    (lower : ∀ k, 1 < k → -1 ≤ w k) {L : ℕ} (hL : 1 ≤ L) :
    1 / 3 + 1 / ((L : ℝ) + 1 / 2) ≤
      ∑ b ∈ Finset.Icc 1 L, w b / (b : ℝ) ^ 2 := by
  induction L, hL using Nat.le_induction with
  | base =>
    norm_num [first]
  | succ L hL ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hi : 1 < L + 1 := by omega
    have hi_real : (1 : ℝ) < ((L + 1 : ℕ) : ℝ) := by exact_mod_cast hi
    have step :=
      div_le_div_of_nonneg_right (lower (L + 1) hi) (sq_nonneg (((L + 1 : ℕ) : ℝ)))
    have compare := reciprocalSquare_le_telescoping (((L + 1 : ℕ) : ℝ)) hi_real
    have equal : (((L + 1 : ℕ) : ℝ) - 1 / 2) = (L : ℝ) + 1 / 2 := by
      push_cast
      ring
    rw [equal] at compare
    rw [neg_div] at step
    linarith

/-- The coefficient occurring at a primitive frequency of denominator d²
in the Fourier expansion of the Möbius cutoff at X. -/
noncomputable def primitiveCoefficient (d X : ℕ) : ℝ :=
  (∑ b ∈ Finset.Icc 1 (X / d), (moebius (d * b) : ℝ) / (b : ℝ) ^ 2) / (d : ℝ) ^ 2

/-- The positive signed lower bound certifies the coefficient's sign as well as
its magnitude. The hypothesis X ≥ d keeps the leading Möbius term in the sum. -/
theorem primitiveCoefficient_signed_lower {d X : ℕ} (hd : Squarefree d) (hX : d ≤ X) :
    (1 / 3 + 1 / (((X / d : ℕ) : ℝ) + 1 / 2)) / (d : ℝ) ^ 2 ≤
      (moebius d : ℝ) * primitiveCoefficient d X := by
  have hdabs : |(moebius d : ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hd
  have lead : (moebius d : ℝ) * (moebius (d * 1) : ℝ) = 1 := by
    rw [mul_one, ← pow_two]
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hd
  have term (b : ℕ) : (-1 : ℝ) ≤ (moebius d : ℝ) * (moebius (d * b) : ℝ) := by
    apply (abs_le.mp ?_).1
    rw [abs_mul, hdabs, one_mul]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d * b))
  have hL : 1 ≤ X / d := Nat.div_pos hX (Nat.pos_of_ne_zero hd.ne_zero)
  have bound := reciprocalSquare_sum_lower _ lead (fun b _ => term b) hL
  unfold primitiveCoefficient
  rw [← mul_div_assoc, Finset.mul_sum]
  simp_rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right bound (sq_nonneg (d : ℝ))

/-- The primitive Fourier coefficient has magnitude above 1/(3d²). -/
theorem primitiveCoefficient_abs_lower {d X : ℕ} (hd : Squarefree d) (hX : d ≤ X) :
    (1 / 3 + 1 / (((X / d : ℕ) : ℝ) + 1 / 2)) / (d : ℝ) ^ 2 ≤
      |primitiveCoefficient d X| := by
  have hdabs : |(moebius d : ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hd
  calc
    _ ≤ (moebius d : ℝ) * primitiveCoefficient d X := primitiveCoefficient_signed_lower hd hX
    _ ≤ |(moebius d : ℝ) * primitiveCoefficient d X| := le_abs_self _
    _ = |primitiveCoefficient d X| := by rw [abs_mul, hdabs, one_mul]

#print axioms primitiveCoefficient_signed_lower
#print axioms primitiveCoefficient_abs_lower
/-- The primitive frequency test from the original finite Fourier sum. -/
noncomputable def primitiveCoefficientDirect (d X : ℕ) : ℝ :=
  ∑ e ∈ (Finset.Icc 1 X).filter (fun e => d ^ 2 ∣ e ^ 2),
    (moebius e : ℝ) / (e : ℝ) ^ 2

/-- Changing variables e = db preserves the exact cutoff X. -/
theorem primitiveCoefficientDirect_eq {d : ℕ} (hd : 0 < d) (X : ℕ) :
    primitiveCoefficientDirect d X = primitiveCoefficient d X := by
  unfold primitiveCoefficientDirect primitiveCoefficient
  rw [Finset.sum_div]
  symm
  refine Finset.sum_bij (fun b _ => d * b) ?_ ?_ ?_ ?_
  · intro b hb
    obtain ⟨hb_pos, hb_le⟩ := Finset.mem_Icc.mp hb
    have hdvd : d ∣ d * b := ⟨b, rfl⟩
    have upper := (Nat.le_div_iff_mul_le hd).mp hb_le
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd hb_pos, by simpa [Nat.mul_comm] using upper⟩,
        (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mpr hdvd⟩
  · intro a _ b _ h
    exact Nat.mul_left_cancel hd h
  · intro e he
    obtain ⟨bounds, hpower⟩ := Finset.mem_filter.mp he
    obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp bounds
    obtain ⟨b, rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hpower
    have hb : 0 < b := by
      apply Nat.pos_of_ne_zero
      intro hb0
      simp [hb0] at hpos
    refine ⟨b, Finset.mem_Icc.mpr ⟨hb, ?_⟩, rfl⟩
    exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using hle)
  · intro b _
    push_cast
    rw [div_div, mul_pow, mul_comm ((b : ℝ) ^ 2)]

/-- The strengthened finite lower bound in the original Fourier indexing. -/
theorem primitiveCoefficientDirect_abs_lower {d X : ℕ} (hd : Squarefree d) (hX : d ≤ X) :
    (1 / 3 + 1 / (((X / d : ℕ) : ℝ) + 1 / 2)) / (d : ℝ) ^ 2 ≤
      |primitiveCoefficientDirect d X| := by
  rw [primitiveCoefficientDirect_eq (Nat.pos_of_ne_zero hd.ne_zero) X]
  exact primitiveCoefficient_abs_lower hd hX

#print axioms primitiveCoefficientDirect_abs_lower

end SquarefreeHankel
