import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
namespace MeanGrid

open Finset ComplexConjugate
noncomputable section

/-- Energy of the unnormalized geometric sum at the k-th L-th root. -/
def mass (n : ℕ) (w : ℂ) (k : ℕ) : ℝ :=
  ‖∑ i ∈ range n, (w^k)^i‖ ^ 2

private theorem offDiag {L : ℕ} {w : ℂ} (hw : IsPrimitiveRoot w L)
    (hL : 0 < L) (hu : ‖w‖=1) (i j : ℕ) :
    (∑ k ∈ range L, (w^k)^i * conj ((w^k)^j)) =
      if i%L = j%L then (L:ℂ) else 0 := by
  have hnorm : w * conj w = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu,one_pow,Complex.ofReal_one]
  have hper (v : ℕ) : w^v = w^(v%L) := by
    conv_lhs => rw [← Nat.mod_add_div v L,pow_add,pow_mul,hw.pow_eq_one,one_pow,mul_one]
  have hh : w^i = w^j ↔ i%L = j%L := by
    rw [hper i,hper j]
    exact ⟨hw.pow_inj (Nat.mod_lt _ hL) (Nat.mod_lt _ hL),fun hx => by rw [hx]⟩
  let z := w^i * conj (w^j)
  have hx (k : ℕ) : (w^k)^i * conj ((w^k)^j) = z^k := by
    simp only [z,mul_pow,← map_pow,← pow_mul,mul_comm k]
  have huj : w^j * conj (w^j) = 1 := by rw [map_pow,← mul_pow,hnorm,one_pow]
  simp only [hx]
  split
  next e =>
    rw [show z = 1 from (congrArg (fun x => x*conj (w^j)) (hh.mpr e)).trans huj]
    simp
  next e =>
    have hz : z ≠ 1 := by
      intro f
      apply e
      apply hh.mp
      calc
        w^i = (w^i * conj (w^j))*w^j := by rw [mul_assoc,mul_comm (conj _),huj,mul_one]
        _ = w^j := by rw [show w^i * conj (w^j) = 1 from f,one_mul]
    have hzL : z^L = 1 := by
      unfold z
      rw [mul_pow,← map_pow,← pow_mul,← pow_mul,mul_comm i L,mul_comm j L,
        pow_mul,pow_mul,hw.pow_eq_one,one_pow,one_pow,map_one,one_mul]
    apply mul_right_cancel₀ (sub_ne_zero.mpr hz)
    rw [geom_sum_mul,hzL,sub_self,zero_mul]

private theorem classSize (n L i : ℕ) :
    ((range n).filter (fun j => i%L = j%L)).card ≤ n/L + 1 := by
  let f : ℕ → ℕ := fun j => j/L
  have lt (j : ℕ) (hj : j < n) : j/L < n/L + 1 :=
    Nat.lt_succ_of_le (Nat.div_le_div_right hj.le)
  rw [← card_range (n/L+1)]
  apply Finset.card_le_card_of_injOn f
  · intro j hj
    exact mem_range.mpr (lt j (mem_range.mp (mem_filter.mp hj).1))
  · intro a ha b hb he
    have h := (mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2
    change a/L = b/L at he
    calc
      a = a%L + L*(a/L) := (Nat.mod_add_div a L).symm
      _ = b%L + L*(b/L) := by rw [h,he]
      _ = b := Nat.mod_add_div b L

theorem grid_bound {L : ℕ} {w : ℂ} (hw : IsPrimitiveRoot w L)
    (hL : 0 < L) (hu : ‖w‖ = 1) (n : ℕ) :
    ∑ k ∈ (range L).erase 0, mass n w k ≤ n * (L:ℝ) := by
  let c := fun i => ((range n).filter fun j => i%L = j%L).card
  have ha : (∑ k ∈ range L, mass n w k) = ∑ i ∈ range n, (c i:ℝ)*L := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_sum]
    simp only [mass,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,
      Finset.sum_mul_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp only [offDiag hw hL hu]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have ub : ∑ i ∈ range n, (c i:ℝ)*L ≤ ∑ _i ∈ range n, ((n:ℝ) + L) := by
    apply Finset.sum_le_sum
    intro i _
    have hb := Nat.mul_le_mul_right L (classSize n L i)
    have hh : c i * L ≤ n + L := by
      unfold c
      rw [Nat.add_mul,one_mul] at hb
      exact hb.trans (Nat.add_le_add_right (Nat.div_mul_le_self _ _) L)
    exact_mod_cast hh
  have hz : mass n w 0 = (n:ℝ)^2 := by simp [mass]
  rw [← Finset.add_sum_erase _ _ (mem_range.mpr hL),hz] at ha
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at ub
  linarith only [ha,ub]

#print axioms grid_bound
/-- A possibly overlapping list of grids contributes at most this far off the
diagonal, once every equal-frequency pair is excluded. The slots are the
ordered differences, recorded with multiplicity. L and g denote the length
of the difference grid and its fibre cardinality. -/
theorem difference_bound {L : ℕ} {w : ℂ} (hw : IsPrimitiveRoot w L)
    (hL : 0 < L) (hu : ‖w‖ = 1) {α : Type} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, f x ∈ (range L).erase 0) (g n : ℕ)
    (hg : ∀ k ∈ (range L).erase 0, (s.filter fun x => f x = k).card ≤ g) :
    ∑ x ∈ s, mass n w (f x) ≤ (g : ℝ) * (n * (L : ℝ)) := by
  classical
  let t := (range L).erase 0
  calc
    _ = ∑ k ∈ t, ∑ x ∈ s, if f x = k then mass n w k else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      have hmem : f x ∈ t := hf x hx
      simp [hmem]
    _ ≤ ∑ k ∈ t, (g:ℝ) * mass n w k := by
      apply Finset.sum_le_sum
      intro k hk
      rw [← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg k hk) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (grid_bound hw hL hu n) (by positivity)

theorem normalized_bound {L : ℕ} {w : ℂ} (hw : IsPrimitiveRoot w L)
    (hL : 0 < L) (hu : ‖w‖ = 1) {α : Type} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, f x ∈ (range L).erase 0) (g n : ℕ) (hn : 0 < n)
    (hg : ∀ k ∈ (range L).erase 0, (s.filter fun x => f x = k).card ≤ g) :
    (∑ x ∈ s, mass n w (f x) / (n:ℝ)^2) ≤ (g : ℝ) * L / n := by
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := difference_bound hw hL hu s f hf g n hg
  exact (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ n)).trans (by apply le_of_eq;ring)

#print axioms normalized_bound
end
end MeanGrid
