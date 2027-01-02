import RankNormal
namespace HankelOrder
open Matrix
variable {K : Type} [Field K]

private theorem grow (u : ℕ → K) {m n : ℕ} (hle : m ≤ n) :
    (H u m).rank ≤ (H u n).rank ∧
    (H u n).rank + 2*m ≤ (H u m).rank + 2*n := by
  let f := Fin.castLE hle
  let A := (1 : Matrix (Fin n) (Fin n) K).submatrix f (Equiv.refl _)
  have ha : A * Aᵀ = 1 := by
    unfold A
    rw [Matrix.one_submatrix_mul (e₂:=Equiv.refl _)]
    ext i j
    simp only [Matrix.submatrix_apply,Matrix.transpose_apply,Function.comp_apply,
      Equiv.refl_symm,Equiv.refl_apply,id_eq,Matrix.one_apply]
    simp [f,eq_comm]
  have har : A.rank = m := by
    have h₁ := Matrix.rank_mul_le_left A Aᵀ
    rw [ha,Matrix.rank_one,Fintype.card_fin] at h₁
    exact le_antisymm A.rank_le_height h₁
  have he : A * H u n * Aᵀ = H u m := by
    have ht : Aᵀ = (1 : Matrix (Fin n) (Fin n) K).submatrix (Equiv.refl _) f := by
      ext i j
      simp [A,one_apply,eq_comm]
    rw [ht]
    unfold A
    rw [Matrix.one_submatrix_mul (e₂:=Equiv.refl _)]
    rw [Matrix.mul_submatrix_one (e₁:=Equiv.refl _)]
    rfl
  constructor
  · exact Matrix.rank_submatrix_le (H u n) f f
  · have h₁ := Matrix.rank_mul_ge A (H u n)
    have h₂ := Matrix.rank_mul_ge (A * H u n) Aᵀ
    rw [he,Matrix.rank_transpose,har,Fintype.card_fin] at h₂
    rw [har,Fintype.card_fin] at h₁
    omega

/-- Nullity at any order between consecutive nonsingular leading minors equals
the distance to the nearer endpoint. Compare Pozza–Pranić, arXiv:1903.11395, §3. -/
theorem gap_exact (u : ℕ → K) {a n b : ℕ}
    (ha : (H u a).det ≠ 0) (hb : (H u b).det ≠ 0)
    (hgap : ∀ s, a<s → s<b → (H u s).det = 0) (h₁ : a≤n) (h₂ : n≤b) :
    n - (H u n).rank = min (n-a) (b-n) := by
  have hlo := (grow u h₁).1
  have hhi := (grow u h₂).2
  rw [Matrix.rank_of_det_ne_zero ha,Fintype.card_fin] at hlo
  rw [Matrix.rank_of_det_ne_zero hb,Fintype.card_fin] at hhi
  obtain ⟨r,hr,hr',hne⟩ := near_order u n
  have hk := (H u n).rank_le_width
  have hr₂ : r ≤ a ∨ b ≤ r := by
    by_contra! h
    exact hne (hgap _ h.1 h.2)
  omega

#print axioms gap_exact
