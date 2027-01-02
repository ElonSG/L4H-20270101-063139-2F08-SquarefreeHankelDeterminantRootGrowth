import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.BigOperators.Fin

open Matrix Finset
variable {K : Type} [Field K]
namespace HankelOrder

def H (u : ℕ → K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => u (i.val + j.val)

private theorem restrict_eq {r s : ℕ} (hrs : r ≤ s)
    (f : ℕ → K) (hg : ∀ j : Fin s, r ≤ j.val → f j.val = 0) :
    (∑ k : Fin r, f k.val) = ∑ j : Fin s, f j.val := by
  rw [Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range]
  apply sum_subset (range_mono hrs)
  intro j hj h
  exact hg ⟨j,mem_range.mp hj⟩ (Nat.le_of_not_lt (mt mem_range.mpr h))

/-- A first failed recurrence at index s produces an invertible order s+1. -/
private theorem jump {r s : ℕ} (u : ℕ → K) (hr : (H u r).det ≠ 0)
    (c : Fin r → K) (hs : r ≤ s)
    (hp : ∀ t < s, u (t+r) = ∑ i : Fin r, c i * u (t+i.val))
    (hf : u (s+r) ≠ ∑ i : Fin r, c i * u (s+i.val)) :
    (H u (s+1)).det ≠ 0 := by
  classical
  intro h
  obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hrow (t : ℕ) (ht : t ≤ s) : ∑ j : Fin (s+1), u (t+j.val) * v j = 0 :=
    congrFun hz ⟨t,by omega⟩
  let A := univ.filter (fun j : Fin (s+1) => v j ≠ 0)
  have ha : A.Nonempty := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let j := A.max' ha
  have hj : v j ≠ 0 := (mem_filter.mp (max'_mem A ha)).2
  have hbig (k : Fin (s+1)) (hk : j.val < k.val) : v k = 0 := by
    by_contra hc
    exact (not_le_of_gt (show j < k from hk)) (le_max' A k (mem_filter.mpr ⟨mem_univ _,hc⟩))
  by_cases hsmall : j.val < r
  · let w : Fin r → K := fun i => v ⟨i.val,by omega⟩
    have hw : w ≠ 0 := fun he => hj (congrFun he ⟨j.val,hsmall⟩)
    apply hr
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨w,hw,?_⟩
    funext i
    let f : ℕ → K := fun k => u (i.val+k) * v ⟨min k s,by omega⟩
    have evalf (k : ℕ) (hk : k ≤ s) : f k = u (i.val+k)*v ⟨k,by omega⟩ := by
      simp [f,min_eq_left hk]
    have he := restrict_eq (show r ≤ s+1 by omega) f (by
      intro k hk
      rw [evalf k.val (by omega),hbig k (by omega),mul_zero])
    rw [Matrix.mulVec,dotProduct]
    refine Eq.trans ?_ ((he.trans ?_).trans (hrow i.val (by omega)))
    · apply Finset.sum_congr rfl
      intro k _
      exact (evalf k.val (by omega)).symm
    · apply Finset.sum_congr rfl
      intro k _
      exact evalf k.val (by omega)
  · let t := s-j.val
    let e : ℕ → K := fun z => u (z+r) - ∑ i : Fin r, c i * u (z+i.val)
    have hsum : ∑ k : Fin (s+1), e (t+k.val)*v k = 0 := by
      simp only [e,sub_mul,sum_sub_distrib,sum_mul,mul_assoc]
      rw [sum_comm (s:=univ) (t:=univ) (f:=fun (k : Fin (s+1)) (i : Fin r) =>
        c i * (u (t+k.val+i.val)*v k))]
      have hrw (i : Fin r) : ∑ k : Fin (s+1), c i * (u (t+k.val+i.val)*v k) = 0 := by
        simp only [add_right_comm t _ i.val,← Finset.mul_sum,hrow (t+i.val) (by omega),mul_zero]
      simp only [hrw,Finset.sum_const_zero,sub_zero,add_right_comm t _ r]
      exact hrow (t+r) (by omega)
    rw [sum_eq_single j] at hsum
    · rw [show t+j.val=s by omega] at hsum
      exact hf (sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right hj))
    · intro k _ hkj
      rcases lt_or_gt_of_ne hkj with hk|hk
      · have he : e (t+k.val) = 0 := sub_eq_zero.mpr (hp _ (by omega))
        rw [he,zero_mul]
      rw [hbig k hk,mul_zero]
    · simp

private theorem rank_from_rec {r n m : ℕ} (u : ℕ → K) (c : Fin r → K)
    (h : ∀ t < n+m, u (t+r) = ∑ i : Fin r, c i * u (t+i.val)) :
    (H u n).rank ≤ r+(n-(r+m+1)) := by
  classical
  let f := fun i : ℕ => fun j : Fin n => u (i+j.val)
  let s := range r ∪ Ico (r+m+1) n
  let U := Submodule.span K (↑(s.image f) : Set (Fin n → K))
  have hspan (i : ℕ) (hi : i<n) : f i ∈ U := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hh : i<r ∨ r+m+1 ≤ i
      · apply Submodule.subset_span
        apply mem_image_of_mem f
        simp [s,hi];omega
      have he : f i = ∑ k : Fin r, c k • f (i-r+k.val) := by
        funext j
        rw [Finset.sum_apply]
        calc
          _ = u (i-r+j.val+r) := by unfold f; congr 1;omega
          _ = _ := by
            rw [h _ (by omega)]
            apply sum_congr rfl
            intro k _
            simp only [Pi.smul_apply,smul_eq_mul,f,add_right_comm (i-r) j.val k.val]
      rw [he]
      apply U.sum_mem
      intro k _
      exact U.smul_mem _ (ih _ (by omega) (by omega))
  have hsub : Submodule.span K (Set.range (H u n).row) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hspan i.val i.isLt
  rw [Matrix.rank_eq_finrank_span_row]
  refine (Submodule.finrank_mono hsub).trans ?_
  refine (finrank_span_le_card (R:=K) (↑(s.image f) : Set (Fin n → K))).trans ?_
  rw [Finset.toFinset_coe]
  exact card_image_le.trans ((card_union_le _ _).trans (by simp [Nat.card_Ico]))

private theorem forced {r m : ℕ} (u : ℕ → K) (hr : (H u r).det ≠ 0)
    (hstop : ∀ s, r < s → s ≤ m → (H u s).det = 0) :
    ∃ c : Fin r → K, ∀ t < m, u (t+r) = ∑ i : Fin r, c i * u (t+i.val) := by
  classical
  let v : Fin r → K := fun i => u (i.val+r)
  let c := (H u r)⁻¹ *ᵥ v
  have hc : H u r *ᵥ c = v := by
    rw [show c = (H u r)⁻¹ *ᵥ v from rfl,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hr),Matrix.one_mulVec]
  refine ⟨c,?_⟩
  intro t ht
  by_contra h
  have ex : ∃ s, u (s+r) ≠ ∑ i : Fin r, c i * u (s+i.val) := ⟨t,h⟩
  have hs : r ≤ Nat.find ex := by
    by_contra! hsmall
    have e := congrFun hc ⟨Nat.find ex,hsmall⟩
    apply Nat.find_spec ex
    simp only [mulVec,dotProduct,H,Matrix.of_apply,v] at e
    exact e.symm.trans (sum_congr rfl (fun _ _ => mul_comm _ _))
  have hp (j : ℕ) (hj : j<Nat.find ex) :
      u (j+r) = ∑ i : Fin r, c i * u (j+i.val) := not_not.mp (Nat.find_min ex hj)
  exact jump u hr c hs hp (Nat.find_spec ex)
    (hstop _ (by omega) (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.find_min' ex h) ht)))

/-- There is a nonsingular leading minor at distance at most the nullity. -/
theorem near_order (u : ℕ → K) (n : ℕ) :
    ∃ r, (H u n).rank ≤ r ∧ r ≤ 2*n - (H u n).rank ∧ (H u r).det ≠ 0 := by
  classical
  let k := (H u n).rank
  have hk : k ≤ n := by simpa using (H u n).rank_le_card_width
  let M := 2*n-k
  let A := (range (M+1)).filter (fun i => (H u i).det ≠ 0)
  have hA : A.Nonempty := ⟨0,by simp [A]⟩
  let r := max' A hA
  obtain ⟨hr,hu⟩ := mem_filter.mp (max'_mem A hA)
  have hr' : r ≤ M := Nat.le_of_lt_succ (mem_range.mp hr)
  refine ⟨r,?_,hr',hu⟩
  have hstop (s : ℕ) (h : r<s) (hs : s ≤ M) : (H u s).det = 0 := by
    by_contra hn
    exact (not_le_of_gt h) (le_max' A s (mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩))
  obtain ⟨c,hc⟩ := forced u hu hstop
  have hbound : k ≤ r + (n-(r+(n-k)+1)) := rank_from_rec u c (by
    rw [show n+(n-k)=M by omega]
    exact hc)
  change k ≤ r
  omega


theorem int_order (u : ℕ → ℤ) (n : ℕ) :
    ∃ r, (H (fun i => (u i : ℝ)) n).rank ≤ r ∧ r ≤
      2*n - (H (fun i => (u i : ℝ)) n).rank ∧
      (Matrix.of (fun i j : Fin r => u (i.val+j.val))).det ≠ 0 := by
  obtain ⟨r,hk,hr,hd⟩ := near_order (fun i => (u i : ℝ)) n
  refine ⟨r,hk,hr,?_⟩
  intro h
  have h' := congrArg (Int.castRingHom ℝ) h
  rw [RingHom.map_det,map_zero] at h'
  exact hd h'

#print axioms int_order
end HankelOrder

namespace HankelOrder

/-- The natural-number shift is that of the one-based OEIS matrix. -/
def squarefreeSeq (n : ℕ) : ℤ := if Squarefree (n+2) then 1 else 0

theorem squarefree_order (n : ℕ) :
    ∃ r, (H (fun i => (squarefreeSeq i : ℝ)) n).rank ≤ r ∧ r ≤
      2*n - (H (fun i => (squarefreeSeq i : ℝ)) n).rank ∧
      (Matrix.of (fun i j : Fin r =>
        if Squarefree (i.val+j.val+2) then (1:ℤ) else 0)).det ≠ 0 := by
  simpa only [squarefreeSeq] using int_order squarefreeSeq n

#print axioms squarefree_order
end HankelOrder
