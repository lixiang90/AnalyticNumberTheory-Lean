import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-! # Factorial bounds for products over distinct selected positions -/

noncomputable section

namespace AnalyticNumberTheory.AnalyticTools

/-- The degree-k elementary symmetric sum of a weighted list. Repeated
entries are allowed and distinct positions are counted separately. -/
def sublistProductSum {α : Type*} (L : List α) (f : α → ℝ) (k : ℕ) : ℝ :=
  ((L.sublistsLen k).map (fun l => (l.map f).prod)).sum

/-- Testing the length of a sublist inside the sum produces the degree-k
elementary symmetric coefficient. -/
theorem sublistProductSum_eq_sum_if_length {α : Type*} (L : List α) (f : α → ℝ) (k : ℕ) :
    sublistProductSum L f k =
      (L.sublists.map (fun l => if l.length = k then (l.map f).prod else 0)).sum := by
  induction L generalizing k with
  | nil => cases k <;> simp [sublistProductSum]
  | cons p L ih =>
    rw [((List.sublists_cons_perm_append p L).map _).sum_eq]
    simp only [List.map_append, List.sum_append,List.map_map, Function.comp_def, List.map_cons,List.prod_cons,List.length_cons]
    cases k with
    | zero => simpa [sublistProductSum] using ih 0
    | succ k =>
      simp only [Nat.succ.injEq, ← mul_ite, mul_zero]
      simp only [sublistProductSum, List.sublistsLen_succ_cons, List.map_append,List.sum_append,List.map_map,Function.comp_def,List.map_cons,List.prod_cons]
      rw [List.sum_map_mul_left]
      have h (l : List α) : (if l.length = k then f p * (l.map f).prod else 0) =
          f p * (if l.length = k then (l.map f).prod else 0) := by split_ifs <;> simp
      simp_rw [h, List.sum_map_mul_left]
      rw [← ih, ← ih]; rfl

/-- For nonnegative weights with total mass S the degree-k coefficient is
at most S^k/k!. No ordering or distinctness hypothesis is needed. -/
theorem sublistProductSum_le_pow_div_factorial {α : Type*} (L : List α) (f : α → ℝ)
    (hf : ∀ p∈L, 0 ≤ f p) (k : ℕ) :
    sublistProductSum L f k ≤ (L.map f).sum ^ k / (k.factorial : ℝ) := by
  induction L generalizing k with
  | nil => cases k <;> simp [sublistProductSum]
  | cons p L ih =>
    have htail (t : α) (ht : t∈L) := hf t (by simp [ht])
    have hp := hf p (by simp)
    let S := (L.map f).sum
    have hS : 0 ≤ S := List.sum_nonneg (by
      intro x hx; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx; exact htail t ht)
    cases k with
    | zero => simp [sublistProductSum]
    | succ k =>
      have hrec : sublistProductSum (p::L) f (k+1) =
          sublistProductSum L f (k+1) + f p * sublistProductSum L f k := by
        simp [sublistProductSum, List.sublistsLen_succ_cons, Function.comp_def, List.sum_map_mul_left]
      rw [hrec, List.map_cons, List.sum_cons]
      apply (add_le_add (ih htail (k+1)) (mul_le_mul_of_nonneg_left (ih htail k) hp)).trans
      change S^(k+1)/((k+1).factorial : ℝ) + f p*(S^k/(k.factorial : ℝ)) ≤ (f p + S)^(k+1)/((k+1).factorial : ℝ)
      have hk : 0 < (k.factorial : ℝ) := by positivity
      have hk' : 0 < ((k+1).factorial : ℝ) := by positivity
      rw [le_div_iff₀ hk',add_mul,div_mul_cancel₀ _ hk'.ne',Nat.factorial_succ,Nat.cast_mul]
      have he : f p * (S^k/(k.factorial : ℝ)) * (((k+1 : ℕ) : ℝ) * (k.factorial : ℝ)) =
          ((k+1 : ℕ) : ℝ)*S^k*f p := by field_simp
      rw [he,add_comm (f p) S]
      simpa using pow_add_mul_le_add_pow hS (show 0 ≤ 2*S+f p by linarith) (k+1)

end AnalyticNumberTheory.AnalyticTools
