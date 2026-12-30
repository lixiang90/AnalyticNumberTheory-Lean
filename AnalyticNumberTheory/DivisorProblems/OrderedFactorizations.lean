import AnalyticNumberTheory.DivisorProblems.OrderedDivisorCounts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-! # The generalized divisor function counts ordered tuples -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta
namespace AnalyticNumberTheory.DivisorProblems

/-- The ordered k-tuples of positive integers with product n. An empty
tuple has product one. No tuple represents zero. -/
def orderedFactorizations (k n : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => n.divisors)).filter (fun v => ∏ i, v i = n)

/-- Membership can be tested using just the product and the nonzero condition. -/
theorem mem_orderedFactorizations {k n : ℕ} {v : Fin k → ℕ} :
    v ∈ orderedFactorizations k n ↔ (∏ i, v i) = n ∧ n ≠ 0 := by
  rw [orderedFactorizations,mem_filter,Fintype.mem_piFinset]
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨rfl,prod_ne_zero_iff.mpr fun i _ => ne_zero_of_dvd_ne_zero
      (Nat.mem_divisors.mp (h i)).2 (Nat.mem_divisors.mp (h i)).1⟩
  · rintro ⟨rfl,hn⟩
    exact ⟨fun i => Nat.mem_divisors.mpr ⟨dvd_prod_of_mem v (mem_univ i),hn⟩,rfl⟩

/-- Counting by the product of the last k entries gives the divisor recurrence. -/
theorem card_orderedFactorizations_succ (k n : ℕ) :
    (orderedFactorizations (k+1) n).card =
      ∑ d ∈ n.divisors, (orderedFactorizations k d).card := by
  let T := fun d : ℕ × ℕ => orderedFactorizations k d.1
  have he : (orderedFactorizations (k+1) n).card = (n.divisorsAntidiagonal.sigma T).card := by
    refine card_bij' (fun v _ => ⟨(∏ i, (Fin.tail v) i,v 0),Fin.tail v⟩)
      (fun d _ => Fin.cons (α := fun _ => ℕ) d.1.2 d.2) ?_ ?_ ?_ ?_
    · intro v hv
      obtain ⟨h,hn⟩ := mem_orderedFactorizations.mp hv
      rw [Fin.prod_univ_succ,mul_comm] at h
      have ht : (∏ i, Fin.tail v i) * v 0 = n := h
      exact mem_sigma.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨ht,hn⟩,
        mem_orderedFactorizations.mpr ⟨rfl,left_ne_zero_of_mul (ht ▸ hn : (∏ i, Fin.tail v i) * v 0 ≠ 0)⟩⟩
    · rintro ⟨⟨m,r⟩,v⟩ hv
      obtain ⟨hd,ht⟩ := mem_sigma.mp hv
      obtain ⟨hm,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hd
      have hv' : ∏ i, v i = m := (mem_orderedFactorizations.mp ht).1
      apply mem_orderedFactorizations.mpr
      refine ⟨?_,hn⟩
      simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,hv']
      exact (mul_comm r m).trans hm
    · exact fun v _ => Fin.cons_self_tail v
    · rintro ⟨⟨m,r⟩,v⟩ hv
      have h : ∏ i, v i = m := (mem_orderedFactorizations.mp (mem_sigma.mp hv).2).1
      simp only [Fin.tail_cons,Fin.cons_zero,h]
  rw [he,card_sigma]
  exact Nat.sum_divisorsAntidiagonal (fun d _ => (orderedFactorizations k d).card)

/-- The convolution definition of dₖ(n) agrees with the actual number of
ordered factorizations, including the cases k = 0 and n = 0. -/
theorem card_orderedFactorizations (k n : ℕ) :
    (orderedFactorizations k n).card = orderedDivisorCount k n := by
  induction k generalizing n with
  | zero =>
    by_cases hn : n = 1
    · subst n
      have he : orderedFactorizations 0 1 = univ := by
        ext v
        rw [mem_orderedFactorizations,iff_true_intro (mem_univ v)]
        simp
      simp [he,orderedDivisorCount]
    · have he : orderedFactorizations 0 n = ∅ := by
        ext v
        simp [mem_orderedFactorizations,Ne.symm hn]
      simp [he,orderedDivisorCount,hn]
  | succ k ih =>
    rw [card_orderedFactorizations_succ,orderedDivisorCount_succ]
    exact sum_congr rfl fun d _ => ih d

/-- The first order count is one at each positive integer. -/
theorem orderedDivisorCount_one {n : ℕ} (hn : n ≠ 0) : orderedDivisorCount 1 n = 1 := by
  rw [orderedDivisorCount,pow_one,zeta_apply_ne hn]

/-- The second order count is the ordinary number of positive divisors. -/
theorem orderedDivisorCount_two (n : ℕ) : orderedDivisorCount 2 n = n.divisors.card := by
  rw [orderedDivisorCount_succ]
  calc
    _ = ∑ _d ∈ n.divisors, 1 := sum_congr rfl fun d hd =>
      orderedDivisorCount_one (ne_zero_of_dvd_ne_zero (Nat.mem_divisors.mp hd).2
        (Nat.mem_divisors.mp hd).1)
    _ = _ := by simp

/-- A positive integer has at least one ordered factorization of every positive
length, by putting it in the first slot and using ones in all other slots. -/
theorem orderedDivisorCount_pos {k n : ℕ} (hk : 0 < k) (hn : n ≠ 0) :
    0 < orderedDivisorCount k n := by
  cases k with
  | zero => exact (lt_irrefl _ hk).elim
  | succ k =>
    rw [← card_orderedFactorizations,Finset.card_pos]
    refine ⟨Fin.cons (α := fun _ => ℕ) n (fun _ : Fin k => 1),mem_orderedFactorizations.mpr ⟨?_,hn⟩⟩
    simp [Fin.prod_univ_succ]

end AnalyticNumberTheory.DivisorProblems
