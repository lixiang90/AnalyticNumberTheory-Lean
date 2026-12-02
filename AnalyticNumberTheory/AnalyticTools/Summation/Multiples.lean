import AnalyticNumberTheory.AnalyticTools.Summation.DivisorSums

/-! # Reindexing finite interval sums over multiples

Intersect a natural interval with the multiples of k and divide the two
endpoints by k. The result applies to arbitrary additive weights.
-/

open Finset

namespace AnalyticNumberTheory.AnalyticTools.Summation

variable {A : Type*} [AddCommMonoid A]

/-- Reindex the multiples of k in (M,N] by their quotients in (M/k,N/k]. -/
theorem sum_Ioc_on_multiples (f : ℕ → A) (M N : ℕ) {k : ℕ} (hk : 0 < k) :
    (∑ n ∈ Ioc M N, if k ∣ n then f n else 0) = ∑ m ∈ Ioc (M/k) (N/k), f (k*m) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun m _ => k*m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hm
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right k m⟩
    · rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hk).mp hl
    · rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hk).mp hu
  · intro m _ n _ h
    exact Nat.eq_of_mul_eq_mul_left hk h
  · intro n hn
    obtain ⟨hI, m, rfl⟩ := mem_filter.mp hn
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hI
    refine ⟨m, mem_Ioc.mpr ⟨?_, ?_⟩, rfl⟩
    · exact (Nat.div_lt_iff_lt_mul hk).mpr (by rwa [mul_comm])
    · exact (Nat.le_div_iff_mul_le hk).mpr (by rwa [mul_comm])

/-- The positive multiples through N are k times the positive integers through N/k. -/
theorem sum_Icc_on_multiples (f : ℕ → A) (N : ℕ) {k : ℕ} (hk : 0 < k) :
    (∑ n ∈ Icc 1 N, if k ∣ n then f n else 0) = ∑ m ∈ Icc 1 (N/k), f (k*m) := by
  simpa only [Nat.zero_div, ← Icc_add_one_left_eq_Ioc, zero_add] using sum_Ioc_on_multiples f 0 N hk

end AnalyticNumberTheory.AnalyticTools.Summation
