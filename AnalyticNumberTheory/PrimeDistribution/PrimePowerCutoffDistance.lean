import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Finset.Max

/-! # Distance from a real cutoff to the nearest distinct prime power -/

noncomputable section

open Finset
open scoped Classical

namespace AnalyticNumberTheory.PrimeDistribution

private def primePowerDistances (x : ℝ) : Finset ℝ :=
  insert x (((Icc 1 ⌊2*x⌋₊).filter (fun n : ℕ => IsPrimePow n ∧ (n : ℝ) ≠ x)).image
    (fun n : ℕ => |x - (n : ℝ)|))

/-- For x at least two, the distance to the closest prime power distinct from x.
It is enough to examine prime powers up to 2x. -/
def primePowerCutoffDistance (x : ℝ) : ℝ :=
  (primePowerDistances x).min' (insert_nonempty x _)

/-- The distinct-point convention makes the distance strictly positive even when
the cutoff is itself a prime power. -/
theorem primePowerCutoffDistance_pos {x : ℝ} (hx : 0 < x) : 0 < primePowerCutoffDistance x := by
  have hm := min'_mem (primePowerDistances x) (insert_nonempty x _)
  change primePowerCutoffDistance x ∈ insert x _ at hm
  rcases mem_insert.mp hm with he | hi
  · rwa [he]
  · obtain ⟨n, hn, he⟩ := mem_image.mp hi
    rw [← he]
    exact abs_pos.mpr (sub_ne_zero.mpr (mem_filter.mp hn).2.2.symm)

/-- The cutoff distance is bounded by the distance to every distinct prime power,
including those lying beyond the finite search interval. -/
theorem primePowerCutoffDistance_le {x : ℝ} (hx : 0 < x) {n : ℕ} (hp : IsPrimePow n)
    (hne : (n : ℝ) ≠ x) : primePowerCutoffDistance x ≤ |x - (n : ℝ)| := by
  by_cases hhi : (n : ℝ) ≤ 2*x
  · apply min'_le
    apply mem_insert_of_mem
    apply mem_image_of_mem
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨?_, (Nat.le_floor_iff (by positivity)).mpr hhi⟩, hp, hne⟩
    exact (Nat.pos_of_ne_zero hp.ne_zero)
  · have hleft : primePowerCutoffDistance x ≤ x :=
      min'_le (primePowerDistances x) x (mem_insert_self ..)
    rw [abs_of_nonpos (by linarith : x - (n : ℝ) ≤ 0)]
    linarith

/-- A distinct prime power actually attains the minimum. At x = 2 the witness
bound can be supplied by 4, and otherwise by 2. -/
theorem exists_primePower_at_cutoffDistance {x : ℝ} (hx : 2 ≤ x) :
    ∃ n : ℕ, IsPrimePow n ∧ (n : ℝ) ≠ x ∧ |x - (n : ℝ)| = primePowerCutoffDistance x := by
  have hx₀ : 0 < x := by linarith
  have hm := min'_mem (primePowerDistances x) (insert_nonempty x _)
  change primePowerCutoffDistance x ∈ insert x _ at hm
  rcases mem_insert.mp hm with he | hi
  · by_cases htwo : x = 2
    · subst x
      refine ⟨4, ?_, by norm_num, by rw [he]; norm_num⟩
      exact Nat.prime_two.isPrimePow.pow (by decide : 2 ≠ 0)
    · have hn : ((2 : ℕ) : ℝ) ≠ x := by exact fun h => htwo h.symm
      have hle := primePowerCutoffDistance_le hx₀ Nat.prime_two.isPrimePow hn
      refine ⟨2, Nat.prime_two.isPrimePow, hn, le_antisymm ?_ hle⟩
      rw [he, abs_of_nonneg (by simpa using sub_nonneg.mpr hx : 0 ≤ x - ((2 : ℕ) : ℝ))]
      norm_num
  · obtain ⟨n, hn, he⟩ := mem_image.mp hi
    exact ⟨n, (mem_filter.mp hn).2.1, (mem_filter.mp hn).2.2, he⟩

/-- At an integer cutoff at least two the distance to any distinct prime power
is at least one. -/
theorem one_le_primePowerCutoffDistance_nat {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ primePowerCutoffDistance N := by
  obtain ⟨n, _, hne, he⟩ := exists_primePower_at_cutoffDistance (by exact_mod_cast hN : (2 : ℝ) ≤ N)
  rw [← he]
  have h : n ≠ N := fun he => hne (by rw [he])
  rcases lt_or_gt_of_ne h with hn | hn
  · have hh : (n : ℝ)+1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hn
    rw [abs_of_nonneg (by linarith : 0 ≤ (N : ℝ)-n)]
    linarith
  · have hh : (N : ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn
    rw [abs_of_nonpos (by linarith : (N : ℝ)-n ≤ 0)]
    linarith

end AnalyticNumberTheory.PrimeDistribution
