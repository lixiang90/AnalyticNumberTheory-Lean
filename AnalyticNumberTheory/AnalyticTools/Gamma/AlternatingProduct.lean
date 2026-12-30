import AnalyticNumberTheory.AnalyticTools.Gamma.OrderedProductTaylor
import Mathlib.Analysis.PSeries

/-! # An ordered product with alternating harmonic increments -/

noncomputable section
open Filter Complex Finset
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.Gamma

/-- Harmonic increments with alternating signs, starting at one. -/
def alternatingProductIncrement (n : ℕ) : ℂ := (-1:ℂ)^n / (n+1)

private theorem alternating_even (k : ℕ) :
    alternatingProductIncrement (2*k) = 1 / ((2*k:ℕ) + 1:ℂ) := by
  simp [alternatingProductIncrement, pow_mul]

private theorem alternating_pair (k : ℕ) :
    (1 + alternatingProductIncrement (2*k)) * (1 + alternatingProductIncrement (2*k+1)) = 1 := by
  have h₁ : ((2*k:ℕ):ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2*k)
  have h₂ : ((2*k:ℕ):ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2*k+1)
  rw [alternating_even, alternatingProductIncrement, pow_succ, pow_mul]
  rw [Nat.cast_add, Nat.cast_one, neg_one_sq, one_pow, one_mul]
  field_simp
  ring

/-- Adjacent factors cancel in pairs, so every even partial product is one. -/
theorem alternating_product_even (k : ℕ) :
    (∏ n ∈ range (2*k), (1 + alternatingProductIncrement n)) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, prod_range_succ, prod_range_succ, ih, one_mul]
    exact alternating_pair k

/-- An odd partial product exceeds one by the reciprocal of its length. -/
theorem alternating_product_odd (k : ℕ) :
    (∏ n ∈ range (2*k+1), (1 + alternatingProductIncrement n)) =
      1 + 1 / ((2*k:ℕ) + 1:ℂ) := by
  rw [prod_range_succ, alternating_product_even, one_mul, alternating_even]

/-- The full sequence of partial products tends to one. -/
theorem hasOrderedProduct_alternating :
    HasOrderedProduct (fun n => 1 + alternatingProductIncrement n) 1 := by
  refine ⟨one_ne_zero, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have ht : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => norm_nonneg _) ?_
  intro n
  dsimp only
  by_cases h : n % 2 = 0
  · obtain ⟨k,rfl⟩ : ∃ k, n = 2*k := ⟨n/2, by omega⟩
    rw [alternating_product_even, sub_self, norm_zero]
    positivity
  · obtain ⟨k,rfl⟩ : ∃ k, n = 2*k+1 := ⟨n/2, by omega⟩
    rw [alternating_product_odd, add_sub_cancel_left]
    have he : ((2*k:ℕ):ℂ) + 1 = (((2*k+1:ℕ):ℝ):ℂ) := by push_cast; rfl
    rw [he, norm_div, norm_one, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- The norms of these increments form the divergent harmonic series. -/
theorem not_summable_norm_alternatingProductIncrement :
    ¬ Summable (fun n => ‖alternatingProductIncrement n‖) := by
  intro hu
  apply Real.not_summable_one_div_natCast
  refine (summable_nat_add_iff 1).mp (hu.congr fun n => ?_)
  have he : (n:ℂ) + 1 = (((n+1:ℕ):ℝ):ℂ) := by push_cast; rfl
  rw [alternatingProductIncrement, he, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- The product of one plus the norm of each increment fails to converge. -/
theorem not_multipliable_one_add_norm_alternatingProductIncrement :
    ¬ Multipliable (fun n => 1 + ‖alternatingProductIncrement n‖) :=
  fun h => not_summable_norm_alternatingProductIncrement
    ((multipliable_one_add_iff_summable_of_nonneg fun n => norm_nonneg
      (alternatingProductIncrement n)).mp h)

end AnalyticNumberTheory.AnalyticTools.Gamma
