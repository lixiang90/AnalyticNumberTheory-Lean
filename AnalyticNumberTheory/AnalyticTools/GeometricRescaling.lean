import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Uniform comparison along geometric rescalings -/

open Filter
open scoped Topology

namespace AnalyticNumberTheory.AnalyticTools

/-- Suppose A and B have the same positive limit and B is bounded above
on the nonnegative ray. For any b > 1 the comparison B(t qⁿ) ≤ A(t) bⁿ
then holds for every positive integer n at once, eventually in t. -/
theorem eventually_geometric_rescalings_le {A B : ℝ → ℝ} {c q b M : ℝ}
    (hA : Tendsto A atTop (𝓝 c)) (hB : Tendsto B atTop (𝓝 c))
    (hc : 0 < c) (hq : 0 < q) (hb : 1 < b) (hM : ∀ t, 0 ≤ t → B t ≤ M) :
    ∀ᶠ t : ℝ in atTop, ∀ n : ℕ, 0 < n → B (t*q^n) ≤ A t*b^n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt hb).eventually (eventually_ge_atTop (M/(c/2))))
  have hsmall : ∀ᶠ t : ℝ in atTop, ∀ n ∈ Finset.range N,
      0 < n → B (t*q^n) ≤ A t*b^n := by
    apply (eventually_all_finset _).mpr
    intro n _
    by_cases hn : 0 < n
    · have hlim := hB.comp (tendsto_id.atTop_mul_const (pow_pos hq n))
      have hgap : c < c*b^n := by
        exact lt_mul_of_one_lt_right hc (one_lt_pow₀ hb hn.ne')
      filter_upwards [hlim.eventually_lt (hA.mul_const (b^n)) hgap] with t ht
      exact fun _ => ht.le
    · exact Eventually.of_forall fun _ h => (hn h).elim
  filter_upwards [hsmall,hA.eventually_const_lt (by linarith : c/2<c),eventually_ge_atTop (0:ℝ)]
    with t hsm ht ht₀
  intro n hn
  by_cases h : n<N
  · exact hsm n (Finset.mem_range.mpr h) hn
  · have hbase := (div_le_iff₀ (by linarith : 0 < c/2)).mp (hN n (by omega))
    apply (hM _ (mul_nonneg ht₀ (pow_nonneg hq.le n))).trans
    rw [mul_comm] at hbase
    exact hbase.trans (mul_le_mul_of_nonneg_right ht.le (pow_nonneg (by linarith) _))

end AnalyticNumberTheory.AnalyticTools
