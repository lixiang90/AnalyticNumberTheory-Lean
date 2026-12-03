import AnalyticNumberTheory.PrimeDistribution.MangoldtZeroDifferences

/-! # Prime arguments force arbitrarily large tails of the zero expansion -/

noncomputable section

open Complex Real Filter Finset
open scoped ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.RiemannZeta
namespace AnalyticNumberTheory.PrimeDistribution

/-- Any fixed finite list of nontrivial zeros contributes a vanishing
second difference as the base point tends to infinity. -/
theorem tendsto_finite_zero_second_differences (Z : ZetaZeroEnumeration) (S : Finset ℕ) :
    Tendsto (fun x : ℝ => ∑ n ∈ S, linearPoleSecondDifference (Z.zero n) x) atTop (nhds 0) := by
  have h (n : ℕ) : Tendsto (linearPoleSecondDifference (Z.zero n)) atTop (nhds 0) := by
    obtain ⟨_, hpos, hlt⟩ := mem_criticalStripZeros.mp (Z.mem_strip n)
    have hn : Z.zero n ≠ -1 := by intro he; rw [he] at hpos; norm_num at hpos
    exact tendsto_linearPoleSecondDifference_atTop (Z.zero_ne_zero n) hn hlt
  simpa using tendsto_finsetSum S (fun n _ => h n)

/-- At m+1 prime the full nontrivial-zero sum equals 1−log(m+1)
up to a modulus error at most 1/(m³−m). -/
theorem norm_zero_second_differences_at_prime (Z : ZetaZeroEnumeration) {m : ℕ} (hm : 2 ≤ m)
    (hp : Nat.Prime (m + 1)) :
    ‖(∑' n, linearPoleSecondDifference (Z.zero n) m) - (1 - (Real.log (m + 1 : ℝ) : ℂ))‖ ≤
      1 / ((m : ℝ) ^ 3 - m) := by
  simpa only [ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_add_one] using norm_zero_second_differences_sub_vonMangoldt Z hm

/-- Removing any fixed finite set of zeros leaves a remainder whose norm
is arbitrarily large along the primes. Absolute convergence at a fixed
integer therefore cannot give a height cutoff uniform in that integer. -/
theorem frequently_unbounded_prime_zero_second_difference_tail (Z : ZetaZeroEnumeration) (S : Finset ℕ) (B : ℝ) :
    ∃ᶠ m : ℕ in atTop, Nat.Prime (m + 1) ∧
      B < ‖(∑' n, linearPoleSecondDifference (Z.zero n) m) - ∑ n ∈ S, linearPoleSecondDifference (Z.zero n) m‖ := by
  have hp_inf : ∃ᶠ m : ℕ in atTop, Nat.Prime (m + 1) := by
    apply frequently_atTop.mpr
    intro N
    obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (N + 1)
    cases p with
    | zero => omega
    | succ m => exact ⟨m, by omega, hp'⟩
  let F (m : ℕ) := ∑ n ∈ S, linearPoleSecondDifference (Z.zero n) m
  have hF : Tendsto F atTop (nhds 0) := (tendsto_finite_zero_second_differences Z S).comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ m : ℕ in atTop, ‖F m‖ < 1 := hF.norm.eventually_lt_const (by simp)
  have hlarge : ∀ᶠ m : ℕ in atTop, B + 3 < Real.log m :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  apply (hp_inf.and_eventually ((hsmall.and hlarge).and (eventually_ge_atTop 2))).mono
  rintro m ⟨hp, ⟨hsmall, hlarge⟩, hm⟩
  refine ⟨hp, ?_⟩
  let N := ∑' n, linearPoleSecondDifference (Z.zero n) m
  have hm' : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hden : 1 ≤ (m : ℝ) ^ 3 - m := by
    rw [show (m : ℝ) ^ 3 - m = (m - 1) * m * (m + 1) by ring]
    apply one_le_mul_of_one_le_of_one_le
    · exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    · linarith
  have hN : ‖N - (1 - (Real.log (m + 1 : ℝ) : ℂ))‖ ≤ 1 :=
    (norm_zero_second_differences_at_prime Z hm hp).trans ((div_le_one (zero_lt_one.trans_le hden)).mpr hden)
  have hNr := (Complex.re_le_norm _).trans hN
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hNr
  have hFr := (neg_le_neg (Complex.abs_re_le_norm (F m))).trans (neg_abs_le _)
  have hR := (neg_le_neg (Complex.abs_re_le_norm (N - F m))).trans (neg_abs_le _)
  rw [Complex.sub_re] at hR
  change B < ‖N - F m‖
  linarith only [hR, hFr, hNr, hsmall, hlarge, Real.log_le_log (by linarith : 0 < (m : ℝ)) (by linarith : (m : ℝ) ≤ m + 1)]

end AnalyticNumberTheory.PrimeDistribution
