module

public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-! # Quadratic remainders in logarithms of prime Euler factors

For Re(s) ≥ 1 the first-order term of each logarithm is χ(p)/p^s.
Removing it leaves a normally convergent series on the closed half-plane.
-/

public noncomputable section

open Complex Filter Finset
open scoped Topology

namespace AnalyticNumberTheory.DirichletLFunctions

/-- The first-order term in the logarithm of a character Euler factor. -/
@[expose]
def primeEulerTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (p : ℕ) (s : ℂ) : ℂ :=
  χ p * (p : ℂ)^(-s)

/-- At a prime the Euler term has norm at most 1/p throughout the closed half-plane Re(s) ≥ 1. -/
theorem norm_primeEulerTerm_le_inv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {p : ℕ}
    (hp : p.Prime) {s : ℂ} (hs : 1 ≤ s.re) : ‖primeEulerTerm χ p s‖ ≤ (p : ℝ)⁻¹ := by
  rw [primeEulerTerm, norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hp.pos),
    Complex.neg_re, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) (neg_le_neg hs)

private theorem norm_primeEulerTerm_le_half {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 ≤ s.re) : ‖primeEulerTerm χ p s‖ ≤ 1/2 := by
  apply (norm_primeEulerTerm_le_inv χ hp hs).trans
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)

private theorem euler_sub_mem_slitPlane {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 ≤ s.re) : 1 - primeEulerTerm χ p s ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  left
  have h := (Complex.re_le_norm _).trans (norm_primeEulerTerm_le_half χ hp hs)
  rw [sub_re, one_re]
  linarith

/-- The prime-power contribution of order at least two in a prime logarithm, extended by zero off the primes. -/
@[expose]
def primeEulerLogRemainder {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℕ) : ℂ :=
  if n.Prime then -Complex.log (1 - primeEulerTerm χ n s) - primeEulerTerm χ n s else 0

private theorem norm_neg_log_one_sub_sub_le_sq {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖-Complex.log (1-z)-z‖ ≤ ‖z‖^2 := by
  have hz' : ‖-z‖ < 1 := by rw [norm_neg]; linarith
  have h := Complex.norm_log_one_add_sub_self_le hz'
  have h₁ : (1-‖z‖)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ (by linarith)]
    linarith
  have hh : ‖-Complex.log (1-z)-z‖ = ‖Complex.log (1-z)+z‖ := by
    rw [show -Complex.log (1-z)-z = -(Complex.log (1-z)+z) by ring, norm_neg]
  rw [hh]
  simp only [norm_neg, sub_neg_eq_add, ← sub_eq_add_neg] at h
  exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg ‖z‖)])

/-- A summable bound for the Euler logarithm remainder, uniform up to Re(s)=1. -/
theorem norm_primeEulerLogRemainder_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n : ℕ) {s : ℂ} (hs : 1 ≤ s.re) : ‖primeEulerLogRemainder χ s n‖ ≤ ((n : ℝ)^2)⁻¹ := by
  by_cases hp : n.Prime
  · rw [primeEulerLogRemainder, ite_eq_left hp]
    apply (norm_neg_log_one_sub_sub_le_sq (norm_primeEulerTerm_le_half χ hp hs)).trans
    simpa only [inv_pow] using (pow_le_pow_left₀ (norm_nonneg _) (norm_primeEulerTerm_le_inv χ hp hs) 2)
  · simp only [primeEulerLogRemainder, ite_eq_right hp, norm_zero]
    positivity

/-- Absolute convergence of the sum of prime logarithm remainders. -/
theorem summable_primeEulerLogRemainder {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 ≤ s.re) : Summable (primeEulerLogRemainder χ s) :=
  Summable.of_norm_bounded (Real.summable_nat_pow_inv.mpr one_lt_two)
    (fun n => norm_primeEulerLogRemainder_le χ n hs)

/-- Uniform convergence of the correction series on the whole closed half-plane. -/
theorem tendstoUniformlyOn_primeEulerLogRemainder {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    TendstoUniformlyOn (fun N s => ∑ n ∈ range N, primeEulerLogRemainder χ s n)
      (fun s => ∑' n, primeEulerLogRemainder χ s n) atTop {s : ℂ | 1 ≤ s.re} :=
  tendstoUniformlyOn_tsum_nat_eventually (Real.summable_nat_pow_inv.mpr one_lt_two)
    (.of_forall fun n _ hs => norm_primeEulerLogRemainder_le χ n hs)

/-- The sum of the prime-power remainders is continuous on the closed half-plane. -/
theorem continuousOn_tsum_primeEulerLogRemainder {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ContinuousOn (fun s => ∑' n, primeEulerLogRemainder χ s n) {s : ℂ | 1 ≤ s.re} := by
  apply continuousOn_tsum _ (Real.summable_nat_pow_inv.mpr one_lt_two)
    (fun n _ hs => norm_primeEulerLogRemainder_le χ n hs)
  intro n
  by_cases hp : n.Prime
  · intro s hs
    have ht : Continuous (fun z => primeEulerTerm χ n z) :=
      continuous_const.mul ((continuous_const_cpow' (Nat.cast_ne_zero.mpr hp.ne_zero)).comp continuous_neg)
    have hb : ContinuousAt (fun z => 1 - primeEulerTerm χ n z) s := continuousAt_const.sub ht.continuousAt
    have hg : ContinuousAt (fun z => Complex.log (1 - primeEulerTerm χ n z)) s :=
      hb.clog (euler_sub_mem_slitPlane χ hp hs)
    simp only [primeEulerLogRemainder, ite_eq_left hp]
    exact (hg.neg.sub ht.continuousAt).continuousWithinAt
  · simpa only [primeEulerLogRemainder, ite_eq_right hp] using
      (continuousOn_const : ContinuousOn (fun _ : ℂ => (0 : ℂ)) {s : ℂ | 1 ≤ s.re})

/-- Exponentiating the linear prime sum and the finite correction gives exactly the truncated Euler product. -/
theorem exp_primeSum_add_logRemainder {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (N : ℕ) {s : ℂ} (hs : 1 ≤ s.re) :
    Complex.exp ((∑ p ∈ Nat.primesLE N, primeEulerTerm χ p s) +
      ∑ n ∈ range (N+1), primeEulerLogRemainder χ s n) =
      ∏ p ∈ Nat.primesLE N, (1 - primeEulerTerm χ p s)⁻¹ := by
  have hsum : (∑ n ∈ range (N+1), primeEulerLogRemainder χ s n) =
      ∑ p ∈ Nat.primesLE N, (-Complex.log (1 - primeEulerTerm χ p s) - primeEulerTerm χ p s) := by
    rw [Nat.primesLE_eq_filter_range, sum_filter]
    rfl
  rw [hsum, ← sum_add_distrib, Complex.exp_sum]
  apply prod_congr rfl
  intro p hp
  have hne := Complex.slitPlane_ne_zero (euler_sub_mem_slitPlane χ (Nat.prime_of_mem_primesLE hp) hs)
  rw [show primeEulerTerm χ p s + (-Complex.log (1-primeEulerTerm χ p s) - primeEulerTerm χ p s) =
      -Complex.log (1-primeEulerTerm χ p s) by abel, Complex.exp_neg, Complex.exp_log hne]

end AnalyticNumberTheory.DirichletLFunctions
