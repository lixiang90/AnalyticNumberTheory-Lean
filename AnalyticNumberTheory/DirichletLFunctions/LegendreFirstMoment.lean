import AnalyticNumberTheory.DirichletLFunctions.CharacterHalfIntervals
import AnalyticNumberTheory.DirichletLFunctions.LegendreSpecialValues
import AnalyticNumberTheory.DirichletLFunctions.RootCharacterMean

/-! # Sign and parity of the Legendre first moment

For a prime 3 modulo 4 the integer first moment is a negative odd number.
Its sign comes from positivity of the Dirichlet value at one, while the
parity follows directly from the finite sum.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace AnalyticNumberTheory.DirichletLFunctions

variable {p : ℕ} [Fact p.Prime]

/-- The signed sum of least representatives weighted by the Legendre symbol. -/
def legendreFirstMoment (p : ℕ) [Fact p.Prime] : ℤ :=
  characterResidueMoment (quadraticChar (ZMod p))

/-- Integer sum formula for the first moment, including the zero term. -/
theorem legendreFirstMoment_eq_sum (p : ℕ) [Fact p.Prime] :
    legendreFirstMoment p = ∑ n ∈ range p, legendreSym p n * (n : ℤ) := by
  simp only [legendreFirstMoment, characterResidueMoment_eq_range, legendreSym, Int.cast_natCast]

/-- Real embedding of the integer moment appearing in the analytic value formula. -/
theorem legendreFirstMoment_cast_real (p : ℕ) [Fact p.Prime] :
    ((legendreFirstMoment p : ℤ) : ℝ) = ∑ n ∈ range p, (legendreSym p n : ℝ) * n := by
  rw [legendreFirstMoment_eq_sum]
  push_cast
  rfl

/-- The first moment at a prime 3 modulo 4 is strictly negative. -/
theorem legendreFirstMoment_neg (hp : p % 4 = 3) : legendreFirstMoment p < 0 := by
  have hp' : p.Prime := Fact.out
  have hr := legendreCharacter_real_primitive (p := p) (by omega : p ≠ 2)
  have hpos := re_LFunction_one_pos_of_rootWeighted hp'.two_le
    ((isPrimitive_prime_iff_ne_one hp' _).mp hr.2) ((isReal_iff_sq_eq_one _).mp hr.1)
  rw [legendre_LFunction_one_of_three_mod_four hp, Complex.ofReal_re, ← legendreFirstMoment_cast_real] at hpos
  have hd : 0 < (p : ℝ) * Real.sqrt p := by
    have := hp'.pos
    positivity
  have hnum := (div_pos_iff_of_pos_right hd).mp hpos
  by_contra! ht
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le)
    (by exact_mod_cast ht : 0 ≤ ((legendreFirstMoment p : ℤ) : ℝ)))) hnum

/-- Modulo two the first moment equals the ordinary triangular sum, which
is odd precisely in the prime case 3 modulo 4 considered here. -/
theorem legendreFirstMoment_odd (hp : p % 4 = 3) : Odd (legendreFirstMoment p) := by
  have htri : Odd (∑ n ∈ range p, n) := by
    have ht := sum_range_id_mul_two p
    rw [show p - 1 = 2 * (2 * (p / 4) + 1) by omega] at ht
    have he : (∑ n ∈ range p, n) = p * (2 * (p / 4) + 1) := by nlinarith only [ht]
    rw [he]
    exact (Nat.odd_iff.mpr (by omega : p % 2 = 1)).mul (Nat.odd_iff.mpr (by omega))
  rw [← ZMod.intCast_eq_one_iff_odd, legendreFirstMoment_eq_sum, Int.cast_sum]
  calc
    _ = ∑ n ∈ range p, (n : ZMod 2) := by
      apply sum_congr rfl
      intro n hn
      by_cases hzero : n = 0
      · simp [hzero]
      · have hz : ((n : ℤ) : ZMod p) ≠ 0 := by
          rw [Int.cast_natCast]
          exact (ZMod.natCast_eq_zero_iff n p).not.mpr
            (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hzero) (mem_range.mp hn))
        rcases legendreSym.eq_one_or_neg_one p hz with h | h
        · simp [h]
        · simp only [h, Int.cast_mul, Int.cast_neg, Int.cast_one, Int.cast_natCast,
            show (-1 : ZMod 2) = 1 by decide, one_mul]
    _ = 1 := by simpa only [Nat.cast_sum] using htri.natCast_zmod_two

end AnalyticNumberTheory.DirichletLFunctions
