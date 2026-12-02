import AnalyticNumberTheory.ExponentialSums.CompleteQuadraticSums

/-! # Complete power sums on residue rings

The finite exponential sum over integer representatives agrees with the
standard additive character on the residue ring. In degree two its magnitude
is determined by the modulus modulo four when the coefficient is a unit.
-/

noncomputable section

open Finset

namespace AnalyticNumberTheory.ExponentialSums

/-- Complete exponential sum `S(q, a, k) = ∑_{x mod q} exp (2πi a x^k / q)`. -/
def completeExpSum (q a k : ℕ) : ℂ :=
  ∑ x ∈ Finset.range q, Complex.exp (2 * Real.pi * ((a : ℝ) * (x : ℝ) ^ k / (q : ℝ)) * Complex.I)

variable {q : ℕ} [NeZero q]

/-- A complete power sum in terms of the standard additive character modulo q.
The coefficient can be any natural representative. -/
theorem completeExpSum_as_residue_sum (a k : ℕ) :
    completeExpSum q a k = ∑ x : ZMod q, ZMod.stdAddChar ((a : ZMod q) * x ^ k) := by
  symm
  unfold completeExpSum
  refine sum_bij (fun x _ => x.val) (fun x _ => mem_range.mpr x.val_lt)
    (fun _ _ _ _ h => ZMod.val_injective q h) ?_ ?_
  · exact fun b hb => ⟨(b : ZMod q), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hb)⟩
  · intro x _
    rw [show (a : ZMod q) * x ^ k = (((a : ℤ) * (x.val : ℤ) ^ k : ℤ) : ZMod q) by simp,
      ZMod.stdAddChar_coe]
    push_cast
    congr 1
    ring

/-- In degree two a complete power sum is the quadratic sum with zero linear coefficient. -/
theorem completeExpSum_quadratic_eq (a : ℕ) :
    completeExpSum q a 2 = completeQuadraticSum (a : ZMod q) 0 := by
  simp [completeExpSum_as_residue_sum, completeQuadraticSum]

/-- With a unit coefficient the exact magnitude is √q for odd q, √(2q) for
multiples of four, and zero for q congruent to two modulo four. -/
theorem norm_completeExpSum_quadratic {a : ℕ} (ha : a.Coprime q) :
    ‖completeExpSum q a 2‖ =
      if Odd q then Real.sqrt q else if 4 ∣ q then Real.sqrt (2 * (q : ℝ)) else 0 := by
  rw [completeExpSum_quadratic_eq]
  by_cases ho : Odd q
  · rw [ite_eq_left ho, norm_completeQuadraticSum_of_odd ho ((ZMod.isUnit_iff_coprime a q).mpr ha)]
  · rw [ite_eq_right ho]
    obtain ⟨m, rfl⟩ := (Nat.not_odd_iff_even.mp ho).two_dvd
    have : NeZero m := ⟨fun hm => NeZero.ne (2 * m) (by simp [hm])⟩
    have haodd : Odd a := (Nat.Coprime.of_dvd_right (dvd_mul_right 2 m) ha).odd_of_right
    have hfour : 4 ∣ 2 * m ↔ Even m := by rw [even_iff_two_dvd]; omega
    simpa [hfour, Nat.even_mul, Nat.not_even_iff_odd.mpr haodd] using norm_completeQuadraticSum_of_even m a 0 ha

/-- Quadratic complete exponential sum bound for a positive modulus and a unit coefficient. -/
theorem completeExpSum_quadratic_bound {q : ℕ} (hq : 1 ≤ q) {a : ℕ} (hcop : Nat.Coprime a q) :
    ‖completeExpSum q a 2‖ ≤ Real.sqrt (2 * (q : ℝ)) := by
  have : NeZero q := ⟨by omega⟩
  rw [norm_completeExpSum_quadratic hcop]
  split_ifs
  · exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) q])
  · exact le_rfl
  · exact Real.sqrt_nonneg _

end AnalyticNumberTheory.ExponentialSums
