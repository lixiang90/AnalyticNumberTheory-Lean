import AnalyticNumberTheory.ExponentialSums.QuadraticGaussEvaluation
import AnalyticNumberTheory.ExponentialSums.LegendreGaussSums

/-! # Explicit values of quadratic Gauss sums

The residue of the modulus modulo four determines the canonical quadratic
sum. At an odd prime this fixes the sign of the Legendre Gauss sum and hence
the complex value for every quadratic polynomial with nonzero leading term.
-/

noncomputable section

open Complex
open AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.ExponentialSums

private theorem e_neg_mod_four (q : ℕ) : e (-(q : ℝ) / 4) = e (-((q % 4 : ℕ) : ℝ) / 4) := by
  have hq : (4 : ℝ) * ((q / 4 : ℕ) : ℝ) + ((q % 4 : ℕ) : ℝ) = q := by
    exact_mod_cast Nat.div_add_mod q 4
  rw [show -(q : ℝ) / 4 = -((q % 4 : ℕ) : ℝ) / 4 + ((-((q / 4 : ℕ) : ℤ) : ℤ) : ℝ) by
    simp only [Int.cast_neg, Int.cast_natCast]; linarith only [hq], e_add_int]

/-- The exact value of S(q,1,2). Its factor multiplying √q is respectively
1+i, 1, 0 or i for residues 0, 1, 2 or 3 modulo four. -/
theorem completeExpSum_quadratic_mod_four (q : ℕ) [NeZero q] :
    completeExpSum q 1 2 =
      (if q % 4 = 0 then 1 + I else if q % 4 = 1 then 1 else if q % 4 = 2 then 0 else I) *
        (Real.sqrt q : ℂ) := by
  have h1 : e (-(1 : ℝ) / 4) = -I := by
    unfold e
    convert Complex.exp_neg_pi_div_two_mul_I using 2
    push_cast
    ring
  have h2 : e (-(2 : ℝ) / 4) = -1 := by
    unfold e
    convert Complex.exp_neg_pi_mul_I using 2
    push_cast
    ring
  have hpos : e ((1 : ℝ) / 4) = I := by
    unfold e
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    ring
  have h3 : e (-(3 : ℝ) / 4) = I := by
    rw [show -(3 : ℝ) / 4 = (1 : ℝ) / 4 + ((-1 : ℤ) : ℝ) by norm_num, e_add_int, hpos]
  rw [completeExpSum_quadratic_fresnel, e_neg_mod_four]
  have hr := Nat.mod_lt q (by decide : 0 < 4)
  rcases (by omega : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3) with h | h | h | h
  all_goals rw [h]
  all_goals simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, neg_zero, zero_div, e_zero, h1, h2, h3]
  all_goals norm_num
  all_goals ring_nf
  all_goals rw [Complex.I_sq]; ring

/-- The standard Legendre Gauss sum is the positive square root of p if
p is 1 modulo 4, and i times that positive square root if p is 3 modulo 4. -/
theorem legendreGaussSum_one_eq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    DirichletLFunctions.gaussSum (legendreCharacter p) 1 =
      (if p % 4 = 1 then 1 else I) * (Real.sqrt p : ℂ) := by
  have hu : completeExpSum p 1 2 = DirichletLFunctions.gaussSum (legendreCharacter p) 1 := by
    rw [completeExpSum_quadratic_eq, Nat.cast_one, completeQuadraticSum_eq_legendreGaussSum hp,
      ite_eq_right one_ne_zero, zero_add]
  rw [← hu, completeExpSum_quadratic_mod_four]
  have ho := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp)
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h <;> simp [h]

/-- Full complex evaluation for a quadratic with nonzero leading coefficient
at an odd prime. The shift is computed in the residue field. -/
theorem completeQuadraticSum_prime_eq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a : ZMod p} (ha : a ≠ 0) (b : ZMod p) :
    let h := b / (2 * a)
    completeQuadraticSum a b = ZMod.stdAddChar (-(a * h ^ 2)) *
      (legendreCharacter p a * ((if p % 4 = 1 then 1 else I) * (Real.sqrt p : ℂ))) := by
  rw [completeQuadraticSum_prime_twist hp ha, legendreGaussSum_one_eq hp]

end AnalyticNumberTheory.ExponentialSums
