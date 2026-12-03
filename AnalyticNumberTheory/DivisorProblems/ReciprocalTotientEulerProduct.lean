import AnalyticNumberTheory.DivisorProblems.ReciprocalTotientMeans
import AnalyticNumberTheory.DirichletSeries.IntegerZetaEulerProducts

/-! # The zeta quotient in the mean of reciprocal totients -/

noncomputable section

open Real Finset
open AnalyticNumberTheory.DirichletSeries
namespace AnalyticNumberTheory.DivisorProblems

/-- Only the first power of p contributes to the nonconstant part of its
Euler factor, giving 1 + 1/(p(p−1)). -/
theorem reciprocalTotientCoefficient_local_factor {p : ℕ} (hp : p.Prime) :
    (∑' j : ℕ, reciprocalTotientCoefficient (p^j)) = 1 + 1 / ((p : ℝ) * (p-1)) := by
  have hs (j : ℕ) (hj : j ∉ range 2) : reciprocalTotientCoefficient (p^j) = 0 := by
    have hj' : 2 ≤ j := by simpa only [mem_range, not_lt] using hj
    have hsq : ¬ Squarefree (p^j) := by rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]; omega
    simp [reciprocalTotientCoefficient, reciprocalTotientWeight_apply, hsq]
  rw [tsum_eq_sum hs, sum_range_succ, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one]
  have h₁ : reciprocalTotientCoefficient 1 = 1 := by
    simp [reciprocalTotientCoefficient, reciprocalTotientWeight_multiplicative.1]
  rw [h₁, reciprocalTotientCoefficient, reciprocalTotientWeight_apply, ite_eq_left hp.squarefree,
    Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  simp [div_eq_mul_inv, mul_comm]

/-- The Euler product of the squarefree normalized divisor weights. -/
theorem hasProd_reciprocalTotientMass :
    HasProd (fun p : Nat.Primes => 1 + 1 / ((p.val : ℝ) * (p.val-1))) reciprocalTotientMass := by
  have H := EulerProduct.eulerProduct_hasProd (f := reciprocalTotientCoefficient)
    (by simp [reciprocalTotientCoefficient, reciprocalTotientWeight_multiplicative.1])
    (fun {_ _} h => reciprocalTotientCoefficient_mul h)
    (by simpa only [Real.norm_eq_abs, abs_of_nonneg (reciprocalTotientCoefficient_nonneg _)] using
      summable_reciprocalTotientCoefficient)
    (by simp [reciprocalTotientCoefficient])
  simp_rw [show ∀ p : Nat.Primes, (∑' j : ℕ, reciprocalTotientCoefficient (p.val^j)) =
    1 + 1 / ((p.val : ℝ)*(p.val-1)) from fun p => reciprocalTotientCoefficient_local_factor p.prop] at H
  exact H

/-- The logarithmic coefficient for inverse totients is ζ(2)ζ(3)/ζ(6). -/
theorem reciprocalTotientMass_eq_zeta :
    reciprocalTotientMass = (riemannZeta 2).re * (riemannZeta 3).re / (riemannZeta 6).re := by
  have h₆ := one_le_real_zeta_nat (k := 6) (by decide)
  have hz := ((hasProd_real_zeta_nat (k := 2) (by decide)).mul
    (hasProd_real_zeta_nat (k := 3) (by decide))).div₀
    (hasProd_real_zeta_nat (k := 6) (by decide)) (by linarith)
  have localFactor (p : Nat.Primes) :
      ((1 - 1 / (p.val : ℝ)^2)⁻¹ * (1 - 1 / (p.val : ℝ)^3)⁻¹) / (1 - 1 / (p.val : ℝ)^6)⁻¹ =
        1 + 1 / ((p.val : ℝ) * (p.val-1)) := by
    have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
    have h₂ : (1 : ℝ) < (p.val : ℝ)^2 := one_lt_pow₀ hp (by decide)
    have h₃ : (1 : ℝ) < (p.val : ℝ)^3 := one_lt_pow₀ hp (by decide)
    have hd₂ : 1 - 1/(p.val : ℝ)^2 ≠ 0 := (sub_pos.mpr ((div_lt_one (by positivity)).2 h₂)).ne'
    have hd₃ : 1 - 1/(p.val : ℝ)^3 ≠ 0 := (sub_pos.mpr ((div_lt_one (by positivity)).2 h₃)).ne'
    rw [div_inv_eq_mul]
    field_simp [hd₂, hd₃, (sub_pos.mpr hp).ne', (zero_lt_one.trans hp).ne']
    ring
  simp_rw [localFactor] at hz
  simpa using hasProd_reciprocalTotientMass.unique hz

end AnalyticNumberTheory.DivisorProblems
