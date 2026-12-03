import AnalyticNumberTheory.DirichletSeries.EulerLogMoment
import AnalyticNumberTheory.DivisorProblems.ReciprocalTotientEulerProduct
import AnalyticNumberTheory.DivisorProblems.ReciprocalTotientAsymptotic

/-! # An explicit prime series for the constant in the mean of reciprocal totients -/

open Real Finset
open AnalyticNumberTheory.DirichletSeries

namespace AnalyticNumberTheory.DivisorProblems

/-- The normalized contribution of a prime to the logarithmic moment of
μ²(n)/(n φ(n)). Only the first power contributes to the local moment. -/
theorem reciprocalTotientCoefficient_local_log {p : ℕ} (hp : p.Prime) :
    HasSum (fun j : ℕ => reciprocalTotientCoefficient (p^j) * log (p^j : ℕ))
      ((1 + 1 / ((p : ℝ)*(p-1))) * (log p / ((p : ℝ)*(p-1)+1))) := by
  have support (j : ℕ) (hj : j ≠ 1) :
      reciprocalTotientCoefficient (p^j) * log (p^j : ℕ) = 0 := by
    by_cases hj₀ : j = 0
    · simp [hj₀]
    have hsq : ¬ Squarefree (p^j) := by
      rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
      omega
    simp [reciprocalTotientCoefficient, reciprocalTotientWeight_apply, hsq]
  convert hasSum_single (L := .unconditional ℕ) 1 support using 1
  rw [pow_one, reciprocalTotientCoefficient, reciprocalTotientWeight_apply,
    ite_eq_left hp.squarefree, Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hden : 0 < (p : ℝ) * (p-1) := mul_pos (by positivity) (sub_pos.mpr hp')
  field_simp [(by linarith : (p : ℝ) - 1 ≠ 0), (by linarith : (p : ℝ)*(p-1)+1 ≠ 0)]

/-- The global logarithmic moment divided by the total mass is the sum of
log p/(p(p−1)+1) over primes. -/
theorem hasSum_reciprocalTotient_prime_log :
    HasSum (fun p : Nat.Primes => log p.val / ((p.val : ℝ)*(p.val-1)+1))
      ((∑' n : ℕ, reciprocalTotientCoefficient n * log n) / reciprocalTotientMass) := by
  have hA : 0 < reciprocalTotientMass := zero_lt_one.trans_le one_le_reciprocalTotientMass
  apply hasSum_normalized_euler_log_moment (a := fun p => 1 + 1 / ((p.val : ℝ)*(p.val-1)))
    (by simp [reciprocalTotientCoefficient])
    (by simp [reciprocalTotientCoefficient, reciprocalTotientWeight_multiplicative.1])
    (fun {_ _} h => reciprocalTotientCoefficient_mul h)
    summable_reciprocalTotientCoefficient.abs summable_reciprocalTotientCoefficient_mul_log.abs hA.ne'
  intro p
  refine ⟨?_, reciprocalTotientCoefficient_local_log p.prop⟩
  rw [← reciprocalTotientCoefficient_local_factor p.prop]
  exact (summable_reciprocalTotientCoefficient.comp_injective (Nat.pow_right_injective p.prop.one_lt)).hasSum

/-- The ordinary inverse-totient constant equals the residue times Euler's
constant less an explicit convergent prime sum. -/
theorem reciprocalTotientConstant_eq_prime_sum :
    reciprocalTotientConstant = reciprocalTotientMass * (eulerMascheroniConstant -
      ∑' p : Nat.Primes, log p.val / ((p.val : ℝ)*(p.val-1)+1)) := by
  rw [hasSum_reciprocalTotient_prime_log.tsum_eq, reciprocalTotientConstant_eq_mass_sub_moment,
    mul_sub, mul_div_cancel₀ _ (zero_lt_one.trans_le one_le_reciprocalTotientMass).ne']

end AnalyticNumberTheory.DivisorProblems
