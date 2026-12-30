import AnalyticNumberTheory.DirichletSeries.DivisorPowers
import AnalyticNumberTheory.DirichletSeries.EulerProduct
import AnalyticNumberTheory.DivisorProblems.OrderedDivisorFactors
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Binomial Euler factors of convolution powers -/

noncomputable section
open Complex AnalyticNumberTheory.DivisorProblems
namespace AnalyticNumberTheory.DirichletSeries

variable {s : ℂ}

/-- The generating function of the kth divisor counts on the powers of
a fixed prime is the kth power of the geometric series. -/
theorem hasSum_orderedDivisorCount_prime_pow {p : ℕ} (hp : p.Prime)
    {z : ℂ} (hz : ‖z‖ < 1) (k : ℕ) :
    HasSum (fun m : ℕ => (orderedDivisorCount k (p^m) : ℂ) * z^m) ((1-z)⁻¹ ^ k) := by
  cases k with
  | zero =>
    have he (m : ℕ) : (orderedDivisorCount 0 (p^m) : ℂ) * z^m =
        if m = 0 then 1 else 0 := by
      rw [orderedDivisorCount_prime_pow hp]
      cases m <;> simp
    simp_rw [he,pow_zero]
    exact hasSum_ite_eq 0 1
  | succ k =>
    simp_rw [orderedDivisorCount_succ_prime_pow hp]
    simpa only [one_div,inv_pow] using hasSum_choose_mul_geometric_of_norm_lt_one k hz

/-- At any point of absolute convergence the local expansion of D_f(s)^k
has coefficients dₖ(p^m), with argument f(p) p^(-s). -/
theorem orderedDivisorCount_eulerProduct (f : ℕ →* ℂ) (hs : LSeriesSummable f s) (k : ℕ) :
    HasProd (fun p : Nat.Primes =>
      ∑' m : ℕ, (orderedDivisorCount k (p.val^m) : ℂ) * (f p * (p : ℂ)^(-s))^m)
      (LSeries f s ^ k) := by
  let g := lseriesTermHom f f.map_one (fun m n _ _ => f.map_mul m n) s
  have hg : Summable (g : ℕ → ℂ) := hs
  have he (p : Nat.Primes) : ‖f p * (p : ℂ)^(-s)‖ < 1 := by
    have ht := hg.norm_lt_one (f := g.toMonoidHom) p.prop.one_lt
    change ‖LSeries.term f s p‖ < 1 at ht
    rwa [LSeries.term_of_ne_zero p.prop.ne_zero,div_eq_mul_inv,← cpow_neg] at ht
  simp_rw [fun p : Nat.Primes => (hasSum_orderedDivisorCount_prime_pow p.prop (he p) k).tsum_eq]
  exact (eulerProduct_hasProd_of_monoidHom f hs).pow k

/-- Binomial Euler expansion for the positive integer powers of the zeta function. -/
theorem zeta_pow_binomial_eulerProduct (hs : 1 < s.re) (k : ℕ) :
    HasProd (fun p : Nat.Primes =>
      ∑' m : ℕ, ((m+k).choose k : ℂ) * ((p : ℂ)^(-s))^m) (riemannZeta s ^ (k+1)) := by
  have h := orderedDivisorCount_eulerProduct 1 (LSeriesSummable_one_iff.mpr hs) (k+1)
  have he : ⇑(1 : ℕ →* ℂ) = (1 : ℕ → ℂ) := rfl
  simpa only [he,Pi.one_apply,one_mul,LSeries_one_eq_riemannZeta hs,
    fun p : Nat.Primes => orderedDivisorCount_succ_prime_pow p.prop] using h

/-- The character L-function expansion weights the argument of each
binomial factor by the character value, including zero at excluded primes. -/
theorem character_pow_binomial_eulerProduct {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hs : 1 < s.re) (k : ℕ) :
    HasProd (fun p : Nat.Primes =>
      ∑' m : ℕ, ((m+k).choose k : ℂ) * (χ p * (p : ℂ)^(-s))^m)
      (χ.LFunction s ^ (k+1)) := by
  let f : ℕ →* ℂ :=
    { toFun := fun n => χ n
      map_one' := by simp
      map_mul' := fun _ _ => by simp }
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have h := orderedDivisorCount_eulerProduct f (χ.LSeriesSummable_of_one_lt_re hs) (k+1)
  simpa only [fun p : Nat.Primes => orderedDivisorCount_succ_prime_pow p.prop] using! h

end AnalyticNumberTheory.DirichletSeries
