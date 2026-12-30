import AnalyticNumberTheory.DirichletSeries.PrimeDivisorSums
import AnalyticNumberTheory.DivisorProblems.PowerFree

/-! # The Dirichlet series of kth-power-free integers -/

noncomputable section
open Complex AnalyticNumberTheory.DivisorProblems
open scoped ArithmeticFunction.Moebius LSeries.notation

namespace AnalyticNumberTheory.DirichletSeries

variable {k : ℕ} {s : ℂ}

/-- At exponent one, only n = 1 survives and the series is one on the whole plane. -/
theorem LSeries_powerFreeIndicator_one (s : ℂ) :
    LSeriesSummable (fun n => (powerFreeIndicator 1 n : ℂ)) s ∧
      LSeries (fun n => (powerFreeIndicator 1 n : ℂ)) s = 1 := by
  have he : (fun n => (powerFreeIndicator 1 n : ℂ)) = δ := by
    funext n
    simp [powerFreeIndicator_one,LSeries.delta]
  rw [he,LSeries_delta,Pi.one_apply]
  exact ⟨by simpa only [ArithmeticFunction.one_eq_delta] using LSeriesSummable_one s,rfl⟩

/-- Möbius inversion on kth-power divisors yields the quotient ζ(s)/ζ(ks). -/
theorem LSeries_powerFreeIndicator (hk : k ≠ 0) (hs : 1 < s.re) :
    LSeriesSummable (fun n => (powerFreeIndicator k n : ℂ)) s ∧
      LSeries (fun n => (powerFreeIndicator k n : ℂ)) s =
        riemannZeta s / riemannZeta (k * s) := by
  have hks : 1 < ((k : ℂ) * s).re := by
    rw [mul_re,natCast_re,natCast_im,zero_mul,sub_zero]
    exact hs.trans_le (le_mul_of_one_le_left (by linarith) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk))
  have he (n : ℕ) :
      ∑ m ∈ (Nat.floorRoot k n).divisors, (μ m : ℂ) = (powerFreeIndicator k n : ℂ) := by
    exact_mod_cast sum_moebius_divisors_floorRoot k n
  simpa only [he,LSeries_moebius_eq_inv_riemannZeta hks,div_eq_mul_inv] using
    LSeries_powerDivisorSum hk hs (LSeriesSummable_moebius_iff.mpr hks)

/-- For every k at least two, all primes are kth-power-free and the
abscissa is exactly one, with no absolute convergence on the boundary. -/
theorem LSeriesSummable_powerFreeIndicator_iff (hk : 2 ≤ k) :
    LSeriesSummable (fun n => (powerFreeIndicator k n : ℂ)) s ↔ 1 < s.re := by
  refine ⟨fun h => one_lt_re_of_summable_of_one_le_norm_prime h ?_,
    fun hs => (LSeries_powerFreeIndicator (by omega : k ≠ 0) hs).1⟩
  intro p hp
  have hpf := (isPowerFree_two_iff.mpr hp.squarefree).mono hk
  simp [powerFreeIndicator_eq_one.mpr hpf]

/-- The square of the Möbius function is the exponent-two instance. -/
theorem LSeries_moebius_sq (hs : 1 < s.re) :
    LSeries (fun n => (μ n : ℂ)^2) s = riemannZeta s / riemannZeta (2 * s) := by
  have he (n : ℕ) : (μ n : ℂ)^2 = (powerFreeIndicator 2 n : ℂ) := by
    exact_mod_cast (powerFreeIndicator_two n).symm
  simp_rw [he]
  simpa only [Nat.cast_ofNat] using (LSeries_powerFreeIndicator two_ne_zero hs).2

end AnalyticNumberTheory.DirichletSeries
