import AnalyticNumberTheory.DirichletSeries.EulerProduct
import AnalyticNumberTheory.DirichletSeries.FiniteProducts

/-! # Recovering arithmetic identities by comparing local Euler factors -/

noncomputable section
open Complex
open scoped LSeries.notation ArithmeticFunction.zeta ArithmeticFunction.Moebius
namespace AnalyticNumberTheory.DirichletSeries

/-- The ordinary generating function of the prime-power values at p. -/
def primePowerSeries (a : ArithmeticFunction ℂ) (p : ℕ) (z : ℂ) : ℂ :=
  ∑' m : ℕ, a (p^m) * z^m

/-- Equality of the local products in a common half-plane gives a convolution
identity by the uniqueness of absolutely convergent Dirichlet series. -/
theorem convolution_of_primePowerSeries {a b c : ArithmeticFunction ℂ} {σ : ℝ}
    (ha : a.IsMultiplicative) (hb : b.IsMultiplicative) (hc : c.IsMultiplicative)
    (hsa : ∀ s : ℂ, σ < s.re → LSeriesSummable ↗a s)
    (hsb : ∀ s : ℂ, σ < s.re → LSeriesSummable ↗b s)
    (hsc : ∀ s : ℂ, σ < s.re → LSeriesSummable ↗c s)
    (he : ∀ s : ℂ, σ < s.re → ∀ p : Nat.Primes,
      primePowerSeries a p ((p : ℂ)^(-s)) * primePowerSeries b p ((p : ℂ)^(-s)) =
        primePowerSeries c p ((p : ℂ)^(-s))) : a*b = c := by
  apply (LSeries_mul_eq_iff hsa hsb hsc).mp
  intro s hs
  have h := (eulerProduct_hasProd_of_isMultiplicative' ha (hsa s hs)).mul
    (eulerProduct_hasProd_of_isMultiplicative' hb (hsb s hs))
  have he' := funext (he s hs)
  unfold primePowerSeries at he'
  rw [he'] at h
  exact h.unique (eulerProduct_hasProd_of_isMultiplicative' hc (hsc s hs))

/-- The convolution unit has constant local series one. -/
theorem primePowerSeries_one (p : Nat.Primes) (z : ℂ) : primePowerSeries 1 p z = 1 := by
  rw [primePowerSeries,tsum_eq_single 0]
  · simp
  intro m hm
  have he := (one_lt_pow₀ p.prop.one_lt hm).ne'
  rw [ArithmeticFunction.one_apply,ite_eq_right he,zero_mul]

/-- Local factors of the constant-one sequence are geometric series. -/
theorem primePowerSeries_zeta (p : Nat.Primes) {z : ℂ} (hz : ‖z‖ < 1) :
    primePowerSeries ζ p z = (1-z)⁻¹ := by
  rw [primePowerSeries,← tsum_geometric_of_norm_lt_one hz]
  refine tsum_congr fun m => ?_
  rw [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne
    (pow_ne_zero m p.prop.ne_zero),Nat.cast_one,one_mul]

/-- The local Möbius polynomial follows just from the values at prime powers. -/
theorem primePowerSeries_moebius (p : Nat.Primes) (z : ℂ) :
    primePowerSeries μ p z = 1-z := by
  rw [primePowerSeries,tsum_eq_sum (s := {0,1})]
  · simp [ArithmeticFunction.intCoe_apply,ArithmeticFunction.moebius_apply_prime p.prop,
      sub_eq_add_neg]
  · intro m hm
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hm
    simp [ArithmeticFunction.intCoe_apply,ArithmeticFunction.moebius_apply_prime_pow p.prop hm.1,hm.2]

/-- Analytic proof of Möbius inversion in the convolution ring. It uses
the prime-power values and coefficient bounds, without an inverse-series formula. -/
theorem moebius_inversion_via_euler_products :
    (μ : ArithmeticFunction ℂ) * (ζ : ArithmeticFunction ℂ) = 1 := by
  apply convolution_of_primePowerSeries (σ := 1)
    ArithmeticFunction.isMultiplicative_moebius.intCast
    ArithmeticFunction.isMultiplicative_zeta.natCast ArithmeticFunction.isMultiplicative_one
  · intro s hs
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) hs
    rw [ArithmeticFunction.intCoe_apply]
    rcases ArithmeticFunction.moebius_eq_or n with h|h|h <;> simp [h]
  · intro s hs
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn => ?_) hs
    simp [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hn]
  · exact fun s _ => LSeriesSummable_one s
  · intro s hs p
    have hp : ‖(p:ℂ)^(-s)‖ < 1 := (norm_prime_cpow_le_one_half p hs).trans_lt (by norm_num)
    rw [primePowerSeries_moebius,primePowerSeries_zeta p hp,primePowerSeries_one,
      mul_inv_cancel₀ (one_sub_prime_cpow_ne_zero p.prop hs)]

/-- Coefficient comparison recovers the classical divisor sum of Möbius. -/
theorem sum_moebius_divisors_via_euler_products (n : ℕ) :
    ∑ d ∈ n.divisors, μ d = if n = 1 then 1 else 0 := by
  have h := congrArg (fun a : ArithmeticFunction ℂ => a n) moebius_inversion_via_euler_products
  simp only [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] at h
  exact_mod_cast h

end AnalyticNumberTheory.DirichletSeries
