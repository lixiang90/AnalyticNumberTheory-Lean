import AnalyticNumberTheory.DirichletSeries.EulerProduct
import AnalyticNumberTheory.DirichletSeries.PowerFreeSeries

/-! # Euler products for power-free integers, the totient and the Liouville function -/

noncomputable section
open Complex AnalyticNumberTheory.DivisorProblems
open scoped ArithmeticFunction.Moebius LSeries.notation

namespace AnalyticNumberTheory.DirichletSeries

variable {k : ℕ} {s : ℂ}

/-- The Euler factors of ζ(s)/ζ(ks) are finite geometric sums, since
only exponents below k survive. -/
theorem zeta_div_zeta_mul_eulerProduct (hk : k ≠ 0) (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => ∑ m ∈ Finset.range k, ((p : ℂ)^(-s))^m)
      (riemannZeta s / riemannZeta (k*s)) := by
  have hks : 1 < ((k : ℂ)*s).re := by
    rw [mul_re,natCast_re,natCast_im,zero_mul,sub_zero]
    exact hs.trans_le (le_mul_of_one_le_left (by linarith)
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk))
  have he (p : Nat.Primes) :
      (1 - (p : ℂ)^(-s))⁻¹ * (1 - (p : ℂ)^(-(k*s))) =
        ∑ m ∈ Finset.range k, ((p : ℂ)^(-s))^m := by
    rw [← mul_neg,cpow_nat_mul,← geom_sum_mul_neg,mul_comm _ (1 - (p : ℂ)^(-s)),
      inv_mul_cancel_left₀ (one_sub_prime_cpow_ne_zero p.prop hs)]
  have h := (riemannZeta_eulerProduct_hasProd hs).mul (inv_riemannZeta_eulerProduct_hasProd hks)
  simpa only [he,div_eq_mul_inv] using h

/-- Euler expansion for the Dirichlet series of kth-power-free integers. -/
theorem powerFreeIndicator_eulerProduct (hk : k ≠ 0) (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => ∑ m ∈ Finset.range k, ((p : ℂ)^(-s))^m)
      (LSeries (fun n => (powerFreeIndicator k n : ℂ)) s) := by
  rw [(LSeries_powerFreeIndicator hk hs).2]
  exact zeta_div_zeta_mul_eulerProduct hk hs

/-- The squarefree Euler product with one linear factor per prime. -/
theorem moebius_sq_eulerProduct (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => 1 + (p : ℂ)^(-s))
      (LSeries (fun n => (μ n : ℂ)^2) s) := by
  rw [LSeries_moebius_sq hs]
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
    Nat.cast_ofNat] using zeta_div_zeta_mul_eulerProduct two_ne_zero hs

/-- The generating series of the totient on prime powers, with argument
z in the disk of radius 1/p. -/
theorem hasSum_totient_prime_pow {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : ‖p*z‖ < 1) :
    HasSum (fun m : ℕ => ((p^m).totient : ℂ) * z^m) ((1-z)/(1-p*z)) := by
  have hne : 1-p*z ≠ 0 := sub_ne_zero.mpr (by
    intro he
    rw [← he,norm_one] at hz
    exact lt_irrefl _ hz)
  rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one,pow_zero,Nat.totient_one,
    Nat.cast_one,pow_zero,mul_one]
  have he (m : ℕ) : ((p^(m+1)).totient : ℂ) * z^(m+1) =
      ((p:ℂ)-1)*z*(p*z)^m := by
    rw [Nat.totient_prime_pow_succ hp,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hp.one_le,
      Nat.cast_one,pow_succ,mul_pow]
    ring
  simp_rw [he]
  convert (hasSum_geometric_of_norm_lt_one hz).mul_left (((p:ℂ)-1)*z) using 1
  change (1-z)/(1-p*z) - 1 = ((p:ℂ)-1)*z*(1-p*z)⁻¹
  rw [← div_eq_mul_inv,div_sub_one hne]
  congr 1
  ring

/-- At z = p^(-s) the two linear terms in the totient factor have
exponents -s and 1-s. -/
theorem hasSum_totient_local (p : Nat.Primes) (hs : 2 < s.re) :
    HasSum (fun m : ℕ => ((p.val^m).totient : ℂ) * ((p : ℂ)^(-s))^m)
      ((1-(p:ℂ)^(-s))/(1-(p:ℂ)^(1-s))) := by
  have he : (p:ℂ)*(p:ℂ)^(-s) = (p:ℂ)^(1-s) := by
    rw [sub_eq_add_neg,cpow_add _ _ (Nat.cast_ne_zero.mpr p.prop.ne_zero),cpow_one]
  rw [← he]
  apply hasSum_totient_prime_pow p.prop
  rw [he,← neg_sub]
  exact (norm_prime_cpow_le_one_half p (by rw [sub_re,one_re]; linarith :
    1 < (s-1).re)).trans_lt (by norm_num)

/-- Euler's totient series as a product of quotients of linear factors. -/
theorem totient_eulerProduct (hs : 2 < s.re) :
    HasProd (fun p : Nat.Primes => (1-(p:ℂ)^(-s))/(1-(p:ℂ)^(1-s)))
      (riemannZeta (s-1) / riemannZeta s) := by
  have h := eulerProduct_hasProd_of_coprime_mul' (f := fun n => (n.totient : ℂ))
    (by simp) (fun h => by rw [Nat.totient_mul h,Nat.cast_mul]) (LSeriesSummable_totient_iff.mpr hs)
  simpa only [fun p : Nat.Primes => (hasSum_totient_local p hs).tsum_eq,
    LSeries_totient_eq hs] using h

/-- The Liouville product is the reciprocal of the squarefree product. -/
theorem liouville_eulerProduct_hasProd (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (1 + (p : ℂ)^(-s))⁻¹)
      (riemannZeta (2*s) / riemannZeta s) := by
  have h := moebius_sq_eulerProduct hs
  rw [LSeries_moebius_sq hs] at h
  have hks : 1 < (2*s).re := by simp; linarith
  have hn := div_ne_zero (riemannZeta_ne_zero_of_one_lt_re hs) (riemannZeta_ne_zero_of_one_lt_re hks)
  simpa only [inv_div] using h.inv₀ hn

end AnalyticNumberTheory.DirichletSeries
