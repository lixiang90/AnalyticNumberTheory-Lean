import AnalyticNumberTheory.AdditiveNumberTheory.PrimeSquarefreeCount

/-! # The large square-divisor error in the prime plus squarefree problem -/

noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open AnalyticNumberTheory.DivisorProblems AnalyticNumberTheory.PrimeDistribution
namespace AnalyticNumberTheory.AdditiveNumberTheory

/-- A finite reciprocal-square tail at natural endpoints, with absolute constant one. -/
theorem sum_Ioc_inv_sq_le {D N : ℕ} (hD : 1 ≤ D) (hDN : D ≤ N) :
    (∑ d ∈ Ioc D N, (1 : ℝ)/(d : ℝ)^2) ≤ (D : ℝ)⁻¹ := by
  let f (d : ℕ) := (1 : ℝ)/(d : ℝ)^2
  have H : (∑ d ∈ Icc 1 D, f d)+(∑ d ∈ Ioc D N, f d) = ∑ d ∈ Icc 1 N, f d := by
    simpa only [← Icc_add_one_left_eq_Ioc,zero_add] using sum_Ioc_consecutive f (Nat.zero_le D) hDN
  have hu := summable_one_div_sq.sum_le_tsum (Icc 1 N) (fun d _ => by positivity)
  rw [tsum_one_div_sq] at hu
  change (∑ d ∈ Icc 1 N, f d) ≤ _ at hu
  have hl := (abs_le.mp (abs_sum_Icc_one_div_sq_sub_le hD)).1
  change _ ≤ (∑ d ∈ Icc 1 D, f d)-_ at hl
  change (∑ d ∈ Ioc D N, f d) ≤ _
  linarith only [H,hu,hl]

/-- Removing all square divisors d² with d > D costs at most m/D + √m,
independently of the reducedness of the residue class. -/
theorem abs_primeSquarefreeCount_sub_truncated {m D : ℕ} (hD : 1 ≤ D) (hDm : D ≤ m.sqrt) :
    |(primeSquarefreeCount m : ℝ) -
      ∑ d ∈ Icc 1 D, (μ d : ℝ)*strictPrimeClassCount m (d^2)| ≤
        (m : ℝ)/D + m.sqrt := by
  let f (d : ℕ) := (μ d : ℝ)*strictPrimeClassCount m (d^2)
  let S := Ioc D m.sqrt
  have hsplit : (∑ d ∈ Icc 1 D, f d)+(∑ d ∈ S, f d)=∑ d ∈ Icc 1 m.sqrt, f d := by
    simpa only [S,← Icc_add_one_left_eq_Ioc,zero_add] using
      sum_Ioc_consecutive f (Nat.zero_le D) hDm
  have hrow (d : ℕ) (hd : d ∈ S) : |f d| ≤ (m : ℝ)*(1/(d : ℝ)^2)+1 := by
    have hd₀ : 0 < d := by have := (mem_Ioc.mp hd).1; omega
    have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
    have hC : 0 ≤ strictPrimeClassCount m (d^2) := Nat.cast_nonneg _
    have hle : strictPrimeClassCount m (d^2) ≤ piAP m (d^2) m := by
      rw [piAP_eq_strictPrimeClassCount]
      split <;> linarith
    dsimp only [f]
    rw [abs_mul,abs_of_nonneg hC]
    apply (mul_le_of_le_one_left hC hμ).trans (hle.trans ?_)
    have hb := piAP_le_div_add_one (Nat.cast_nonneg m) (pow_pos hd₀ 2) m
    simpa only [Nat.cast_pow,div_eq_mul_inv,one_mul] using hb
  rw [primeSquarefreeCount_eq_sum]
  change |(∑ d ∈ Icc 1 m.sqrt, f d) - ∑ d ∈ Icc 1 D, f d| ≤ _
  rw [← hsplit,add_sub_cancel_left]
  apply (abs_sum_le_sum_abs f S).trans ((sum_le_sum hrow).trans ?_)
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
  have hcard : (S.card : ℝ) ≤ m.sqrt := by
    dsimp only [S]
    rw [Nat.card_Ioc]
    exact_mod_cast Nat.sub_le m.sqrt D
  exact (add_le_add (mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le hD hDm) (Nat.cast_nonneg m)) hcard).trans_eq (by ring)

end AnalyticNumberTheory.AdditiveNumberTheory
