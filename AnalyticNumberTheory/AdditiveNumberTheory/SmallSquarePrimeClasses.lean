import AnalyticNumberTheory.AdditiveNumberTheory.PrimeSquarefreeCount
import AnalyticNumberTheory.AdditiveNumberTheory.PrimeSquarefreeDensity
import AnalyticNumberTheory.PrimeDistribution.RelativeProgressionPrimeCounts

/-! # The main term from the small square-divisor moduli -/

noncomputable section
open Finset Real
open scoped ArithmeticFunction.Moebius
open AnalyticNumberTheory.PrimeDistribution
namespace AnalyticNumberTheory.AdditiveNumberTheory

/-- Siegel–Walfisz gives the truncated singular series for square divisors
up to D ≤ (log m)^k. The additive D also accounts for non-reduced classes
and the exclusion of the endpoint prime. -/
theorem abs_small_primeSquarefree_classes (k : ℕ) :
    ∃ K > 0, ∀ {m D : ℕ}, 3 ≤ m → (D : ℝ) ≤ (log m)^k →
      |(∑ d ∈ Icc 1 D, (μ d : ℝ)*strictPrimeClassCount m (d^2)) -
        primePi m*∑ d ∈ Icc 1 D, primeSquarefreeCoefficient m d| ≤
        K*m/(log m)^k+D := by
  obtain ⟨K,hK,HK⟩ := siegelWalfisz_piAP_sub_primePi (b := (k+k : ℕ)) (by positivity) (k+k : ℕ)
  refine ⟨K,hK,?_⟩
  intro m D hm hD
  let L := log m
  let E := K*m/L^(k+k)
  let ε : ℝ := if m.Prime then 1 else 0
  have hmr : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hL : 0 < L := log_pos (by linarith)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hε : |ε| ≤ 1 := by dsimp only [ε]; split <;> norm_num
  have hrow (d : ℕ) (hd : d ∈ Icc 1 D) :
      |(μ d : ℝ)*strictPrimeClassCount m (d^2)-primePi m*primeSquarefreeCoefficient m d| ≤ E+1 := by
    have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    have h₁ := (mem_Icc.mp hd).1
    have hdx : (d : ℝ) ≤ L^k := (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans hD
    have hdq : ((d^2 : ℕ) : ℝ) ≤ L^((k+k : ℕ) : ℝ) := by
      rw [rpow_natCast,pow_add,← sq,Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hdx 2
    rw [primeSquarefreeCoefficient_eq]
    by_cases hc : d.Coprime m
    · rw [ite_eq_left hc,show (μ d : ℝ)*strictPrimeClassCount m (d^2)-primePi m*((μ d : ℝ)/(d^2).totient) =
          (μ d : ℝ)*(strictPrimeClassCount m (d^2)-primePi m/(d^2).totient) by ring,abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) hμ).trans
      have H := HK hmr (one_le_pow₀ h₁ (n := 2)) hdq (hc.symm.pow_right 2)
      rw [rpow_natCast] at H
      have he : strictPrimeClassCount m (d^2)-primePi m/(d^2).totient =
          (piAP m (d^2) m-primePi m/(d^2).totient)-ε := by rw [piAP_eq_strictPrimeClassCount]; dsimp only [ε]; ring
      rw [he]
      exact (abs_sub _ _).trans (add_le_add H hε)
    · have hC : 0 ≤ strictPrimeClassCount m (d^2) := Nat.cast_nonneg _
      rw [ite_eq_right hc,mul_zero,sub_zero,abs_mul,abs_of_nonneg hC]
      have hs := strictPrimeClassCount_le_one_of_not_coprime (m := m) (q := d^2)
        (fun h => hc (h.coprime_dvd_right (dvd_pow_self d (by decide : 2 ≠ 0))).symm)
      exact (mul_le_of_le_one_left (Nat.cast_nonneg _ : 0 ≤ strictPrimeClassCount m (d^2)) hμ).trans (hs.trans (by linarith))
  rw [mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hrow).trans ?_)
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel_right]
  have hh := mul_le_mul_of_nonneg_right hD hE
  have he : L^k*E=K*m/L^k := by dsimp only [E]; rw [pow_add]; field_simp
  change (D : ℝ)*(E+1) ≤ K*m/L^k+D
  change (D : ℝ)*E ≤ L^k*E at hh
  linarith only [hh,he]

end AnalyticNumberTheory.AdditiveNumberTheory
