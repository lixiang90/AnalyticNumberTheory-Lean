import AnalyticNumberTheory.SieveMethods.CombinatorialSieve
import AnalyticNumberTheory.DivisorProblems.DivisorPowerMeans

/-! # Summing remainders with at most two roots at each prime -/

noncomputable section
open Finset Real
namespace AnalyticNumberTheory.SieveMethods

/-- The squarefree divisors counted by 2^ω(d) form a subset of all
divisors. The comparison is valid for arbitrary positive d. -/
theorem two_pow_primeFactors_card_le_divisors_card {d : ℕ} (hd : d ≠ 0) :
    (2:ℝ)^d.primeFactors.card ≤ (d.divisors.card:ℝ) := by
  rw [Nat.card_divisors hd,Nat.cast_prod,← Finset.prod_const]
  apply Finset.prod_le_prod₀ (by intros; norm_num)
  intro p hp
  have h := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hd (Nat.dvd_of_mem_primeFactors hp)
  exact_mod_cast (show 2 ≤ d.factorization p+1 by omega)

/-- The sum of the absolute sieve errors over squarefree divisors of the sifting product
up to Y is at most Y(1+log Y), whenever the local errors are bounded by 2^ω(d). -/
theorem sum_abs_two_residue_rem_le (s : SieveData) (z : ℝ) {Y : ℝ} (hY : 1 ≤ Y)
    (herr : ∀ d : ℕ, Squarefree d → |s.rem d| ≤ (2:ℝ)^d.primeFactors.card) :
    (∑ d∈(s.prodPrimes z).divisors.filter (fun d : ℕ => (d:ℝ) ≤ Y), |s.rem d|) ≤
      Y*(1+Real.log Y) := by
  let D := (s.prodPrimes z).divisors.filter (fun d : ℕ => (d:ℝ) ≤ Y)
  have hsub : D ⊆ Icc 1 ⌊Y⌋₊ := by
    intro d hd
    obtain ⟨h,hY'⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,Nat.le_floor hY'⟩
  have hfloor : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hY)
  have hcast := Nat.floor_le (by linarith : 0 ≤ Y)
  calc
    _ ≤ ∑ d∈D,(d.divisors.card:ℝ) := Finset.sum_le_sum fun d hd =>
      (herr d ((s.prodPrimes_squarefree z).squarefree_of_dvd
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1))).trans (two_pow_primeFactors_card_le_divisors_card (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1).ne')
    _ ≤ ∑ d∈Icc 1 ⌊Y⌋₊,(d.divisors.card:ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ ≤ (⌊Y⌋₊:ℝ)*(1+Real.log ⌊Y⌋₊) := by simpa using DivisorProblems.sum_card_divisors_pow_le 1 ⌊Y⌋₊
    _ ≤ _ := by
      have hpos : (0:ℝ)<⌊Y⌋₊ := by exact_mod_cast (show 0<⌊Y⌋₊ by omega)
      apply mul_le_mul hcast (show 1+Real.log ⌊Y⌋₊ ≤ 1+Real.log Y by linarith only [Real.log_le_log hpos hcast])
        (by have := Real.log_nonneg (show (1:ℝ)≤⌊Y⌋₊ by exact_mod_cast hfloor); linarith) (by linarith)

end AnalyticNumberTheory.SieveMethods
