import AnalyticNumberTheory.AnalyticTools.CyclotomicChordProducts
import AnalyticNumberTheory.DirichletLFunctions.LegendreSpecialValues
import AnalyticNumberTheory.DirichletLFunctions.RootCharacterMean

/-! # Products of sines over quadratic residue classes

For primes 1 modulo 4 the quadratic L-value is the logarithm of the
quotient of two positive sine products, divided by √p.
-/

noncomputable section

open Finset
open AnalyticNumberTheory.AnalyticTools
open scoped Classical

namespace AnalyticNumberTheory.DirichletLFunctions

variable {p : ℕ} [Fact p.Prime]

/-- Positive representatives below p that are squares in the residue field. -/
def quadraticResidueReps (p : ℕ) : Finset ℕ :=
  (Ico 1 p).filter fun n : ℕ => IsSquare (n : ZMod p)

/-- Positive representatives below p that are nonsquares in the residue field. -/
def quadraticNonresidueReps (p : ℕ) : Finset ℕ :=
  (Ico 1 p).filter fun n : ℕ => ¬IsSquare (n : ZMod p)

/-- A Legendre-weighted sum is the difference of the sums over the two square classes. -/
theorem sum_legendre_eq_residues_sub_nonresidues (W : ℕ → ℝ) :
    ∑ n ∈ range p, (legendreSym p n : ℝ) * W n =
      (∑ n ∈ quadraticResidueReps p, W n) - ∑ n ∈ quadraticNonresidueReps p, W n := by
  have he : Ico 1 p = (range p).erase 0 := by ext n; simp; omega
  have hsum : ∑ n ∈ range p, (legendreSym p n : ℝ) * W n =
      ∑ n ∈ Ico 1 p, (legendreSym p n : ℝ) * W n := by
    rw [he, sum_erase_eq_sub (mem_range.mpr (Fact.out : p.Prime).pos)]
    simp
  rw [hsum, quadraticResidueReps, quadraticNonresidueReps, sum_filter, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n hn
  have h := mem_Ico.mp hn
  have hn0 := (ZMod.natCast_eq_zero_iff n p).not.mpr (Nat.not_dvd_of_pos_of_lt h.1 h.2)
  by_cases hsq : IsSquare (n : ZMod p)
  · simp [hsq, (legendreSym.eq_one_iff' p hn0).mpr hsq]
  · simp [hsq, (legendreSym.eq_neg_one_iff' p).mpr hsq]

/-- The two classes of nonzero representatives have equal cardinalities at an odd prime. -/
theorem card_quadraticResidueReps_eq_nonresidues (hp : p ≠ 2) :
    (quadraticResidueReps p).card = (quadraticNonresidueReps p).card := by
  have hz := quadraticChar_sum_zero (F := ZMod p) (by simpa only [ZMod.ringChar_zmod_n] using hp)
  rw [sum_residues_eq_range] at hz
  have hz' : ∑ n ∈ range p, (legendreSym p n : ℝ) = 0 := by
    exact_mod_cast (by simpa only [legendreSym, Int.cast_natCast] using hz :
      ∑ n ∈ range p, legendreSym p n = 0)
  have h := sum_legendre_eq_residues_sub_nonresidues (p := p) (fun _ => 1)
  simp only [mul_one, hz', sum_const, nsmul_eq_mul] at h
  exact_mod_cast sub_eq_zero.mp h.symm

/-- Sine product over nonsquares divided by the product over squares. -/
def legendreSineRatio (p : ℕ) : ℝ :=
  (∏ n ∈ quadraticNonresidueReps p, Real.sin (Real.pi * n / p)) /
    ∏ n ∈ quadraticResidueReps p, Real.sin (Real.pi * n / p)

private theorem residue_sin_pos {n : ℕ} (hn : n ∈ quadraticResidueReps p) :
    0 < Real.sin (Real.pi * n / p) := by
  simp only [quadraticResidueReps, mem_filter] at hn
  exact sin_pi_mul_div_pos hn.1

private theorem nonresidue_sin_pos {n : ℕ} (hn : n ∈ quadraticNonresidueReps p) :
    0 < Real.sin (Real.pi * n / p) := by
  simp only [quadraticNonresidueReps, mem_filter] at hn
  exact sin_pi_mul_div_pos hn.1

/-- This quotient is positive even before applying the L-value formula. -/
theorem legendreSineRatio_pos (p : ℕ) [Fact p.Prime] : 0 < legendreSineRatio p :=
  div_pos (prod_pos fun _ hn => nonresidue_sin_pos hn) (prod_pos fun _ hn => residue_sin_pos hn)

/-- The logarithm of the sine-product ratio equals the negative signed log-chord sum. -/
theorem log_legendreSineRatio (hp : p ≠ 2) :
    Real.log (legendreSineRatio p) =
      -(∑ n ∈ range p, (legendreSym p n : ℝ) * Real.log (2 * Real.sin (Real.pi * n / p))) := by
  rw [legendreSineRatio, Real.log_div (prod_pos fun _ hn => nonresidue_sin_pos hn).ne'
    (prod_pos fun _ hn => residue_sin_pos hn).ne', Real.log_prod (fun _ hn => (nonresidue_sin_pos hn).ne'),
    Real.log_prod (fun _ hn => (residue_sin_pos hn).ne'), sum_legendre_eq_residues_sub_nonresidues]
  have hR := sum_congr (s₁ := quadraticResidueReps p) rfl fun n hn =>
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (residue_sin_pos hn).ne'
  have hN := sum_congr (s₁ := quadraticNonresidueReps p) rfl fun n hn =>
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (nonresidue_sin_pos hn).ne'
  rw [hR, hN, sum_add_distrib, sum_add_distrib, sum_const, sum_const, card_quadraticResidueReps_eq_nonresidues hp]
  abel

/-- For p = 1 modulo 4, the real L-value is the logarithm of the sine ratio divided by √p. -/
theorem legendre_LFunction_one_eq_log_sineRatio (hp : p % 4 = 1) :
    (legendreCharacter p).LFunction 1 = ((Real.log (legendreSineRatio p) / Real.sqrt p : ℝ) : ℂ) := by
  rw [legendre_LFunction_one_of_one_mod_four hp, log_legendreSineRatio (by omega : p ≠ 2)]

/-- At such a prime the product over nonsquares is strictly larger than that over squares. -/
theorem one_lt_legendreSineRatio (hp : p % 4 = 1) : 1 < legendreSineRatio p := by
  have hχ := legendreCharacter_real_primitive (p := p) (by omega : p ≠ 2)
  have hpos := re_LFunction_one_pos_of_rootWeighted (Fact.out : p.Prime).two_le
    ((isPrimitive_prime_iff_ne_one Fact.out _).mp hχ.2) ((isReal_iff_sq_eq_one _).mp hχ.1)
  rw [legendre_LFunction_one_eq_log_sineRatio hp, Complex.ofReal_re] at hpos
  apply (Real.strictMonoOn_log.lt_iff_lt (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
    (legendreSineRatio_pos p)).mp
  rw [Real.log_one]
  exact (div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos))).mp hpos

/-- Multiplying the two products of doubled sines recovers the prime p. -/
theorem prod_quadratic_chords (p : ℕ) [Fact p.Prime] :
    (∏ n ∈ quadraticResidueReps p, 2 * Real.sin (Real.pi * n / p)) *
    (∏ n ∈ quadraticNonresidueReps p, 2 * Real.sin (Real.pi * n / p)) = (p : ℝ) := by
  rw [quadraticResidueReps, quadraticNonresidueReps, prod_filter_mul_prod_filter_not, prod_two_sin_pi_mul_div]

end AnalyticNumberTheory.DirichletLFunctions
