import AnalyticNumberTheory.AnalyticTools.CoprimeDivisorPart
import AnalyticNumberTheory.DirichletLFunctions.PrimitiveOrthogonality

/-! # Correlation across all primitive inducers of a fixed modulus

Only conductors coprime to both arguments survive. These are exactly
the divisors of the largest part of q coprime to the product of the
arguments, so ordinary character orthogonality applies at that level.
-/

noncomputable section

open Finset AnalyticNumberTheory.AnalyticTools
open scoped Classical

namespace AnalyticNumberTheory.DirichletLFunctions

/-- Evaluating the primitive inducer of a primitive character on an integer recovers the original value. -/
theorem primitiveCharacter_int_of_isPrimitive {d : ℕ} {ψ : DirichletCharacter ℂ d}
    (hψ : ψ.IsPrimitive) (a : ℤ) : ψ.primitiveCharacter a = ψ a := by
  by_cases h : IsCoprime a (d : ℤ)
  · exact ψ.primitiveCharacter_apply_of_isCoprime h
  · rw [(ψ.apply_eq_zero_iff _).mpr h]
    apply (ψ.primitiveCharacter.apply_eq_zero_iff _).mpr
    rwa [(DirichletCharacter.isPrimitive_def ψ).mp hψ]

/-- Classifying all inducers by conductor expresses their correlation at arbitrary integers
as a divisor sum of fixed-conductor primitive correlations. -/
theorem inducing_correlation_eq_sum_divisors {q : ℕ} [NeZero q] (a b : ℤ) :
    ∑ χ : DirichletCharacter ℂ q, χ.primitiveCharacter a * star (χ.primitiveCharacter b) =
      ∑ d ∈ q.divisors, primitiveCharacterCorrelation d a b := by
  rw [sum_by_primitive_conductor, ← sum_attach q.divisors]
  apply sum_congr rfl
  intro d _
  let hd := Nat.dvd_of_mem_divisors d.property
  apply sum_congr rfl
  intro ψ hψ
  have hp := (mem_filter.mp hψ).2
  rw [DirichletCharacter.primitiveCharacter_changeLevel_apply hd, DirichletCharacter.primitiveCharacter_changeLevel_apply hd,
    primitiveCharacter_int_of_isPrimitive hp, primitiveCharacter_int_of_isPrimitive hp]

/-- The inducer correlation at m and n is φ(Q) when they agree modulo Q and zero otherwise,
where Q is the largest divisor of q coprime to mn. This includes zero and nonunit arguments. -/
theorem inducing_correlation_eq {q : ℕ} [NeZero q] (m n : ℕ) :
    let Q := coprimeDivisorPart q (m*n)
    ∑ χ : DirichletCharacter ℂ q, χ.primitiveCharacter m * star (χ.primitiveCharacter n) =
      if m ≡ n [MOD Q] then (Q.totient : ℂ) else 0 := by
  let Q := coprimeDivisorPart q (m*n)
  have hQ := Nat.pos_of_dvd_of_pos (coprimeDivisorPart_dvd q (m*n)) (NeZero.pos q)
  let : NeZero Q := ⟨hQ.ne'⟩
  have hc : m.Coprime Q ∧ n.Coprime Q := Nat.coprime_mul_iff_left.mp (coprimeDivisorPart_coprime q (m*n)).symm
  have he : (∑ d ∈ q.divisors, primitiveCharacterCorrelation d m n) = ∑ d ∈ Q.divisors, primitiveCharacterCorrelation d m n := by
    rw [divisors_coprimeDivisorPart (NeZero.ne q), sum_filter]
    apply sum_congr rfl
    intro d _
    split_ifs with h
    · rfl
    · apply primitiveCharacterCorrelation_eq_zero_of_nonunit
      rintro ⟨hm, hn⟩
      exact h (Nat.coprime_mul_iff_left.mpr ⟨Nat.isCoprime_iff_coprime.mp hm, Nat.isCoprime_iff_coprime.mp hn⟩).symm
  have horth := sum_divisors_primitiveCharacterCorrelation (q := Q)
    (Nat.isCoprime_iff_coprime.mpr hc.1) (Nat.isCoprime_iff_coprime.mpr hc.2)
  have hpair := inducing_correlation_eq_sum_divisors (q := q) (m : ℤ) (n : ℤ)
  simpa using hpair.trans (he.trans horth)

end AnalyticNumberTheory.DirichletLFunctions
