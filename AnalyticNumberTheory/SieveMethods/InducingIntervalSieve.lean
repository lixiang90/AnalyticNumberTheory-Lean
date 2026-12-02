import AnalyticNumberTheory.AnalyticTools.Summation.PeriodicIntervals
import AnalyticNumberTheory.DirichletLFunctions.InducingParseval
import AnalyticNumberTheory.SieveMethods.LargeSieve

/-! # An interval large sieve for the primitive inducers of a fixed modulus

The dual inequality bounds a nonnegative periodic weight by whole
periods. Row orthogonality evaluates its mass on each period. This
retains the integer ceiling in the dependence on the interval length.
-/

noncomputable section

open Finset AnalyticNumberTheory.DirichletLFunctions AnalyticNumberTheory.AnalyticTools.Summation
open scoped Classical

namespace AnalyticNumberTheory.SieveMethods

/-- For arbitrary complex coefficients on N consecutive integers the primitive inducers
satisfy a large-sieve bound with factor q(1+⌊(N−1)/q⌋). -/
theorem inducing_characters_interval_large_sieve {q : ℕ} [NeZero q] (a : ℕ → ℂ) (M N : ℕ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ Ioc M (M+N), a n * χ.primitiveCharacter n‖^2) ≤
      (q : ℝ)*((1+(N-1)/q : ℕ) : ℝ)*∑ n ∈ Ioc M (M+N), ‖a n‖^2 := by
  let k := 1+(N-1)/q
  have hD : 0 ≤ (q : ℝ)*(k : ℝ) := by positivity
  apply (duality_iff (Ioc M (M+N)) univ (fun (χ : DirichletCharacter ℂ q) (n : ℕ) =>
    χ.primitiveCharacter n) hD).mpr _ a
  intro b
  let F (x : ZMod q) := ‖∑ χ, b χ * inducingValue χ x‖^2
  have hperiod := sum_Ioc_le_full_periods F (fun _ => sq_nonneg _) M N
  calc
    _ = ∑ n ∈ Ioc M (M+N), F n := by simp only [F, inducingValue_natCast]
    _ ≤ (k : ℝ)*∑ x, F x := hperiod
    _ ≤ (k : ℝ)*((q : ℝ)*∑ χ, ‖b χ‖^2) :=
      mul_le_mul_of_nonneg_left (sum_sq_norm_inducingValue_combination_le b) (Nat.cast_nonneg _)
    _ = _ := by ring

end AnalyticNumberTheory.SieveMethods
