import AnalyticNumberTheory.RiemannZeta.HurwitzBernoulliValues
import AnalyticNumberTheory.DirichletLFunctions.PeriodicApproximation

/-! # Generalized Bernoulli numbers and Dirichlet L-values

The positive representatives 1,…,q give a single finite formula for
all nonpositive integer arguments, including zero and modulus one.
-/

noncomputable section

open Finset HurwitzZeta AnalyticNumberTheory.RiemannZeta

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

/-- Generalized Bernoulli numbers using the positive residue representatives and the ordinary Bernoulli polynomials. -/
def generalizedBernoulliNumber (χ : DirichletCharacter ℂ q) (m : ℕ) : ℂ :=
  (q : ℂ)^((m : ℤ)-1) * ∑ r ∈ range q, χ (r+1 : ℕ) *
    ((Polynomial.bernoulli m).map (algebraMap ℚ ℂ)).eval (((r+1 : ℕ) : ℂ)/q)

/-- The L-value at −k for any periodic coefficient array is a finite weighted sum of Bernoulli polynomials. -/
theorem periodicLFunction_neg_nat (F : ZMod q → ℂ) (k : ℕ) :
    ZMod.LFunction F (-(k : ℂ)) = -((q : ℂ)^k)/((k : ℂ)+1) *
      ∑ r ∈ range q, F (r+1 : ℕ) * ((Polynomial.bernoulli (k+1)).map (algebraMap ℚ ℂ)).eval (((r+1 : ℕ) : ℂ)/q) := by
  rw [ZMod.LFunction, neg_neg, Complex.cpow_natCast, sum_residues_succ, mul_sum, mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hs : ((r+1 : ℕ) : ℝ)/q ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hq, (div_le_one hq).mpr (by exact_mod_cast mem_range.mp hr)⟩
  rw [ZMod.toAddCircle_natCast, hurwitzZeta_neg_nat_of_pos hs]
  push_cast
  ring

/-- L(−k,χ) = −B(k+1,χ)/(k+1) for every character and k ≥ 0. -/
theorem LFunction_neg_nat_eq_generalizedBernoulli (χ : DirichletCharacter ℂ q) (k : ℕ) :
    χ.LFunction (-(k : ℂ)) = -generalizedBernoulliNumber χ (k+1)/((k : ℂ)+1) := by
  rw [DirichletCharacter.LFunction, periodicLFunction_neg_nat, generalizedBernoulliNumber]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, zpow_natCast]
  ring

end AnalyticNumberTheory.DirichletLFunctions
