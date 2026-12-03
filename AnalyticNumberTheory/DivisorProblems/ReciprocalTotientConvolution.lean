import AnalyticNumberTheory.DirichletSeries.Operations
import AnalyticNumberTheory.DirichletSeries.DivisorConvolutionMeans

/-! # The squarefree divisor expansion of the reciprocal totient -/

noncomputable section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open AnalyticNumberTheory.DirichletSeries

namespace AnalyticNumberTheory.DivisorProblems

/-- The divisor coefficient μ²(d)/φ(d), vanishing off the squarefree integers. -/
def reciprocalTotientWeight : ArithmeticFunction ℝ :=
  ((μ : ArithmeticFunction ℝ).ppow 2).pdiv (totientAF : ArithmeticFunction ℝ)

/-- The divisor coefficient is multiplicative. -/
theorem reciprocalTotientWeight_multiplicative : reciprocalTotientWeight.IsMultiplicative :=
  isMultiplicative_moebius.intCast.ppow.pdiv isMultiplicative_totientAF.natCast

/-- On the squarefree support the coefficient is exactly the reciprocal totient. -/
theorem reciprocalTotientWeight_apply (n : ℕ) :
    reciprocalTotientWeight n = if Squarefree n then (n.totient : ℝ)⁻¹ else 0 := by
  simp only [reciprocalTotientWeight,pdiv_apply,ppow_apply (by decide : 0 < 2),
    intCoe_apply,natCoe_apply,totientAF_apply,←Int.cast_pow]
  split_ifs with hs
  · rw [moebius_sq_eq_one_of_squarefree hs,Int.cast_one,one_div]
  · simp [moebius_eq_zero_of_not_squarefree hs]

/-- Summing the squarefree coefficient over the divisors recovers n/φ(n). -/
theorem sum_reciprocalTotientWeight_divisors (n : ℕ) :
    (∑ d ∈ n.divisors, reciprocalTotientWeight d) = (n : ℝ)/n.totient := by
  let F := (ArithmeticFunction.id : ArithmeticFunction ℝ).pdiv (totientAF : ArithmeticFunction ℝ)
  have hF : F.IsMultiplicative := isMultiplicative_id.natCast.pdiv isMultiplicative_totientAF.natCast
  have hW := reciprocalTotientWeight_multiplicative
  have hprod : reciprocalTotientWeight*(ζ : ArithmeticFunction ℝ) = F := by
    apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ (hW.mul isMultiplicative_zeta.natCast) _ hF).mpr
    intro p k hp
    cases k with
    | zero => simp only [pow_zero,(hW.mul isMultiplicative_zeta.natCast).1,hF.1]
    | succ k =>
      have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      have hlocal (j : ℕ) : (∑ i ∈ range (j+2), reciprocalTotientWeight (p^i)) =
          1+((p : ℝ)-1)⁻¹ := by
        induction j with
        | zero =>
          simp only [zero_add,sum_range_succ,sum_range_zero,pow_zero,pow_one,
            reciprocalTotientWeight_apply,ite_eq_left hp.squarefree,Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one]
          simp
        | succ j ih =>
          rw [sum_range_succ,ih,reciprocalTotientWeight_apply,ite_eq_right,add_zero]
          rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
          omega
      rw [coe_mul_zeta_apply,Nat.sum_divisors_prime_pow hp,hlocal]
      change _ = ((p^(k+1) : ℕ) : ℝ)/(p^(k+1)).totient
      rw [Nat.totient_prime_pow_succ hp,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hp.one_le,Nat.cast_one,Nat.cast_pow,pow_succ]
      field_simp [(sub_pos.mpr hp₁).ne',hp₀.ne']
      ring
  have he := congrArg (fun f : ArithmeticFunction ℝ => f n) hprod
  simpa only [coe_mul_zeta_apply,F,pdiv_apply,natCoe_apply,totientAF_apply,id_apply] using he

/-- The partial sum of 1/φ(n) is a harmonic sum over complementary factors.
The same coefficients govern its leading logarithm and constant term. -/
theorem sum_inv_totient_eq_harmonic_convolution (N : ℕ) :
    (∑ n ∈ Icc 1 N, (n.totient : ℝ)⁻¹) =
      ∑' d : ℕ, (reciprocalTotientWeight d/d)*(harmonic (N/d) : ℝ) := by
  rw [←sum_divisor_sum_div_eq_tsum_harmonic]
  refine sum_congr rfl fun n hn => ?_
  rw [sum_reciprocalTotientWeight_divisors]
  have hn₀ : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (mem_Icc.mp hn).1).ne'
  field_simp

end AnalyticNumberTheory.DivisorProblems
