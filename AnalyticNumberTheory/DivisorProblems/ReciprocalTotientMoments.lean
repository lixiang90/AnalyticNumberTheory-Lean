import AnalyticNumberTheory.DivisorProblems.ReciprocalTotientConvolution
import AnalyticNumberTheory.DirichletSeries.EulerProductConvergence

/-! # Convergent moments of the reciprocal-totient divisor coefficients -/

noncomputable section

open Finset Real
open AnalyticNumberTheory.DirichletSeries

namespace AnalyticNumberTheory.DivisorProblems

/-- The normalized positive coefficients μ²(d)/(d φ(d)). -/
def reciprocalTotientCoefficient (n : ℕ) : ℝ := reciprocalTotientWeight n/n

/-- The squarefree divisor weights are nonnegative. -/
theorem reciprocalTotientWeight_nonneg (n : ℕ) : 0 ≤ reciprocalTotientWeight n := by
  rw [reciprocalTotientWeight_apply]
  split <;> positivity

/-- Dividing the squarefree weight by its index preserves nonnegativity. -/
theorem reciprocalTotientCoefficient_nonneg (n : ℕ) : 0 ≤ reciprocalTotientCoefficient n :=
  div_nonneg (reciprocalTotientWeight_nonneg _) (Nat.cast_nonneg _)

/-- The normalized coefficients factor over relatively prime indices. -/
theorem reciprocalTotientCoefficient_mul {m n : ℕ} (h : m.Coprime n) :
    reciprocalTotientCoefficient (m*n)=reciprocalTotientCoefficient m*reciprocalTotientCoefficient n := by
  rw [reciprocalTotientCoefficient,reciprocalTotientWeight_multiplicative.2 h,Nat.cast_mul]
  dsimp only [reciprocalTotientCoefficient]
  ring

/-- The absolute mass and first logarithmic moment of the normalized
coefficients are finite. -/
theorem summable_reciprocalTotientCoefficient_log :
    Summable fun n : ℕ => |reciprocalTotientCoefficient n| * (1+Real.log n) := by
  let f (n : ℕ) := reciprocalTotientWeight n/Real.sqrt n
  have hf₀ : ∀ n, 0 ≤ f n := fun n => div_nonneg (reciprocalTotientWeight_nonneg _) (Real.sqrt_nonneg _)
  have hsum : Summable fun n : ℕ => |f n| := by
    apply summable_of_local_euler_bounds (by simp [f]) (by simp [f,reciprocalTotientWeight_multiplicative.1])
      (fun {_ _} h => by simp only [f,reciprocalTotientWeight_multiplicative.2 h,Nat.cast_mul,
        Real.sqrt_mul (Nat.cast_nonneg _)]; ring)
      (fun n => 2*(n : ℝ)^(-(3/2) : ℝ)) (fun n => by positivity)
      ((Real.summable_nat_rpow.mpr (by norm_num : -(3/2 : ℝ) < -1)).mul_left 2)
    intro p hp
    have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hsupport (j : ℕ) (hj : j ∉ range 2) : |f (p^j)|=0 := by
      have h₂ : 2 ≤ j := by simpa only [mem_range,not_lt] using hj
      have hsq : ¬Squarefree (p^j) := by rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]; omega
      simp [f,reciprocalTotientWeight_apply,hsq]
    refine ⟨(hasSum_sum_of_ne_finset_zero hsupport).summable,?_⟩
    rw [tsum_eq_sum hsupport,sum_range_succ,sum_range_succ,sum_range_zero,pow_zero,pow_one,
      zero_add,abs_of_nonneg (hf₀ 1),abs_of_nonneg (hf₀ p)]
    have h₁ : f 1=1 := by simp [f,reciprocalTotientWeight_multiplicative.1]
    rw [h₁]
    apply add_le_add le_rfl
    have he : (p : ℝ)^(3/2 : ℝ)=(p : ℝ)*Real.sqrt p := by
      rw [show (3/2 : ℝ)=1+1/2 by norm_num,Real.rpow_add hp₀,Real.rpow_one,Real.sqrt_eq_rpow]
    rw [Real.rpow_neg hp₀.le,he]
    dsimp only [f]
    rw [reciprocalTotientWeight_apply,ite_eq_left hp.squarefree,Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one]
    field_simp [(show (p : ℝ)-1 ≠ 0 by linarith),(Real.sqrt_pos.mpr hp₀).ne',hp₀.ne']
    apply (div_le_iff₀ (by linarith)).2
    linarith
  apply Summable.of_nonneg_of_le _ _ (hsum.mul_left 3)
  · intro n
    by_cases hn : n=0
    · simp [hn]
    · exact mul_nonneg (abs_nonneg _) (by linarith [Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn : (1 : ℝ) ≤ n)])
  intro n
  rw [abs_of_nonneg (reciprocalTotientCoefficient_nonneg _),abs_of_nonneg (hf₀ _)]
  by_cases hn : n=0
  · simp [hn,reciprocalTotientCoefficient,f]
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have hs := Real.one_le_sqrt.mpr hn₁
  have hlog : Real.log n ≤ 2*Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]
    linarith only [Real.log_le_rpow_div hn₀.le (by norm_num : (0 : ℝ)<1/2)]
  have hbound : 1+Real.log n ≤ 3*Real.sqrt n := by linarith
  apply (mul_le_mul_of_nonneg_left hbound (reciprocalTotientCoefficient_nonneg _)).trans_eq
  dsimp only [reciprocalTotientCoefficient,f]
  field_simp [(Real.sqrt_pos.mpr hn₀).ne',hn₀.ne']
  rw [Real.sq_sqrt hn₀.le]

/-- Absolute convergence of the unweighted mass. -/
theorem summable_reciprocalTotientCoefficient : Summable reciprocalTotientCoefficient := by
  apply Summable.of_nonneg_of_le reciprocalTotientCoefficient_nonneg _ summable_reciprocalTotientCoefficient_log
  intro n
  rw [abs_of_nonneg (reciprocalTotientCoefficient_nonneg _)]
  by_cases hn : n=0
  · simp [hn]
  · apply le_mul_of_one_le_right (reciprocalTotientCoefficient_nonneg _)
    linarith only [Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn : (1 : ℝ) ≤ n)]

end AnalyticNumberTheory.DivisorProblems
