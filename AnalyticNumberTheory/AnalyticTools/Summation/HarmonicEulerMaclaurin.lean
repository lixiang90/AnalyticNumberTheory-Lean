import AnalyticNumberTheory.AnalyticTools.Summation.IntegerEulerMaclaurin

/-! # Finite differences of the harmonic expansion at all orders -/

noncomputable section
open Finset MeasureTheory
open scoped Nat
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- The k-th derivative of 1/x, given by an explicit formula. -/
def reciprocalDerivative (k : ℕ) (x : ℝ) : ℝ := (-1:ℝ)^k * k ! / x^(k+1)

/-- The family of reciprocal derivatives satisfies the successive
derivative relations away from zero. -/
theorem hasDerivAt_reciprocalDerivative (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (reciprocalDerivative k) (reciprocalDerivative (k+1) x) x := by
  have h := (hasDerivAt_pow (k+1) x).inv (pow_ne_zero _ hx)
  rw [show reciprocalDerivative k =
    fun t => ((-1:ℝ)^k * k !) * (t^(k+1))⁻¹ by funext t; rw [reciprocalDerivative,div_eq_mul_inv]]
  convert h.const_mul ((-1:ℝ)^k * k !) using 1
  rw [reciprocalDerivative,Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel]
  simp only [pow_succ,Nat.cast_add,Nat.cast_one]
  field_simp

/-- The inverse-power corrections to log x + γ through the power x^(2−2m). -/
def harmonicEulerCorrection (m : ℕ) (x : ℝ) : ℝ :=
  1/(2*x) - ∑ j ∈ Ico 1 m, bernoulliKernel (2*j) 0 * (2*j-1)! / x^(2*j)

/-- The shifted Bernoulli kernel times the derivative of order 2m. -/
def harmonicEulerDensity (m : ℕ) (t : ℝ) : ℝ :=
  (2*m)! * (bernoulliKernel (2*m) 0 - bernoulliKernel (2*m) t) / t^(2*m+1)

private theorem reciprocal_odd {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    reciprocalDerivative (2*j-1) x = -((2*j-1)!:ℝ) / x^(2*j) := by
  have hp : (-1:ℝ)^(2*j-1) = -1 := by
    rw [show 2*j-1 = 2*(j-1)+1 by omega,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul]
  rw [reciprocalDerivative,hp,Nat.sub_add_cancel (by omega : 1 ≤ 2*j),neg_one_mul]

private theorem harmonic_gap {M N : ℕ} (hm : 1 ≤ M) (hmn : M ≤ N) :
    (∑ n ∈ Ioc M N, reciprocalDerivative 0 n) = (harmonic N:ℝ) - harmonic M := by
  have he : Icc 1 N = Ioc M N ∪ Icc 1 M := by
    ext n
    simp only [mem_Icc,mem_Ioc,mem_union]
    omega
  have hd : Disjoint (Ioc M N) (Icc 1 M) :=
    disjoint_left.mpr (fun _ h k => (mem_Ioc.mp h).1.not_ge (mem_Icc.mp k).2)
  simp only [harmonic_eq_sum_Icc,he,sum_union hd,Rat.cast_add,Rat.cast_sum,Rat.cast_inv,
    Rat.cast_natCast,add_sub_cancel_right,reciprocalDerivative,pow_zero,Nat.factorial_zero,
    Nat.cast_one,one_mul,zero_add,pow_one,one_div]

/-- After subtraction of the logarithm and the explicit corrections,
the difference at two positive integer endpoints is exactly the integral
of the shifted Bernoulli remainder density. -/
theorem harmonic_euler_difference {M N m : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (hm : 1 ≤ m) :
    ((harmonic N:ℝ) - Real.log N - harmonicEulerCorrection m N) -
    ((harmonic M:ℝ) - Real.log M - harmonicEulerCorrection m M) =
    ∫ t in (M:ℝ)..N, harmonicEulerDensity m t := by
  have hM₀ : 0 < (M:ℝ) := by exact_mod_cast hM
  have hN₀ : 0 < (N:ℝ) := by exact_mod_cast hM.trans hMN
  have hd (j : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (M:ℝ) N) :=
    hasDerivAt_reciprocalDerivative j (hM₀.trans_le ht.1).ne'
  have h := euler_maclaurin_nat_remainder hMN hm reciprocalDerivative (fun j _ => hd j)
    (fun t ht => (hd (2*m) t ht).continuousAt.continuousWithinAt)
  have hzero : reciprocalDerivative 0 = fun t => t⁻¹ := by
    funext t
    simp [reciprocalDerivative]
  have hsum : (∑ j ∈ Ico 1 m, bernoulliKernel (2*j) 0 *
      (reciprocalDerivative (2*j-1) N - reciprocalDerivative (2*j-1) M)) =
      (∑ j ∈ Ico 1 m, bernoulliKernel (2*j) 0 * (2*j-1)! / (M:ℝ)^(2*j)) -
      ∑ j ∈ Ico 1 m, bernoulliKernel (2*j) 0 * (2*j-1)! / (N:ℝ)^(2*j) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    rw [reciprocal_odd (mem_Ico.mp hj).1,reciprocal_odd (mem_Ico.mp hj).1]
    ring
  have hden (t : ℝ) : (bernoulliKernel (2*m) 0 - bernoulliKernel (2*m) t) *
      reciprocalDerivative (2*m) t = harmonicEulerDensity m t := by
    rw [reciprocalDerivative,harmonicEulerDensity,pow_mul,neg_one_sq,one_pow]
    ring
  rw [harmonic_gap hM hMN,hsum,hzero,integral_inv_of_pos hM₀ hN₀,Real.log_div hN₀.ne' hM₀.ne'] at h
  simp_rw [hden] at h
  unfold harmonicEulerCorrection
  linear_combination h

end AnalyticNumberTheory.AnalyticTools.Summation
