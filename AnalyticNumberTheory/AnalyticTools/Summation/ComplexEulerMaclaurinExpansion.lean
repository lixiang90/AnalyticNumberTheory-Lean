import AnalyticNumberTheory.AnalyticTools.Summation.ComplexEulerMaclaurin

/-! # Euler–Maclaurin summation for complex functions at any order

A derivative family D lets one substitute an explicit derivative formula
without first proving a separate identity about iterated derivatives.
The order is arbitrary, including odd orders, and the endpoints need
not be nonnegative or integral.
-/

noncomputable section
open MeasureTheory
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- The boundary correction of order j at the two endpoints. -/
def eulerMaclaurinBoundary (D : ℕ → ℝ → ℂ) (a b : ℝ) (j : ℕ) : ℂ :=
  (-1:ℂ)^j * ((bernoulliKernel j b:ℂ) * D (j-1) b - (bernoulliKernel j a:ℂ) * D (j-1) a)

/-- Euler–Maclaurin with prescribed successive derivatives D₀,…,Dₗ.
The sum ranges over all integers in (a,b], including negative integers. -/
theorem euler_maclaurin_of_derivatives {l : ℕ} (hl : 1 ≤ l) {a b : ℝ} (hab : a ≤ b)
    (D : ℕ → ℝ → ℂ)
    (hd : ∀ j < l, ∀ t ∈ Set.Icc a b, HasDerivAt (D j) (D (j+1) t) t)
    (hc : ContinuousOn (D l) (Set.Icc a b)) :
    ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, D 0 n =
      (∫ t in a..b, D 0 t) + (∑ j ∈ Finset.Icc 1 l, eulerMaclaurinBoundary D a b j) +
      (-1:ℂ)^(l+1) * ∫ t in a..b, (bernoulliKernel l t:ℂ) * D l t := by
  induction l, hl using Nat.le_induction with
  | base =>
    rw [euler_maclaurin_first_order_Ioc_int_complex hab (hd 0 zero_lt_one) hc]
    simp only [Finset.Icc_self,Finset.sum_singleton,eulerMaclaurinBoundary,bernoulliKernel_one,
      Nat.sub_self]
    ring
  | succ l hl ih =>
    have hcont : ContinuousOn (D l) (Set.Icc a b) := fun t ht =>
      (hd l (Nat.lt_succ_self _) t ht).continuousAt.continuousWithinAt
    have hprev := ih (fun j hj => hd j (Nat.lt_succ_of_lt hj)) hcont
    have hi := integral_bernoulliKernel_mul_complex hl hab (hd l (Nat.lt_succ_self _)) hc
    rw [hprev,hi,Finset.sum_Icc_succ_top (Nat.le_succ_of_le hl)]
    simp only [eulerMaclaurinBoundary,Nat.add_sub_cancel]
    rw [pow_succ _ (l+1)]
    ring

/-- The arbitrary-order formula in terms of iterated derivatives,
for real cutoffs a ≤ b and complex values. -/
theorem euler_maclaurin_higher_order_Ioc_int_complex {l : ℕ} (hl : 1 ≤ l) {a b : ℝ}
    (hab : a ≤ b) {f : ℝ → ℂ}
    (hd : ∀ j < l, ∀ t ∈ Set.Icc a b,
      HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f t) t)
    (hc : ContinuousOn (iteratedDeriv l f) (Set.Icc a b)) :
    ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, f n =
      (∫ t in a..b, f t) +
      (∑ j ∈ Finset.Icc 1 l, (-1:ℂ)^j *
        ((bernoulliKernel j b:ℂ) * iteratedDeriv (j-1) f b -
         (bernoulliKernel j a:ℂ) * iteratedDeriv (j-1) f a)) +
      (-1:ℂ)^(l+1) * ∫ t in a..b, (bernoulliKernel l t:ℂ) * iteratedDeriv l f t := by
  simpa only [iteratedDeriv_zero,eulerMaclaurinBoundary] using
    euler_maclaurin_of_derivatives hl hab (fun j => iteratedDeriv j f) hd hc

/-- An L¹ bound for the error after including all corrections through
the even order 2m. The sharp kernel bound is attained at an integer. -/
theorem norm_euler_maclaurin_even_error {m : ℕ} (hm : 0 < m) {a b : ℝ} (hab : a ≤ b)
    (D : ℕ → ℝ → ℂ)
    (hd : ∀ j < 2*m, ∀ t ∈ Set.Icc a b, HasDerivAt (D j) (D (j+1) t) t)
    (hc : ContinuousOn (D (2*m)) (Set.Icc a b)) :
    ‖(∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, D 0 n) - ((∫ t in a..b, D 0 t) +
      ∑ j ∈ Finset.Icc 1 (2*m), eulerMaclaurinBoundary D a b j)‖ ≤
      |bernoulliKernel (2*m) 0| * ∫ t in a..b, ‖D (2*m) t‖ := by
  rw [euler_maclaurin_of_derivatives (by omega : 1 ≤ 2*m) hab D hd hc,add_sub_cancel_left,
    norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  apply intervalIntegral.integral_mono_on hab
    (intervalIntegrable_bernoulliKernel_mul_complex (2*m) hab hc).norm
    ((hc.norm.intervalIntegrable_of_Icc hab).const_mul _)
  intro t _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_bernoulliKernel_even_le hm t) (norm_nonneg _)

end AnalyticNumberTheory.AnalyticTools.Summation
