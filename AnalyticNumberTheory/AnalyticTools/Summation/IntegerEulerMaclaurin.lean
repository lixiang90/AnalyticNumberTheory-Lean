import AnalyticNumberTheory.AnalyticTools.Summation.ComplexEulerMaclaurinExpansion

/-! # Integer endpoints and the shifted Bernoulli remainder -/

noncomputable section
open MeasureTheory Finset
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- The normalized periodic Bernoulli function at any integer takes
its value at zero. -/
theorem bernoulliKernel_intCast_eq_zero_arg (k : ℕ) (n : ℤ) :
    bernoulliKernel k n = bernoulliKernel k 0 := by
  simpa using (bernoulliKernel_intCast k n).trans (bernoulliKernel_intCast k 0).symm

/-- At an integer, every odd Bernoulli kernel of order greater than
one vanishes. The first kernel instead has value −1/2. -/
theorem bernoulliKernel_odd_intCast {m : ℕ} (hm : 0 < m) (n : ℤ) :
    bernoulliKernel (2*m+1) n = 0 := by
  rw [bernoulliKernel_intCast,bernoulli_eq_zero_of_odd ⟨m,by omega⟩ (by omega)]
  simp

/-- The j-th even correction uses the derivative of order 2j−1. -/
def eulerMaclaurinEvenTerm (D : ℕ → ℝ → ℂ) (M N : ℤ) (j : ℕ) : ℂ :=
  (bernoulliKernel (2*j) 0:ℂ) * (D (2*j-1) N - D (2*j-1) M)

private theorem boundary_even (D : ℕ → ℝ → ℂ) (M N : ℤ) (j : ℕ) :
    eulerMaclaurinBoundary D M N (2*j) = eulerMaclaurinEvenTerm D M N j := by
  rw [eulerMaclaurinBoundary,eulerMaclaurinEvenTerm,pow_mul,neg_one_sq,one_pow,one_mul,
    bernoulliKernel_intCast_eq_zero_arg _ N,bernoulliKernel_intCast_eq_zero_arg _ M,mul_sub]

/-- At integer endpoints the entire boundary sum consists of the
half-endpoint difference and corrections of even order. -/
theorem sum_eulerMaclaurinBoundary_even (D : ℕ → ℝ → ℂ) (M N : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    (∑ j ∈ Icc 1 (2*m), eulerMaclaurinBoundary D M N j) =
      (D 0 N - D 0 M)/2 + ∑ j ∈ Icc 1 m, eulerMaclaurinEvenTerm D M N j := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h₁ : eulerMaclaurinBoundary D M N 1 = (D 0 N - D 0 M)/2 := by
      simp only [eulerMaclaurinBoundary,bernoulliKernel_one,sawtooth_intCast,Nat.sub_self]
      push_cast
      ring
    rw [show 2*1 = 1+1 by rfl,sum_Icc_succ_top (by decide),Icc_self,sum_singleton,h₁]
    rw [sum_singleton]
    exact congrArg ((D 0 N - D 0 M)/2 + ·) (boundary_even D M N 1)
  | succ m hm ih =>
    have ho : eulerMaclaurinBoundary D M N (2*m+1) = 0 := by
      simp [eulerMaclaurinBoundary,bernoulliKernel_odd_intCast hm]
    rw [show 2*m.succ = 2*m+1+1 by omega,sum_Icc_succ_top (by omega),
      sum_Icc_succ_top (by omega : 1 ≤ 2*m+1),ho,add_zero,ih,
      sum_Icc_succ_top (by omega : 1 ≤ m+1),← add_assoc,show 2*m+1+1 = 2*(m+1) by omega,
      boundary_even]

/-- Euler–Maclaurin on (M,N], with the last boundary correction
absorbed into the kernel B₂ₘ(0)/(2m)! − B₂ₘ({t})/(2m)!. -/
theorem euler_maclaurin_integer_remainder {M N : ℤ} (hMN : M ≤ N)
    {m : ℕ} (hm : 1 ≤ m) (D : ℕ → ℝ → ℂ)
    (hd : ∀ j < 2*m, ∀ t ∈ Set.Icc (M:ℝ) N, HasDerivAt (D j) (D (j+1) t) t)
    (hc : ContinuousOn (D (2*m)) (Set.Icc (M:ℝ) N)) :
    (∑ n ∈ Ioc M N, D 0 n) = (∫ t in (M:ℝ)..N, D 0 t) + (D 0 N - D 0 M)/2 +
      (∑ j ∈ Ico 1 m, eulerMaclaurinEvenTerm D M N j) +
      ∫ t in (M:ℝ)..N, ((bernoulliKernel (2*m) 0 - bernoulliKernel (2*m) t:ℝ):ℂ) *
        D (2*m) t := by
  have hab : (M:ℝ) ≤ N := by exact_mod_cast hMN
  have h := euler_maclaurin_of_derivatives (by omega : 1 ≤ 2*m) hab D hd hc
  have hset : Icc 1 m = insert m (Ico 1 m) := by
    ext j
    simp only [mem_Icc,mem_insert,mem_Ico]
    omega
  rw [Int.floor_intCast,Int.floor_intCast,sum_eulerMaclaurinBoundary_even D M N hm,
    hset,sum_insert (by simp),pow_succ,pow_mul,neg_one_sq,one_pow] at h
  have hcont : IntervalIntegrable (D (2*m)) volume (M:ℝ) N := hc.intervalIntegrable_of_Icc hab
  have hInt : (∫ t in (M:ℝ)..N, D (2*m) t) = D (2*m-1) N - D (2*m-1) M := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hcont
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ 2*m)] using hd (2*m-1) (by omega) t ht
  simp only [Complex.ofReal_sub,sub_mul]
  rw [intervalIntegral.integral_sub (hcont.const_mul _)
    (intervalIntegrable_bernoulliKernel_mul_complex _ hab hc),intervalIntegral.integral_const_mul,
    hInt,h,eulerMaclaurinEvenTerm]
  ring

/-- Real specialization of the integer remainder formula, indexed by
natural numbers. The sum of corrections is empty for m = 1. -/
theorem euler_maclaurin_nat_remainder {M N : ℕ} (hMN : M ≤ N)
    {m : ℕ} (hm : 1 ≤ m) (D : ℕ → ℝ → ℝ)
    (hd : ∀ j < 2*m, ∀ t ∈ Set.Icc (M:ℝ) N, HasDerivAt (D j) (D (j+1) t) t)
    (hc : ContinuousOn (D (2*m)) (Set.Icc (M:ℝ) N)) :
    (∑ n ∈ Ioc M N, D 0 n) = (∫ t in (M:ℝ)..N, D 0 t) + (D 0 N - D 0 M)/2 +
      (∑ j ∈ Ico 1 m, bernoulliKernel (2*j) 0 * (D (2*j-1) N - D (2*j-1) M)) +
      ∫ t in (M:ℝ)..N, (bernoulliKernel (2*m) 0 - bernoulliKernel (2*m) t) *
        D (2*m) t := by
  let G := fun j t => (D j t:ℂ)
  have h := euler_maclaurin_integer_remainder (Int.ofNat_le.mpr hMN) hm G (by
      simp only [Int.cast_natCast]
      exact fun j hj t ht => (hd j hj t ht).ofReal_comp)
    (by simp only [Int.cast_natCast]
        exact Complex.continuous_ofReal.comp_continuousOn hc)
  have hs := sum_Ioc_natFloor_eq_intFloor (Nat.cast_nonneg M) (Nat.cast_nonneg N) (G 0)
  rw [Int.floor_natCast,Int.floor_natCast,Nat.floor_natCast,Nat.floor_natCast] at hs
  rw [← hs] at h
  apply Complex.ofReal_injective
  simpa only [eulerMaclaurinEvenTerm,G,Int.cast_natCast,Complex.ofReal_add,Complex.ofReal_div,
    Complex.ofReal_sub,Complex.ofReal_ofNat,Complex.ofReal_sum,Complex.ofReal_mul,
    ← intervalIntegral.integral_ofReal] using h

end AnalyticNumberTheory.AnalyticTools.Summation
