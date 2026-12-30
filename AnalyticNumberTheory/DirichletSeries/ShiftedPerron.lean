import AnalyticNumberTheory.DirichletSeries.Operations
import AnalyticNumberTheory.DirichletSeries.SharpPerron

/-! # Perron inversion with an arbitrary complex shift -/

noncomputable section
open Complex Filter Finset
open scoped Topology

namespace AnalyticNumberTheory.DirichletSeries

variable {a : ℕ → ℂ} {s₀ : ℂ} {x b T : ℝ}

/-- Multiplying the coefficients by n^(-s₀) gives the terms at s₀. -/
theorem term_eq_powMul_neg (a : ℕ → ℂ) (s₀ : ℂ) : LSeries.term a s₀ = powMul (-s₀) a := by
  funext n
  by_cases hn : n = 0
  · simp [hn,powMul]
  rw [LSeries.term_of_ne_zero hn,powMul,ite_eq_right hn,cpow_neg,div_eq_mul_inv,mul_comm]

/-- A second Dirichlet weight adds its argument to the shift. -/
theorem term_shift (a : ℕ → ℂ) (s₀ s : ℂ) (n : ℕ) :
    LSeries.term (LSeries.term a s₀) s n = LSeries.term a (s₀+s) n := by
  rw [term_eq_powMul_neg a s₀,term_powMul,sub_neg_eq_add,add_comm]

/-- Exact absolute convergence criterion after a complex shift. -/
theorem LSeriesSummable_shift_iff (a : ℕ → ℂ) (s₀ s : ℂ) :
    LSeriesSummable (LSeries.term a s₀) s ↔ LSeriesSummable a (s₀+s) := by
  rw [term_eq_powMul_neg,LSeriesSummable_powMul_iff,sub_neg_eq_add,add_comm]

/-- Translation by s₀ is implemented by using the terms at s₀ as coefficients. -/
theorem LSeries_shift (a : ℕ → ℂ) (s₀ s : ℂ) :
    LSeries (LSeries.term a s₀) s = LSeries a (s₀+s) := by
  rw [term_eq_powMul_neg,LSeries_powMul,sub_neg_eq_add,add_comm]

/-- The symmetric Perron integral of A(s₀+s) x^s/s on the segment Re(s) = b. -/
def shiftedPerronIntegral (a : ℕ → ℂ) (s₀ : ℂ) (x b T : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ t in (-T)..T, LSeries a (s₀ + (b + t * I)) * (x : ℂ) ^ ((b : ℂ) + t * I) /
      ((b : ℂ) + t * I)

/-- A shifted Perron integral equals an unshifted one with reweighted coefficients. -/
theorem shiftedPerronIntegral_eq (a : ℕ → ℂ) (s₀ : ℂ) (x b T : ℝ) :
    shiftedPerronIntegral a s₀ x b T = dirichletContourIntegral (LSeries.term a s₀) x b T := by
  simp only [shiftedPerronIntegral,dirichletContourIntegral,LSeries_shift]

/-- Expansion of a finite shifted contour as a sum of the individual Perron kernels. -/
theorem shiftedPerronIntegral_eq_tsum (hx : 0 < x) (hb : 0 < b) (hT : 0 ≤ T)
    (ha : LSeriesSummable a (s₀+b)) :
    shiftedPerronIntegral a s₀ x b T =
      ∑' n : ℕ, LSeries.term a s₀ n * perronKernel (x/n) b T := by
  rw [shiftedPerronIntegral_eq,dirichletContourIntegral_eq_tsum hx hb hT
    ((LSeriesSummable_shift_iff a s₀ b).mpr ha)]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0 <;> simp [hn]

/-- For a fixed cutoff and shift the midpoint error decays at least as 1/T. -/
theorem norm_shiftedPerronIntegral_sub_midpoint_le (hx : 0 < x) (hb : 0 < b)
    (ha : LSeriesSummable a (s₀+b)) :
    ∃ C : ℝ, ∀ T : ℝ, 0 < T →
      ‖shiftedPerronIntegral a s₀ x b T - midpointPartialSum (LSeries.term a s₀) x‖ ≤ C / T := by
  simp_rw [shiftedPerronIntegral_eq]
  exact norm_dirichletContourIntegral_sub_midpointPartialSum_le hx hb
    ((LSeriesSummable_shift_iff a s₀ b).mpr ha)

/-- The shifted inversion formula holds even if the chosen vertical line
is a boundary line on which the series converges absolutely. -/
theorem tendsto_shiftedPerronIntegral (hx : 0 < x) (hb : 0 < b)
    (ha : LSeriesSummable a (s₀+b)) :
    Tendsto (shiftedPerronIntegral a s₀ x b) atTop (𝓝 (midpointPartialSum (LSeries.term a s₀) x)) := by
  rw [funext (shiftedPerronIntegral_eq a s₀ x b)]
  exact tendsto_dirichletContourIntegral_midpointPartialSum hx hb
    ((LSeriesSummable_shift_iff a s₀ b).mpr ha)

/-- At a nonintegral cutoff the inversion returns the ordinary partial sum. -/
theorem tendsto_shiftedPerronIntegral_nonintegral (hx : 0 < x) (hb : 0 < b)
    (ha : LSeriesSummable a (s₀+b)) (hne : ∀ n : ℕ, (n : ℝ) ≠ x) :
    Tendsto (shiftedPerronIntegral a s₀ x b) atTop (𝓝 (dirichletPartialSum a s₀ ⌊x⌋₊)) := by
  simpa only [midpointPartialSum,dirichletPartialSum,hne,ite_false] using
    tendsto_shiftedPerronIntegral hx hb ha

/-- An integer cutoff retains exactly one half of the last weighted term. -/
theorem midpointPartialSum_nat (a : ℕ → ℂ) {N : ℕ} (hN : 0 < N) :
    midpointPartialSum a N = (∑ n ∈ Icc 1 (N-1), a n) + (1/2 : ℂ) * a N := by
  have hI : Icc 1 N = insert N (Icc 1 (N-1)) := by
    ext n
    simp only [mem_Icc,mem_insert]
    omega
  have hn : N ∉ Icc 1 (N-1) := fun h => by have := (mem_Icc.mp h).2; omega
  rw [midpointPartialSum,Nat.floor_natCast,hI,sum_insert hn,ite_eq_left rfl,add_comm]
  congr 1
  refine sum_congr rfl fun n h => ite_eq_right ?_
  exact_mod_cast (show n ≠ N by have := (mem_Icc.mp h).2; omega)

/-- At a positive integer the shifted integral returns the average of
the left and right partial sums. -/
theorem tendsto_shiftedPerronIntegral_nat {N : ℕ} (hN : 0 < N) (hb : 0 < b)
    (ha : LSeriesSummable a (s₀+b)) :
    Tendsto (shiftedPerronIntegral a s₀ N b) atTop
      (𝓝 (dirichletPartialSum a s₀ (N-1) + (1/2 : ℂ) * LSeries.term a s₀ N)) := by
  simpa only [midpointPartialSum_nat _ hN,dirichletPartialSum] using
    tendsto_shiftedPerronIntegral (Nat.cast_pos.mpr hN) hb ha

end AnalyticNumberTheory.DirichletSeries
