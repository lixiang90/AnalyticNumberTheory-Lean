import AnalyticNumberTheory.AnalyticTools.Summation.EulerMaclaurin

/-! # Periodic Bernoulli functions as successive primitives of mean zero -/

noncomputable section
open MeasureTheory
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- Each normalized kernel of positive order integrates to the difference
of values of the next kernel. The endpoints may be in either order. -/
theorem integral_bernoulliKernel {j : ℕ} (hj : 1 ≤ j) (a b : ℝ) :
    (∫ t in a..b, bernoulliKernel j t) =
      bernoulliKernel (j+1) b - bernoulliKernel (j+1) a := by
  have h {u v : ℝ} (huv : u ≤ v) : (∫ t in u..v, bernoulliKernel j t) =
      bernoulliKernel (j+1) v - bernoulliKernel (j+1) u := by
    simpa using integral_bernoulliKernel_mul_eq_sub hj huv
      (g := fun _ => 1) (g' := fun _ => 0) (fun t _ => hasDerivAt_const t _) continuousOn_const
  rcases le_total a b with hab | hba
  · exact h hab
  · rw [intervalIntegral.integral_symm, h hba, neg_sub]

/-- Every positive-order kernel has integral zero on every interval of length one. -/
theorem integral_bernoulliKernel_period {j : ℕ} (hj : 1 ≤ j) (a : ℝ) :
    (∫ t in a..a+1, bernoulliKernel j t) = 0 := by
  rw [integral_bernoulliKernel hj, bernoulliKernel_periodic (j+1) a, sub_self]

/-- The primitive vanishing at zero, normalized by subtracting its mean on [0,1]. -/
def meanZeroPrimitive (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ t in (0:ℝ)..x, f t) - ∫ y in (0:ℝ)..1, ∫ t in (0:ℝ)..y, f t

/-- A continuous primitive of mean zero is determined by its increments. -/
theorem eq_meanZeroPrimitive_of_integral {f g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1))
    (hmean : (∫ y in (0:ℝ)..1, g y) = 0)
    (hdiff : ∀ x, (∫ t in (0:ℝ)..x, f t) = g x - g 0) :
    g = meanZeroPrimitive f := by
  funext x
  unfold meanZeroPrimitive
  simp_rw [hdiff]
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable_of_Icc zero_le_one)
    intervalIntegrable_const, hmean, intervalIntegral.integral_const]
  simp

/-- Starting at the sawtooth, each successive Bernoulli kernel is obtained
by taking the primitive with zero average. -/
theorem bernoulliKernel_succ_eq_meanZeroPrimitive {j : ℕ} (hj : 1 ≤ j) :
    bernoulliKernel (j+1) = meanZeroPrimitive (bernoulliKernel j) := by
  apply eq_meanZeroPrimitive_of_integral (continuous_bernoulliKernel (by omega)).continuousOn
  · simpa using integral_bernoulliKernel_period (j := j+1) (by omega) 0
  · exact integral_bernoulliKernel hj 0

/-- The sawtooth and successive integrations with zero mean characterize
all the positive-order periodic Bernoulli functions. -/
theorem bernoulliKernel_unique {B : ℕ → ℝ → ℝ} (h₁ : B 1 = sawtooth)
    (hmean : ∀ j, 1 ≤ j → (∫ t in (0:ℝ)..1, B (j+1) t) = 0)
    (hdiff : ∀ j, 1 ≤ j → ∀ x, (∫ t in (0:ℝ)..x, B j t) = B (j+1) x - B (j+1) 0)
    {k : ℕ} (hk : 1 ≤ k) : B k = bernoulliKernel k := by
  induction k, hk using Nat.le_induction with
  | base => exact h₁.trans (funext bernoulliKernel_one).symm
  | succ j hj ih =>
    have hcont : Continuous (B (j+1)) := by
      have he : B (j+1) = fun x =>
          bernoulliKernel (j+1) x - bernoulliKernel (j+1) 0 + B (j+1) 0 := by
        funext x
        rw [← integral_bernoulliKernel hj, ← ih, hdiff j hj, sub_add_cancel]
      rw [he]
      exact ((continuous_bernoulliKernel (by omega)).sub continuous_const).add continuous_const
    rw [eq_meanZeroPrimitive_of_integral hcont.continuousOn (hmean j hj) (hdiff j hj),
      ih, bernoulliKernel_succ_eq_meanZeroPrimitive hj]

end AnalyticNumberTheory.AnalyticTools.Summation
