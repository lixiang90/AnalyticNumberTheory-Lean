import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.StripEquality

/-! # Rigidity in the three-lines inequality -/

noncomputable section
open Complex
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- Slope of the affine function joining the logarithms of the two boundary bounds. -/
def hadamardSlope (a b P Q : ℝ) : ℝ := (Real.log Q - Real.log P) / (b-a)

/-- Value at zero of the exponential interpolant for the bounds P and Q at a and b. -/
def hadamardScale (a b P Q : ℝ) : ℝ := Real.exp (Real.log P - hadamardSlope a b P Q * a)

/-- Write the weighted geometric mean as a constant times an exponential in x. -/
theorem hadamard_interpolation_eq_exp {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (a b x : ℝ) :
    P ^ (1 - (x-a)/(b-a)) * Q ^ ((x-a)/(b-a)) =
      hadamardScale a b P Q * Real.exp (hadamardSlope a b P Q * x) := by
  rw [Real.rpow_def_of_pos hP, Real.rpow_def_of_pos hQ, hadamardScale,
    ← Real.exp_add, ← Real.exp_add, hadamardSlope]
  congr 1
  ring

/-- Equality at a specified interior point in the three-lines inequality is equivalent
to a single exponential with slope and coefficient modulus fixed by the two bounds. -/
theorem hadamard_three_lines_eq_iff {f : ℂ → ℂ} {a b P Q : ℝ} {u : ℂ} (hab : a < b)
    (hc : ContinuousOn f (verticalStripClosed a b))
    (hd : DifferentiableOn ℂ f (verticalStripOpen a b))
    (hB : ∃ B : ℝ, ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖f z‖ ≤ B)
    (hP : 0 < P) (hQ : 0 < Q)
    (hl : ∀ t : ℝ, ‖f ((a : ℂ) + (t : ℂ) * I)‖ ≤ P)
    (hr : ∀ t : ℝ, ‖f ((b : ℂ) + (t : ℂ) * I)‖ ≤ Q)
    (hu : u ∈ verticalStripOpen a b) :
    ‖f u‖ = P ^ (1 - (u.re-a)/(b-a)) * Q ^ ((u.re-a)/(b-a)) ↔
      ∃ A : ℂ, ‖A‖ = hadamardScale a b P Q ∧
        ∀ z ∈ verticalStripClosed a b, f z = A * exp (hadamardSlope a b P Q * z) := by
  rw [hadamard_interpolation_eq_exp hP hQ]
  constructor
  · refine eq_exp_of_strip_contact hab hc hd (fun z hz => ?_) hu
    rw [← hadamard_interpolation_eq_exp hP hQ]
    exact hadamard_three_lines hab hc hd hB hl hr hz.1.le hz.2.le
  · rintro ⟨A,hA,hf⟩
    rw [hf _ (verticalStripOpen_subset_closed a b hu), norm_mul, hA, norm_exp]
    simp [mul_re]

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
