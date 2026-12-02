import AnalyticNumberTheory.RiemannZeta.AsymptoticsAndMeans
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-! # Hurwitz zeta values at all nonpositive integers

At zero the first Bernoulli polynomial has different values at the two
endpoints of a period. Using the representative 0 < a ≤ 1 includes the
Riemann value at a = 1 with the correct sign.
-/

open Complex HurwitzZeta

namespace AnalyticNumberTheory.RiemannZeta

/-- For a positive representative a ≤ 1, the Hurwitz value at zero equals 1/2−a. -/
theorem hurwitzZeta_at_zero {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    hurwitzZeta (a : UnitAddCircle) 0 = 1/2-(a : ℂ) := by
  have H := hurwitzZeta_eq_eulerMaclaurin_second_order_of_re_gt_neg_one ha 0 (s := 0) (by norm_num) (by norm_num)
  norm_num at H
  linear_combination H

/-- The Bernoulli-polynomial formula includes the endpoint k = 0 on the fundamental interval (0,1]. -/
theorem hurwitzZeta_neg_nat_of_pos {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) (k : ℕ) :
    hurwitzZeta (a : UnitAddCircle) (-(k : ℂ)) =
      -1/((k : ℂ)+1) * ((Polynomial.bernoulli (k+1)).map (algebraMap ℚ ℂ)).eval (a : ℂ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [hurwitzZeta_at_zero ha, Polynomial.bernoulli_one]
  · exact hurwitzZeta_neg_nat hk ⟨ha.1.le, ha.2⟩

end AnalyticNumberTheory.RiemannZeta
