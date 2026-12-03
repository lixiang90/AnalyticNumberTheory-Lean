import AnalyticNumberTheory.PrimeDistribution.PrimePowerCutoffDistance
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The error scale for sharp explicit formulas -/

noncomputable section

namespace AnalyticNumberTheory.PrimeDistribution

/-- The common scale in the finite explicit formulas for a character of conductor
q and for a reduced class modulo q. The nearest distinct prime power controls
the sharp cutoff even at a jump. -/
def explicitFormulaErrorScale (q : ℕ) (x T : ℝ) : ℝ :=
  (x/T)*((Real.log x)^2+(Real.log ((q : ℝ)*(T+3)))^2) +
    Real.log x * min 1 (x/(T*primePowerCutoffDistance x))

/-- The scale is nonnegative for every modulus once x is at least one and T is positive. -/
theorem explicitFormulaErrorScale_nonneg (q : ℕ) {x T : ℝ} (hx : 1 ≤ x) (hT : 0 < T) :
    0 ≤ explicitFormulaErrorScale q x T := by
  have hx₀ := zero_lt_one.trans_le hx
  have hD := primePowerCutoffDistance_pos hx₀
  exact add_nonneg (by positivity) (mul_nonneg (Real.log_nonneg hx) (le_min zero_le_one (by positivity)))

/-- Increasing the modulus bounds every smaller conductor by the same error scale. -/
theorem explicitFormulaErrorScale_mono_modulus {m q : ℕ} (hm : 1 ≤ m) (hmq : m ≤ q)
    {x T : ℝ} (hx : 0 ≤ x) (hT : 2 ≤ T) :
    explicitFormulaErrorScale m x T ≤ explicitFormulaErrorScale q x T := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmq' : (m : ℝ) ≤ q := by exact_mod_cast hmq
  have hprod : 1 ≤ (m : ℝ)*(T+3) := one_le_mul_of_one_le_of_one_le hm' (by linarith)
  have hlog := Real.log_le_log (zero_lt_one.trans_le hprod)
    (mul_le_mul_of_nonneg_right hmq' (by linarith : 0 ≤ T+3))
  unfold explicitFormulaErrorScale
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (pow_le_pow_left₀ (Real.log_nonneg hprod) hlog 2)) (div_nonneg hx (by linarith))) le_rfl

/-- At an integer N at least two the cutoff-distance term is absorbed in the
reciprocal-height term uniformly in the modulus. -/
theorem explicitFormulaErrorScale_nat_le (q : ℕ) {N : ℕ} {T : ℝ} (hN : 2 ≤ N) (hT : 0 < T) :
    explicitFormulaErrorScale q N T ≤
      3*(((N : ℝ)/T)*((Real.log N)^2+(Real.log ((q : ℝ)*(T+3)))^2)) := by
  have hx : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hx₀ : (0 : ℝ) < N := by linarith
  let L := Real.log N
  let B := ((N : ℝ)/T)*(L^2+(Real.log ((q : ℝ)*(T+3)))^2)
  have hL : (1/2 : ℝ) ≤ L :=
    (by linarith [Real.log_two_gt_d9] : (1/2 : ℝ) ≤ Real.log 2).trans (Real.log_le_log zero_lt_two hx)
  have hD := one_le_primePowerCutoffDistance_nat hN
  have hdiv : (N : ℝ)/(T*primePowerCutoffDistance N) ≤ (N : ℝ)/T :=
    div_le_div_of_nonneg_left hx₀.le hT (le_mul_of_one_le_right hT.le hD)
  have hpoly : L ≤ 2*L^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 2*L-1) (by linarith : 0 ≤ L)]
  have hb : ((N : ℝ)/T)*L^2 ≤ B :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  have hsm : L * min 1 ((N : ℝ)/(T*primePowerCutoffDistance N)) ≤ 2*B := calc
    _ ≤ L*((N : ℝ)/T) := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hdiv) (by linarith)
    _ ≤ (2*L^2)*((N : ℝ)/T) := mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = 2*(((N : ℝ)/T)*L^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num)
  change B + _ ≤ 3*B
  linarith only [hsm]

end AnalyticNumberTheory.PrimeDistribution
