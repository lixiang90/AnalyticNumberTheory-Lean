import AnalyticNumberTheory.DivisorProblems.WeightedDivisorHyperbola
import AnalyticNumberTheory.DivisorProblems.ReciprocalTotientAsymptotic

/-! # Weighted reciprocal-totient sums as dilations of harmonic sums -/

noncomputable section
open Real Finset

namespace AnalyticNumberTheory.DivisorProblems

/-- For any real weight on the unit interval, switching complementary divisors
turns the weighted reciprocal-totient sum into a convolution of harmonic sums. -/
theorem sum_weighted_inv_totient_eq_dilates (w : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, w ((n : ℝ)/x)/(n.totient : ℝ)) =
      ∑' d : ℕ, reciprocalTotientCoefficient d * ∑ m ∈ Icc 1 ⌊x/(d : ℝ)⌋₊, w ((m : ℝ)/(x/d))/m := by
  let F (d m : ℕ) := reciprocalTotientCoefficient d * (w (((d*m : ℕ) : ℝ)/x)/(m : ℝ))
  have hterm (n : ℕ) (hn : n ∈ Icc 1 ⌊x⌋₊) :
      w ((n : ℝ)/x)/(n.totient : ℝ) = ∑ p ∈ n.divisorsAntidiagonal, F p.1 p.2 := by
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (mem_Icc.mp hn).1
    calc
      _ = (∑ d ∈ n.divisors, reciprocalTotientWeight d) * (w ((n : ℝ)/x)/n) := by
        rw [sum_reciprocalTotientWeight_divisors]; field_simp
      _ = ∑ p ∈ n.divisorsAntidiagonal, reciprocalTotientWeight p.1 * (w ((n : ℝ)/x)/n) := by
        rw [← sum_mul, Nat.sum_divisorsAntidiagonal (fun d _ => reciprocalTotientWeight d)]
      _ = _ := by
        apply sum_congr rfl
        intro p h
        rw [← (Nat.mem_divisorsAntidiagonal.mp h).1]
        dsimp only [F, reciprocalTotientCoefficient]
        push_cast
        ring
  rw [sum_congr rfl hterm, sum_divisor_pairs_eq_sum_hyperbola, tsum_eq_sum (s := Icc 1 ⌊x⌋₊)]
  · apply sum_congr rfl
    intro d hd
    rw [Nat.floor_div_natCast, mul_sum]
    apply sum_congr rfl
    intro m _
    dsimp only [F]
    rw [Nat.cast_mul, div_div_eq_mul_div, mul_comm (m : ℝ) (d : ℝ)]
  · intro d hd
    by_cases h : d = 0
    · simp [h, reciprocalTotientCoefficient]
    have hl : ⌊x⌋₊ < d := by simp only [mem_Icc, not_and_or, not_le] at hd; omega
    simp [Nat.floor_div_natCast, Nat.div_eq_of_lt hl]

/-- Centering a harmonic kernel by log y+c before dilation subtracts the
inverse-totient logarithm and the constant B+A(c−γ) from its weighted mean. -/
theorem hasSum_centered_reciprocalTotient_dilates (P : ℝ → ℝ) (c : ℝ)
    (hP : ∀ y < 1, P y = 0) {x : ℝ} (hx : 0 < x) :
    HasSum (fun d : ℕ => reciprocalTotientWeight d *
      ((x/d)*(P (x/d)-log (x/d)-c)))
      (x*((∑' d : ℕ, reciprocalTotientCoefficient d * P (x/d))-reciprocalTotientMass*log x -
        (reciprocalTotientConstant + reciprocalTotientMass*(c-eulerMascheroniConstant)))) := by
  let g := reciprocalTotientCoefficient
  have hs : Summable (fun d : ℕ => g d * P (x/d)) := by
    apply (hasSum_sum_of_ne_finset_zero (s := Icc 1 ⌊x⌋₊) (L := .unconditional ℕ) ?_).summable
    intro d hd
    by_cases h : d = 0
    · simp [g, h, reciprocalTotientCoefficient]
    have hl : ⌊x⌋₊ < d := by simp only [mem_Icc, not_and_or, not_le] at hd; omega
    rw [hP _ ((div_lt_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).2 ((Nat.floor_lt hx.le).1 hl)), mul_zero]
  have hxsum : Summable (fun d : ℕ => g d * log x) := summable_reciprocalTotientCoefficient.mul_right _
  have hlog : Summable (fun d : ℕ => g d*(c-log d)) := by
    simp_rw [mul_sub]
    exact (summable_reciprocalTotientCoefficient.mul_right c).sub summable_reciprocalTotientCoefficient_mul_log
  have hc : (∑' d : ℕ, g d*(c-log d)) = reciprocalTotientConstant + reciprocalTotientMass*(c-eulerMascheroniConstant) := by
    simp_rw [mul_sub]
    rw [(summable_reciprocalTotientCoefficient.mul_right c).tsum_sub summable_reciprocalTotientCoefficient_mul_log,
      tsum_mul_right, reciprocalTotientConstant_eq_mass_sub_moment]
    change reciprocalTotientMass * c - _ = _
    ring
  have H := ((hs.hasSum.sub hxsum.hasSum).sub hlog.hasSum).mul_left x
  rw [tsum_mul_right, hc] at H
  apply H.congr_fun
  intro d
  by_cases h : d = 0
  · simp [h, g, reciprocalTotientCoefficient]
  rw [Real.log_div hx.ne' (Nat.cast_ne_zero.mpr h)]
  dsimp only [g, reciprocalTotientCoefficient]
  ring

end AnalyticNumberTheory.DivisorProblems
