import AnalyticNumberTheory.AnalyticTools.Summation.QuadraticHarmonicMeans
import AnalyticNumberTheory.DivisorProblems.WeightedDivisorHyperbola
import AnalyticNumberTheory.DivisorProblems.ReciprocalTotientAsymptotic

/-! # Quadratic averages of inverse totients -/

noncomputable section
open Real Finset Filter
open scoped Topology
open AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.DivisorProblems

/-- The inverse-totient sum with a quadratic weight vanishing at x. -/
def quadraticReciprocalTotientSum (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, (1-(n : ℝ)/x)^2/(n.totient : ℝ)

/-- Switching the two divisors gives a harmonic Riesz mean at x/d for
each normalized squarefree coefficient. -/
theorem quadraticReciprocalTotientSum_eq_convolution {x : ℝ} (hx : 0 < x) :
    quadraticReciprocalTotientSum x = ∑' d : ℕ, reciprocalTotientCoefficient d * quadraticHarmonicSum (x/d) := by
  let F (d m : ℕ) := reciprocalTotientCoefficient d * ((1-(d*m : ℕ)/x)^2/(m : ℝ))
  have hterm (n : ℕ) (hn : n ∈ Icc 1 ⌊x⌋₊) :
      (1-(n : ℝ)/x)^2/(n.totient : ℝ) = ∑ p ∈ n.divisorsAntidiagonal, F p.1 p.2 := by
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (mem_Icc.mp hn).1
    calc
      _ = (∑ d ∈ n.divisors, reciprocalTotientWeight d) * ((1-(n : ℝ)/x)^2/n) := by
        rw [sum_reciprocalTotientWeight_divisors]; field_simp
      _ = ∑ p ∈ n.divisorsAntidiagonal, reciprocalTotientWeight p.1 * ((1-(n : ℝ)/x)^2/n) := by
        rw [← sum_mul, Nat.sum_divisorsAntidiagonal (fun d _ => reciprocalTotientWeight d)]
      _ = _ := by
        apply sum_congr rfl
        intro p h
        rw [← (Nat.mem_divisorsAntidiagonal.mp h).1]
        dsimp only [F, reciprocalTotientCoefficient]
        push_cast
        ring
  rw [quadraticReciprocalTotientSum, sum_congr rfl hterm, sum_divisor_pairs_eq_sum_hyperbola]
  rw [tsum_eq_sum (s := Icc 1 ⌊x⌋₊)]
  · apply sum_congr rfl
    intro d hd
    rw [quadraticHarmonicSum, Nat.floor_div_natCast, mul_sum]
    apply sum_congr rfl
    intro m _
    dsimp only [F]
    push_cast
    rw [div_div_eq_mul_div]
    ring
  · intro d hd
    by_cases h₀ : d = 0
    · simp [h₀, reciprocalTotientCoefficient]
    have hl : ⌊x⌋₊ < d := by simp only [mem_Icc, not_and_or, not_le] at hd; omega
    simp [quadraticHarmonicSum, Nat.floor_div_natCast, Nat.div_eq_of_lt hl]

/-- Quadratic smoothing of 1/φ(n) changes its constant term by −3A/2,
where A is the mass of the normalized divisor coefficients. -/
theorem tendsto_quadraticReciprocalTotientSum_centered :
    Tendsto (fun x : ℝ => quadraticReciprocalTotientSum x - reciprocalTotientMass * log x)
      atTop (𝓝 (reciprocalTotientConstant - 3*reciprocalTotientMass/2)) := by
  let E (x : ℝ) (d : ℕ) := reciprocalTotientCoefficient d *
    (quadraticHarmonicSum (x/d) - (harmonic ⌊x/(d : ℝ)⌋₊ : ℝ))
  have hlim (d : ℕ) : Tendsto (fun x => E x d) atTop (𝓝 (reciprocalTotientCoefficient d*(-3/2))) := by
    by_cases h₀ : d = 0
    · simp [h₀, E, reciprocalTotientCoefficient]
    have hp : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h₀)
    exact ((tendsto_quadraticHarmonicSum_sub_harmonic.comp (tendsto_id.atTop_div_const hp)).const_mul _)
  have hb : ∀ᶠ x in atTop, ∀ d : ℕ, ‖E x d‖ ≤ reciprocalTotientCoefficient d * 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx d
    by_cases h₀ : d = 0
    · simp [h₀, E, reciprocalTotientCoefficient]
    dsimp only [E]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (reciprocalTotientCoefficient_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_quadraticHarmonicSum_sub_harmonic
      (div_pos hx (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h₀)))) (reciprocalTotientCoefficient_nonneg d)
  have h := tendsto_tsum_of_dominated_convergence (summable_reciprocalTotientCoefficient.mul_right 2) hlim hb
  rw [tsum_mul_right] at h
  have H := tendsto_sum_inv_totient_centered.add h
  rw [show reciprocalTotientConstant + (∑' d, reciprocalTotientCoefficient d)*(-3/2) =
      reciprocalTotientConstant - 3*reciprocalTotientMass/2 by unfold reciprocalTotientMass; ring] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hs (u : ℝ → ℝ) (hu : ∀ y : ℝ, y < 1 → u y = 0) :
      Summable fun d : ℕ => reciprocalTotientCoefficient d * u (x/d) := by
    apply (hasSum_sum_of_ne_finset_zero (s := Icc 1 ⌊x⌋₊) (L := .unconditional ℕ) ?_).summable
    intro d hd
    by_cases h₀ : d = 0
    · simp [h₀, reciprocalTotientCoefficient]
    have hdx : x < (d : ℝ) := (Nat.floor_lt hx.le).1 (by simp only [mem_Icc, not_and_or, not_le] at hd; omega)
    rw [hu _ ((div_lt_one (hx.trans hdx)).2 hdx), mul_zero]
  have h₁ := hs quadraticHarmonicSum (fun y hy => by simp [quadraticHarmonicSum, Nat.floor_eq_zero.mpr hy])
  have h₂ := hs (fun y => (harmonic ⌊y⌋₊ : ℝ)) (fun y hy => by simp [Nat.floor_eq_zero.mpr hy])
  dsimp only [E]
  simp_rw [mul_sub]
  rw [h₁.tsum_sub h₂, sum_inv_totient_eq_harmonic_convolution, quadraticReciprocalTotientSum_eq_convolution hx]
  simp_rw [Nat.floor_div_natCast]
  change _ - _ + (_ - (∑' d : ℕ, (reciprocalTotientWeight d/d)*(harmonic (⌊x⌋₊/d) : ℝ))) = _
  ring

/-- The additive constant in the quadratically smoothed sum is strictly
negative. The unit coefficient guarantees A > 0. -/
theorem quadraticReciprocalTotient_constant_neg :
    reciprocalTotientConstant - 3*reciprocalTotientMass/2 < 0 := by
  rw [reciprocalTotientConstant_eq_mass_sub_moment]
  have hm : 0 ≤ ∑' d : ℕ, reciprocalTotientCoefficient d * log d := by
    apply tsum_nonneg
    intro d
    apply mul_nonneg (reciprocalTotientCoefficient_nonneg _)
    by_cases h : d = 0
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero h)
  have hA := zero_lt_one.trans_le one_le_reciprocalTotientMass
  nlinarith only [hm, hA, mul_lt_mul_of_pos_left Real.eulerMascheroniConstant_lt_two_thirds hA]

end AnalyticNumberTheory.DivisorProblems
