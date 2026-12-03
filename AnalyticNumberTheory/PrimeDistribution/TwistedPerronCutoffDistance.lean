import AnalyticNumberTheory.DirichletSeries.PerronCutoffDistance
import AnalyticNumberTheory.DirichletSeries.PerronCutoffLine
import AnalyticNumberTheory.PrimeDistribution.TwistedMidpointPerron

/-! # A uniform finite-height Perron estimate for all twisted von Mangoldt sums -/

noncomputable section

open Finset
open scoped ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.DirichletSeries

namespace AnalyticNumberTheory.PrimeDistribution

/-- Uniform sharp Perron inversion on the logarithmic abscissa. The distance parameter
only concerns distinct prime powers within one of the cutoff. The constant is independent
of the character, its level, the height, and whether the cutoff is an integer. -/
theorem norm_twisted_perron_sub_midpoint_le_of_primePower_gap {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x T d : ℝ} (hx : 2 ≤ x) (hT : 0 < T) (hd : 0 < d)
    (hgap : ∀ n : ℕ, IsPrimePow n → (n : ℝ) ≠ x → |x - (n : ℝ)| < 1 → d ≤ |x - (n : ℝ)|) :
    ‖dirichletContourIntegral (fun n : ℕ => χ n * (Λ n : ℂ)) x (perronCutoffAbscissa x) T -
      midpointPsiChar x χ‖ ≤ 600 * (x * (Real.log x)^2 / T +
        Real.log x * min 1 (x / (T*d))) := by
  let L := Real.log x
  let c := perronCutoffAbscissa x
  let w := min 1 (x / (T*d))
  have hx₀ : 0 < x := by linarith
  have hx₁ : 1 < x := by linarith
  have htwo : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hL : (1/2 : ℝ) ≤ L := htwo.trans (Real.log_le_log zero_lt_two hx)
  have hL₀ : 0 < L := by linarith
  obtain ⟨hc, hc'⟩ := perronCutoffAbscissa_bounds hx
  have hc₀ : 0 < c := zero_lt_one.trans hc
  have hw : 0 ≤ w := le_min zero_le_one (by positivity)
  have hA (n : ℕ) (hn : n ∈ Icc 1 ⌊2*x⌋₊) : ‖χ n * (Λ n : ℂ)‖ ≤ 2*L := by
    have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (mem_Icc.mp hn).1
    have hn₂ : (n : ℝ) ≤ 2*x := (Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp hn).2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc
      _ ≤ Λ n := mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
      _ ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log (2*x) := Real.log_le_log hn₀ hn₂
      _ ≤ 2*L := by rw [Real.log_mul two_ne_zero hx₀.ne']; linarith [Real.log_le_log zero_lt_two hx]
  have H := perron_midpoint_error_le_of_gap hx hc₀ hT hd (by positivity : 0 ≤ 2*L)
    (LSeriesSummable_twist_vonMangoldt χ hc) hA (by
      intro n _ hn he hnear
      apply hgap n _ he hnear
      by_contra hnp
      exact hn (by simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp]))
  have hpow : (2 : ℝ)^c ≤ 8 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two hc').trans ?_
    norm_num
  have hxp : x^c ≤ 3*x := by
    rw [show x^c = x*Real.exp 1 from rpow_perronCutoffAbscissa hx₁, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num)) hx₀.le
  have hden : T ≤ Real.pi*T*Real.log 2 := by
    have hπ : 1 ≤ Real.pi * Real.log 2 := by
      linarith [mul_le_mul Real.pi_gt_three.le htwo (by norm_num : (0 : ℝ) ≤ 1/2) Real.pi_pos.le]
    linarith [mul_le_mul_of_nonneg_right hπ hT.le, mul_right_comm Real.pi T (Real.log 2)]
  have hinv : 4/(c-1)^2 = 4*L^2 := by
    rw [div_eq_mul_inv, ← inv_pow, show (c-1)⁻¹ = L from inv_perronCutoffAbscissa_sub_one x]
  have htail : x^c / (Real.pi*T*Real.log 2) * (∑' n : ℕ, ‖LSeries.term
      (fun n : ℕ => χ n * (Λ n : ℂ)) (c : ℂ) n‖) ≤ 12*(x*L^2/T) := by
    have hline : x^c / (Real.pi*T*Real.log 2) ≤ 3*x/T :=
      (div_le_div_of_nonneg_right hxp (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) hT hden)
    have hmass := (tsum_norm_LSeries_term_twist_le χ hc).trans_eq hinv
    exact (mul_le_mul hline hmass (tsum_nonneg fun _ => norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hfar : (2*L*(3*(2 : ℝ)^c)*(x/T))*(12*L) ≤ 576*(x*L^2/T) := by
    calc
      _ ≤ (2*L*(3*8)*(x/T))*(12*L) := by gcongr
      _ = _ := by ring
  have hnear : 2*(2*L*(3*(2 : ℝ)^c)*w) ≤ 96*(L*w) := by
    calc
      _ ≤ 2*(2*L*(3*8)*w) := by gcongr
      _ = _ := by ring
  have hjump : 2*L*(c/(Real.pi*T)) ≤ 6*(x*L^2/T) := by
    have hπT : T ≤ Real.pi*T := by nlinarith [Real.pi_gt_three]
    have hq : c/(Real.pi*T) ≤ 3/T :=
      (div_le_div_of_nonneg_right hc' (by positivity)).trans
        (div_le_div_of_nonneg_left (by norm_num) hT hπT)
    have hxL : 1 ≤ x*L := by linarith [mul_le_mul hx hL (by norm_num : (0 : ℝ) ≤ 1/2) hx₀.le]
    calc
      _ ≤ 2*L*(3/T) := mul_le_mul_of_nonneg_left hq (by positivity)
      _ ≤ (2*L*(3/T))*(x*L) := le_mul_of_one_le_right (by positivity) hxL
      _ = _ := by ring
  change _ ≤ 600*(x*L^2/T + L*w)
  exact H.trans (by linarith [htail, hfar, hnear, hjump, mul_nonneg hL₀.le hw,
    show 0 ≤ x*L^2/T by positivity])

end AnalyticNumberTheory.PrimeDistribution
