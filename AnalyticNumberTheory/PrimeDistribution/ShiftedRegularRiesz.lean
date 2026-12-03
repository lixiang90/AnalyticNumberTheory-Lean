import AnalyticNumberTheory.DirichletSeries.UnitDifferenceShift
import AnalyticNumberTheory.PrimeDistribution.RegularRieszFormula
import AnalyticNumberTheory.PrimeDistribution.ZeroAbscissaLogDerivative

/-! # A regular Riesz contour for the Chebyshev error beyond the zero abscissa -/

noncomputable section

open Complex Real MeasureTheory Set
open scoped ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.DirichletSeries AnalyticNumberTheory.RiemannZeta
namespace AnalyticNumberTheory.PrimeDistribution

/-- At every real cutoff x ≥ 1 the regular difference contour can be moved
to any line Θ < c ≤ 2. The integral is absolutely convergent and the
distance from c to the zero abscissa occurs explicitly in its estimate. -/
theorem psi_sub_id_shifted_regular_difference_contour :
    ∃ C : ℝ, 0 < C ∧ ∀ {x c : ℝ}, 1 ≤ x → zetaSupRe < c → c ≤ 2 →
      Integrable (fun t : ℝ => unitDifferenceRieszIntegrand (logDeriv riemannZeta₁) x ((c : ℂ) + (t : ℂ) * I)) ∧
      (Chebyshev.psi x : ℂ) - (x : ℂ) = -1 / 2 - (Λ (⌊x⌋₊ + 1) : ℂ) * ((x : ℂ) - ⌊x⌋₊) -
        (1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ, unitDifferenceRieszIntegrand (logDeriv riemannZeta₁) x ((c : ℂ) + (t : ℂ) * I)) ∧
      ‖∫ t : ℝ, unitDifferenceRieszIntegrand (logDeriv riemannZeta₁) x ((c : ℂ) + (t : ℂ) * I)‖ ≤
        C / (c - zetaSupRe)^2 * x^c * (1 + Real.log (x+2))^2 := by
  obtain ⟨K,hK,H⟩ := norm_logDeriv_riemannZeta₁_right_of_zetaSupRe
  refine ⟨450*K,by positivity,fun {x c} hx hc hc₂ => ?_⟩
  have hd : DifferentiableOn ℂ (logDeriv riemannZeta₁) {s : ℂ | s.re ∈ Icc c 2} := fun s hs =>
    (differentiableAt_logDeriv_riemannZeta₁ (riemannZeta₁_ne_zero_of_zetaSupRe_lt (hc.trans_le hs.1))).differentiableWithinAt
  obtain ⟨hi, he, hb⟩ := integral_unitDifferenceRieszIntegrand_shift (G := logDeriv riemannZeta₁) hx
    (half_le_zetaSupRe.trans hc.le) hc₂ le_rfl (div_nonneg hK.le (sq_nonneg _)) hd (fun s hs => H hc hs)
  refine ⟨hi, ?_, hb.trans_eq (by ring)⟩
  rw [he]
  exact (psi_sub_id_regular_difference_contour hx (by norm_num : (1 : ℝ) < 2)).2

private theorem norm_floor_correction {x : ℝ} (hx : 1 ≤ x) :
    ‖(Λ (⌊x⌋₊ + 1) : ℂ) * ((x : ℂ) - ⌊x⌋₊)‖ ≤ Real.log (x + 2) := by
  let n := ⌊x⌋₊
  have hn : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hn' : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hΛ : 0 ≤ Λ (n+1) := ArithmeticFunction.vonMangoldt_nonneg
  have hlog := (ArithmeticFunction.vonMangoldt_le_log (n := n+1)).trans (Real.log_le_log (by positivity) (by push_cast; linarith : ((n+1 : ℕ) : ℝ) ≤ x+2))
  change ‖((Λ (n + 1) : ℝ) : ℂ) * ((x : ℂ) - (n : ℂ))‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ,
    ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hn)]
  exact (mul_le_of_le_one_right hΛ (by linarith)).trans hlog

/-- Choosing the line Θ + 1/(1+log(x+2)) yields the fourth logarithmic
power by the regularized Riesz method, with the floor correction retained
in the preceding identity. This estimate holds all the way down to x=1. -/
theorem abs_psi_sub_id_le_zetaSupRe_log_fourth_from_riesz :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 1 ≤ x →
      |Chebyshev.psi x - x| ≤ C * x^zetaSupRe * (1 + Real.log (x + 2))^4 := by
  obtain ⟨K, hK, H⟩ := psi_sub_id_shifted_regular_difference_contour
  refine ⟨1 + K * Real.exp 1, by positivity, fun {x} hx => ?_⟩
  let L := 1 + Real.log (x + 2)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hlog := Real.log_nonneg (by linarith : 1 ≤ x + 2)
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hsmall : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  let c := zetaSupRe + L⁻¹
  have hc : zetaSupRe < c := by dsimp [c]; linarith [inv_pos.mpr hL₀]
  obtain ⟨_, he, hb⟩ := H hx hc (show c ≤ 2 by dsimp [c]; linarith [zetaSupRe_le_one])
  let J := ∫ t : ℝ, unitDifferenceRieszIntegrand (logDeriv riemannZeta₁) x ((c : ℂ) + (t : ℂ) * I)
  have hpow : x^c ≤ x^zetaSupRe * Real.exp 1 := by
    rw [show c = zetaSupRe + L⁻¹ from rfl, Real.rpow_add hx₀, Real.rpow_def_of_pos hx₀ L⁻¹]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp, ← div_eq_mul_inv, div_le_one hL₀]
    exact (Real.log_le_log hx₀ (by linarith : x ≤ x + 2)).trans (by dsimp [L]; linarith)
  have hJ : ‖J‖ ≤ K * (x^zetaSupRe * Real.exp 1) * L^4 := by
    change ‖J‖ ≤ K / (c-zetaSupRe)^2 * x^c * L^2 at hb
    rw [show c-zetaSupRe = L⁻¹ by dsimp [c]; ring, inv_pow, div_inv_eq_mul] at hb
    calc
      _ ≤ K * L^2 * x^c * L^2 := hb
      _ ≤ K * L^2 * (x^zetaSupRe * Real.exp 1) * L^2 := by gcongr
      _ = _ := by ring
  have hp : ‖(1 / (2 * Real.pi : ℂ))‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_one (mul_pos two_pos Real.pi_pos)]
    linarith [Real.pi_gt_three]
  have hmain : |Chebyshev.psi x - x| ≤ 1 / 2 + Real.log (x+2) + ‖J‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, he]
    apply (norm_sub_le ..).trans
    apply add_le_add
    · apply (norm_sub_le ..).trans
      exact add_le_add (by norm_num) (norm_floor_correction hx)
    · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hp
  have hxΘ : 1 ≤ x^zetaSupRe := Real.one_le_rpow hx (by linarith [half_le_zetaSupRe])
  have hL4 : L ≤ L^4 := by simpa using (pow_le_pow_right₀ hL (show 1 ≤ 4 by norm_num))
  have h₀ : 1/2 + Real.log (x+2) ≤ x^zetaSupRe * L^4 := by
    calc
      _ ≤ L := by dsimp [L]; linarith
      _ ≤ L^4 := hL4
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hxΘ
  exact hmain.trans ((add_le_add h₀ hJ).trans_eq (by dsimp [L]; ring))

end AnalyticNumberTheory.PrimeDistribution
