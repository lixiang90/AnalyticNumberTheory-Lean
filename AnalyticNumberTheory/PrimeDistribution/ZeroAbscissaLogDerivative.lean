import AnalyticNumberTheory.PrimeDistribution.VonKoch
import AnalyticNumberTheory.RiemannZeta.ZeroFreeHalfPlaneDerivative

/-! # The regular zeta logarithmic derivative beyond the abscissa of the zeros -/

noncomputable section

open Complex Real Set
open AnalyticNumberTheory.RiemannZeta
namespace AnalyticNumberTheory.PrimeDistribution

/-- The entire pole-removed zeta function has no zeros to the right of
the supremum of the real parts of the nontrivial zeros. -/
theorem riemannZeta₁_ne_zero_of_zetaSupRe_lt {s : ℂ} (hs : zetaSupRe < s.re) : riemannZeta₁ s ≠ 0 := by
  by_cases h₁ : s = 1
  · subst s; simp
  intro h
  have hz : riemannZeta s = 0 := by rw [riemannZeta_eq_inv_sub_mul h₁, h, mul_zero]
  have hlow : 0 < s.re := by linarith [half_le_zetaSupRe]
  have hhigh : s.re < 1 := lt_of_not_ge (fun hr => _root_.riemannZeta_ne_zero_of_one_le_re hr hz)
  exact hs.not_ge (re_le_zetaSupRe_of_nontrivial_zero hz hlow hhigh)

/-- A bound uniform on the entire closed strip c ≤ Re(s) ≤ 2, with the
distance to the rightmost possible zeros explicit in the denominator. -/
theorem norm_logDeriv_riemannZeta₁_right_of_zetaSupRe :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℝ}, zetaSupRe < c → ∀ {s : ℂ}, s.re ∈ Icc c 2 →
      ‖logDeriv riemannZeta₁ s‖ ≤ C / (c - zetaSupRe) ^ 2 * Real.log (|s.im| + 2) := by
  obtain ⟨C, hC, H⟩ := norm_logDeriv_riemannZeta₁_of_zero_free_half_plane
  refine ⟨C, hC, fun {c} hc {s} hs => ?_⟩
  have he := H (θ := zetaSupRe) ⟨by linarith [half_le_zetaSupRe], zetaSupRe_le_one⟩
    (fun _ h => riemannZeta₁_ne_zero_of_zetaSupRe_lt h) (hc.trans_le hs.1) hs.2
  exact he.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC.le (sq_pos_of_pos (sub_pos.mpr hc))
    (by nlinarith [sq_nonneg (s.re - c), mul_nonneg (sub_nonneg.mpr hs.1) (sub_pos.mpr hc).le]))
    (Real.log_nonneg (by linarith [abs_nonneg s.im])))

end AnalyticNumberTheory.PrimeDistribution
