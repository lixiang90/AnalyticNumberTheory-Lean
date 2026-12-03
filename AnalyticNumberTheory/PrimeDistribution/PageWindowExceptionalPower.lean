import AnalyticNumberTheory.PrimeDistribution.PageModulusWindow
import AnalyticNumberTheory.PrimeDistribution.ExceptionalProgressionMainTerms

/-! # Size of the exceptional progression term outside the excluded moduli -/

noncomputable section

namespace AnalyticNumberTheory.PrimeDistribution

/-- Throughout a fixed Page window, the exceptional power in a residue class
is bounded using the real zero gap attached to that window. -/
theorem abs_progressionExceptionalPower_le_window {Q b x y : ℝ} {d q : ℕ} [NeZero q]
    (H : PageRealZeroWindow Q b d) (hq : (q : ℝ) ≤ Q) (hd : ¬d ∣ q)
    (Z : Option (ProgressionExceptionalZero q)) (a : ℕ) (hy : 1 ≤ y) (hyx : y ≤ x) :
    |progressionExceptionalPower Z a y| ≤ 2*(x*Real.exp (-(b/3)*(Real.log x/Real.log Q))) := by
  have hy₀ := zero_lt_one.trans_le hy
  have hx₀ := hy₀.trans_le hyx
  cases Z with
  | none => simp only [progressionExceptionalPower,abs_zero]; positivity
  | some z =>
    have hb : 0 < z.beta := by linarith [z.half_le]
    have hs : |(z.character a).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (z.character.norm_le_one (a : ZMod q))
    have hpow := (Real.rpow_le_rpow hy₀.le hyx hb.le).trans
      (rpow_le_of_page_window_gap (hy.trans hyx) (H hq hd z.nonprincipal z.isZero))
    have hden : y^z.beta/z.beta ≤ 2*(y^z.beta) := (div_le_iff₀ hb).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right z.half_le (Real.rpow_nonneg hy₀.le z.beta)])
    rw [progressionExceptionalPower,abs_mul,abs_of_nonneg (div_nonneg (Real.rpow_nonneg hy₀.le _) hb.le)]
    exact (mul_le_of_le_one_left (by positivity) hs).trans
      (hden.trans (mul_le_mul_of_nonneg_left hpow (by norm_num)))

/-- Removing the exceptional power from the progression main term costs the
second Page exponential. The bound holds uniformly in the residue class. -/
theorem abs_progressionPowerMain_sub_linear_le_window {Q b x y : ℝ} {d q : ℕ} [NeZero q]
    (H : PageRealZeroWindow Q b d) (hq : (q : ℝ) ≤ Q) (hd : ¬d ∣ q)
    (Z : Option (ProgressionExceptionalZero q)) (a : ℕ) (hy : 1 ≤ y) (hyx : y ≤ x) :
    |progressionPowerMain Z a y-y/q.totient| ≤ 2*(x*Real.exp (-(b/3)*(Real.log x/Real.log Q))) := by
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast (show 1 ≤ q.totient from Nat.totient_pos.mpr (NeZero.pos q))
  rw [progressionPowerMain,← sub_div,sub_right_comm,sub_self,zero_sub,abs_div,abs_neg,
    show |(q.totient : ℝ)|=(q.totient : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
  exact (div_le_self (abs_nonneg _) hφ).trans (abs_progressionExceptionalPower_le_window H hq hd Z a hy hyx)

end AnalyticNumberTheory.PrimeDistribution
