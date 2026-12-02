import AnalyticNumberTheory.DirichletLFunctions.ConductorCompletion
import AnalyticNumberTheory.DirichletLFunctions.ZeroFreeRegion

/-! # Logarithmic derivatives of the conductor and archimedean factors -/

noncomputable section

open Complex Real
open scoped ArithmeticFunction
open AnalyticNumberTheory.AnalyticTools.Gamma

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- On the entire closed half-plane Re(s) ≥ 2 the ordinary logarithmic derivative
is bounded by one absolute constant, including principal and imprimitive characters. -/
theorem norm_logDeriv_LFunction_re_ge_two :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      (s : ℂ), 2 ≤ s.re → ‖logDeriv χ.LFunction s‖ ≤ C := by
  let g (n : ℕ) : ℂ := (Λ n : ℝ)
  let B := ∑' n, ‖LSeries.term g 2 n‖
  have hB : 0 ≤ B := tsum_nonneg fun _ => norm_nonneg _
  have hsum : Summable (fun n => ‖LSeries.term g 2 n‖) :=
    (neg_logDeriv_riemannZeta_eq_LSeries (s:=(2:ℂ)) (by norm_num)).1.norm
  refine ⟨1+B,by linarith,?_⟩
  intro q _ χ s hs
  obtain ⟨hL,hEq⟩ := neg_logDeriv_LFunction_eq_LSeries χ (show 1<s.re by linarith)
  have H : -(logDeriv χ.LFunction s)=LSeries (fun n => χ n*(Λ n:ℂ)) s := by
    simpa only [logDeriv_apply,neg_div] using hEq
  rw [←norm_neg (logDeriv χ.LFunction s),H]
  refine (norm_tsum_le_tsum_norm hL.norm).trans ((hL.norm.tsum_le_tsum (fun n => ?_) hsum).trans (show B≤1+B by linarith))
  apply (LSeries.norm_term_le (g:=g) s (n:=n) ?_).trans (LSeries.norm_term_le_of_re_le_re g (s:=(2:ℂ)) (by simpa using hs) n)
  dsimp only [g]
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_char_le_one χ (n:ZMod q))

/-- Exact contribution of the conductor and the archimedean factor at every point
where a nonprincipal ordinary L-function is nonzero. -/
theorem logDeriv_characterXi_sub_LFunction (hn : χ ≠ 1) (hq : 2 ≤ q) {s : ℂ} (hL : χ.LFunction s ≠ 0) :
    logDeriv (characterXi χ) s-logDeriv χ.LFunction s =
      ((Real.log (q:ℝ):ℂ)-(Real.log Real.pi:ℂ)+AnalyticTools.Gamma.digamma ((s+(parityExp χ:ℂ))/2))/2 := by
  have hG : χ.gammaFactor s ≠ 0 := by
    intro h; exact hL (by rw [LFunction_eq_completed_div_gammaFactor χ s (.inr (by omega)),h,div_zero])
  have hF : χ.completedLFunction s ≠ 0 := by
    rw [completedLFunction_eq_mul_gammaFactor χ (.inr (by omega)) hG]; exact mul_ne_zero hL hG
  rw [logDeriv_characterXi hn hF,logDeriv_completedLFunction_eq_add_gammaFactor χ hq (.inl hn) hL hG]
  ring

/-- Taking absolute values gives a uniform bound in terms of the digamma function. -/
theorem norm_logDeriv_characterXi_sub_LFunction (hn : χ ≠ 1) (hq : 2 ≤ q) {s : ℂ} (hL : χ.LFunction s ≠ 0) :
    ‖logDeriv (characterXi χ) s-logDeriv χ.LFunction s‖ ≤
      (Real.log (q:ℝ)+Real.log Real.pi+‖AnalyticTools.Gamma.digamma ((s+(parityExp χ:ℂ))/2)‖)/2 := by
  rw [logDeriv_characterXi_sub_LFunction hn hq hL,norm_div]
  norm_num only [Complex.norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hq1),
    abs_of_nonneg (Real.log_nonneg (show 1≤Real.pi by linarith [Real.two_le_pi]))] using
    norm_sub_le (Real.log (q:ℝ):ℂ) (Real.log Real.pi:ℂ)

/-- The constant-root-number normalization makes the reflected logarithmic
derivative the negative logarithmic derivative of the conjugate character. -/
theorem logDeriv_characterXi_reflect (hp : χ.IsPrimitive) (hq : 2 ≤ q) {s : ℂ}
    (hs : (star χ).completedLFunction s ≠ 0) :
    logDeriv (characterXi χ) (1-s) = -logDeriv (characterXi (star χ)) s := by
  have hn := isPrimitive_ne_one hp hq
  have hF : χ.completedLFunction (1-s) ≠ 0 := by
    rw [completedLFunction_one_sub_primitive hp]
    exact mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q))))
      (DirichletCharacter.rootNumber_ne_zero hp)) hs
  rw [logDeriv_characterXi hn hF,logDeriv_characterXi (isPrimitive_ne_one (isPrimitive_star hp) hq) hs,
    logDeriv_completedLFunction_reflect hp hq hs]
  ring

end AnalyticNumberTheory.DirichletLFunctions
