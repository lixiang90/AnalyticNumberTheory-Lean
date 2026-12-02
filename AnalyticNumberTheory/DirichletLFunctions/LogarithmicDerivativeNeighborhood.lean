import AnalyticNumberTheory.DirichletLFunctions.BalancedHigherDerivatives
import AnalyticNumberTheory.DirichletLFunctions.AbsoluteDerivativeEstimates

/-! # Derivatives in a logarithmic neighborhood of the line one

A cutoff of size (q(|t|+2))² is long enough for Pólya–Vinogradov
truncation. Its logarithm is comparable with the conductor-height logarithm.
-/

noncomputable section

open Complex Real

namespace AnalyticNumberTheory.DirichletLFunctions

/-- In the central strip the kth derivative loses at most k+1 logarithms within A/log(q(|t|+2)) of the line one. -/
theorem norm_iteratedDeriv_LFunction_log_neighborhood_central {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hlo : 1/2 ≤ s.re) (hhi : s.re ≤ 2)
    (k : ℕ) {A : ℝ} (hA : 0 ≤ A) (hs : 1-A/Real.log ((q : ℝ)*(|s.im|+2)) ≤ s.re) :
    let Y := (q : ℝ)*(|s.im|+2)
    ‖iteratedDeriv k χ.LFunction s‖ ≤ (1+16*Real.exp 1*(k.factorial : ℝ))*Real.exp (3*A)*
      (4*(1+Real.log Y))^(k+1) := by
  intro Y
  let M := ⌊Y^2⌋₊
  let X := ((M+1 : ℕ) : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hqt : 2 ≤ |s.im|+2 := by linarith [abs_nonneg s.im]
  have hY : 2 ≤ Y := by
    dsimp [Y]
    nlinarith only [mul_le_mul hq1 hqt (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg (α := ℝ) q)]
  have hY0 : 0 < Y := by linarith
  have hlog := Real.log_pos (show 1 < Y by linarith)
  have hX : Y^2 ≤ X := by simpa [X,M] using (Nat.lt_floor_add_one (Y^2)).le
  have hX0 : 0 < X := (sq_pos_of_pos hY0).trans_le hX
  have hX3 : X ≤ Y^3 := by
    have hh := Nat.floor_le (sq_nonneg Y)
    dsimp [X,M]; push_cast
    nlinarith only [hh, mul_nonneg (show 0 ≤ Y-2 by linarith) (sq_nonneg Y), hY,
      sq_nonneg (Y-1)]
  have hlogX : Real.log X ≤ 3*Real.log Y := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hX0 hX3
  have hU : 1+‖s‖ ≤ 2*(|s.im|+2) := by
    have hh := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg (by linarith : 0 ≤ s.re)] at hh
    linarith [abs_nonneg s.im]
  have hin : Real.sqrt q*Real.log q*(1+‖s‖) ≤ X := by
    have hsqrt : Real.sqrt q ≤ q := Real.sqrt_le_self_iff.mpr (.inr hq1)
    have hh := mul_le_mul (mul_le_mul hsqrt (Real.log_le_self (Nat.cast_nonneg q)) (Real.log_nonneg hq1)
      (Nat.cast_nonneg _)) hU (show 0 ≤ 1+‖s‖ by positivity) (by positivity)
    apply hh.trans (le_trans _ hX)
    dsimp [Y]
    nlinarith only [mul_nonneg (sq_nonneg (q : ℝ)) (mul_nonneg (abs_nonneg s.im)
      (show 0 ≤ |s.im|+2 by positivity))]
  let d := max (1-s.re) 0
  have hd : 0 ≤ d := le_max_right ..
  have hdA : d*Real.log Y ≤ A := by
    apply (le_div_iff₀ hlog).mp
    exact max_le (by change 1-A/Real.log Y ≤ s.re at hs; linarith) (div_nonneg hA hlog.le)
  have hscale : X^d ≤ Real.exp (3*A) := by
    rw [Real.rpow_def_of_pos hX0]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hlogX hd, hdA]
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.succ_pos M
  have hL : 4+Real.log X ≤ 4*(1+Real.log Y) := by linarith
  exact (norm_iteratedDeriv_LFunction_balanced_log hq hχ hlo hin k).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hscale (by positivity))
      (pow_le_pow_left₀ (by positivity [Real.log_nonneg hX1]) hL _) (by positivity [Real.log_nonneg hX1]) (by positivity))

/-- On Re(s) ≥ 2 every derivative is bounded independently of the character and height. -/
theorem norm_iteratedDeriv_LFunction_re_ge_two {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (k : ℕ) {s : ℂ} (hs : 2 ≤ s.re) :
    ‖iteratedDeriv k χ.LFunction s‖ ≤ (2 : ℝ)^(k+2)*(k.factorial : ℝ) := by
  have hσ : 1 < s.re := by linarith
  have hp : s.re-1 ≤ (s.re-1)^(k+1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith))
  have hP : 0 ≤ (2:ℝ)^(k+1)*(k.factorial : ℝ) := by positivity
  apply (norm_iteratedDeriv_LFunction_absolute χ k hσ).trans
  apply (div_le_iff₀ (pow_pos (sub_pos.mpr hσ) _)).mpr
  have hc : s.re ≤ 2*(s.re-1)^(k+1) := by linarith
  have hh := mul_le_mul_of_nonneg_left hc hP
  convert hh using 1
  rw [show k+2=(k+1)+1 by omega, pow_succ (2:ℝ)]
  ring

end AnalyticNumberTheory.DirichletLFunctions
