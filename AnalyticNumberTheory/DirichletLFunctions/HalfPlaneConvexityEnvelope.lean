import AnalyticNumberTheory.DirichletLFunctions.VinogradovStrips
import AnalyticNumberTheory.DirichletLFunctions.FunctionalEquation

/-! # A power bound from the imaginary axis to the half-plane of absolute convergence -/

noncomputable section
open Complex Real Set
namespace AnalyticNumberTheory.DirichletLFunctions

private theorem right_halfplane_sqrt_envelope :
    ∃ B : ℝ, 0<B ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
      1≤s.re → 4≤|s.im| → ‖χ.LFunction s‖≤B*((q:ℝ)*(|s.im|+2))^(1/2:ℝ) := by
  obtain ⟨K,_,D,hD,H⟩ := LFunction_vinogradov_bound
  refine ⟨3+2*D,by positivity,?_⟩
  intro q _ χ s hs ht
  let Y := (q:ℝ)*(|s.im|+2)
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hu : 1≤|s.im|+2 := by linarith
  have hYq : (q:ℝ)≤Y := le_mul_of_one_le_right (Nat.cast_nonneg _) hu
  have hYt : |s.im|≤Y := (by linarith : |s.im|≤|s.im|+2).trans (le_mul_of_one_le_left (by positivity) hq)
  have hlog : 1≤Real.log |s.im| := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hL : (Real.log |s.im|)^(2/3:ℝ)≤2*Y^(1/2:ℝ) := by
    have h₁ := Real.rpow_le_rpow_of_exponent_le hlog (by norm_num : (2/3:ℝ)≤1)
    rw [Real.rpow_one] at h₁
    have h₂ := Real.log_le_rpow_div (abs_nonneg s.im) (by norm_num : (0:ℝ)<1/2)
    have h₃ := Real.rpow_le_rpow (abs_nonneg s.im) hYt (by norm_num : (0:ℝ)≤1/2)
    linarith
  have hP := first_period_power_sum_le (q:=q) (NeZero.pos q) (δ:=1/2) (σ:=s.re) (by norm_num) (by linarith) (by linarith)
  norm_num at hP
  have hQ := Real.rpow_le_rpow (Nat.cast_nonneg q) hYq (by norm_num : (0:ℝ)≤1/2)
  have hsmall := Real.rpow_le_one_of_one_le_of_nonpos hq (show 1-s.re≤0 by linarith)
  have h := H χ (s:=s) (by linarith) (by linarith)
  rw [max_eq_right (by linarith : 1-s.re≤0),Real.zero_rpow (by norm_num),mul_zero,zero_mul,Real.exp_zero,mul_one] at h
  have hh := mul_le_of_le_one_left (mul_nonneg hD.le (Real.rpow_nonneg (zero_le_one.trans hlog) (2/3:ℝ))) hsmall
  change ‖χ.LFunction s‖ ≤ (3+2*D)*Y^(1/2:ℝ)
  nlinarith only [h,hP,hQ,hh,mul_le_mul_of_nonneg_left hL hD.le]

private theorem norm_riemannZeta_low_imaginary_axis {s : ℂ} (hs : s.re=0) (ht : |s.im|≤4) :
    ‖riemannZeta s‖≤2160 := by
  have hn : s≠1 := by intro he; simp [he] at hs
  have hsep := Complex.abs_re_le_norm (s-1)
  simp [hs] at hsep
  have h := norm_riemannZeta₁_strip_poly_le (s:=s) (by rw [hs]; norm_num) (by rw [hs]; norm_num)
  have hp : (|s.im|+2)^3≤(6:ℝ)^3 := by gcongr <;> linarith
  rw [riemannZeta_eq_inv_sub_mul hn,norm_mul,norm_inv]
  apply (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hsep)).trans
  linarith

/-- For every positive ε the half-plane Re s ≥ 0 has the uniform bound
Cε (q(|t|+2))^(1/2+ε) above height four. On the imaginary axis it also
holds at small heights for every nonprincipal character and for zeta. -/
theorem norm_LFunction_nonnegative_halfplane_envelope {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}, 0≤s.re →
      (4≤|s.im| ∨ (s.re=0 ∧ (χ≠1 ∨ q=1))) →
      ‖χ.LFunction s‖≤C*((q:ℝ)*(|s.im|+2))^(1/2+ε) := by
  obtain ⟨B,hB,HB⟩ := right_halfplane_sqrt_envelope
  obtain ⟨A,hA,HA⟩ := norm_LFunction_convexity_bound hε
  let C := A+B+2160
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro q _ χ s hσ ht
  let Y := (q:ℝ)*(|s.im|+2)
  have hY : 1≤Y := one_le_mul_of_one_le_of_one_le (by exact_mod_cast NeZero.pos q) (by linarith [abs_nonneg s.im])
  have hAB : A≤C := by dsimp [C]; linarith
  have hBC : B≤C := by dsimp [C]; linarith
  by_cases hs : 1<s.re
  · have ht' : 4≤|s.im| := ht.resolve_right fun h => by linarith [h.1]
    exact (HB χ hs.le ht').trans (mul_le_mul hBC (Real.rpow_le_rpow_of_exponent_le hY (by linarith))
      (Real.rpow_nonneg (by positivity) _) (by dsimp [C]; positivity))
  by_cases hh : χ≠1 ∨ 1≤|s.im|
  · have h := HA (χ:=χ) (σ:=s.re) (t:=s.im) ⟨hσ,le_of_not_gt hs⟩ hh
    rw [Complex.re_add_im] at h
    exact h.trans (mul_le_mul hAB (Real.rpow_le_rpow_of_exponent_le hY (by linarith))
      (Real.rpow_nonneg (by positivity) _) (by dsimp [C]; positivity))
  push Not at hh
  have H := ht.resolve_left (by linarith [hh.2])
  have hq := H.2.resolve_left (not_not.mpr hh.1)
  subst q
  rw [DirichletCharacter.LFunction_modOne_eq]
  apply (norm_riemannZeta_low_imaginary_axis H.1 (by linarith [hh.2])).trans
  apply le_trans (show (2160:ℝ)≤C by dsimp [C]; linarith)
  exact le_mul_of_one_le_right (by dsimp [C]; positivity) (Real.one_le_rpow hY (by linarith))

end AnalyticNumberTheory.DirichletLFunctions
