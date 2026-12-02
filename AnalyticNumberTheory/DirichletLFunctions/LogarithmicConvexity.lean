import AnalyticNumberTheory.DirichletLFunctions.ConductorLeftEdge
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.GaussianStripInterpolation

/-! # Conductor-height convexity with a single logarithm

Shifting both edges by δ costs O(1/δ). A Gaussian interpolation keeps this loss uniform
in δ and the modulus. Taking δ inverse logarithmic leaves the exact convexity exponent.
-/

noncomputable section

open Complex Real Set
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.DirichletLFunctions

/-- A single absolute constant works for every displacement of the critical strip, every
nonprincipal character, and every height, with the explicit boundary loss 1+1/δ. -/
theorem norm_LFunction_convexity_displaced :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1/4 → ∀ {q : ℕ} [NeZero q]
      {χ : DirichletCharacter ℂ q}, χ ≠ 1 → ∀ {s : ℂ}, s.re ∈ Icc (-δ) (1+δ) →
      ‖χ.LFunction s‖ ≤ C*(1+1/δ)*((q:ℝ)*(|s.im|+2))^((1-s.re)/2+δ/2) := by
  obtain ⟨A,hA,HA⟩ := norm_LFunction_conductor_left_edge
  let B := max A 1
  have hB : 1 ≤ B := le_max_right ..
  refine ⟨2*Real.exp 4*B,by positivity,?_⟩
  intro δ hδ hd q _ χ hχ s hs
  let D := B*(1+1/δ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hg : ∃ V γ : ℝ, 0 ≤ V ∧ ∀ z ∈ verticalStripOpen (-δ) (1+δ),
      ‖χ.LFunction z‖ ≤ V*(|z.im|+2)^γ := by
    refine ⟨q+48*(q:ℝ)^2,2,by positivity,?_⟩
    intro z hz
    simpa using norm_LFunction_strip_poly_le hχ (s := z) (by linarith [hz.1]) (by linarith [hz.2])
  have hl (v : ℝ) : ‖χ.LFunction (((-δ:ℝ):ℂ)+(v:ℂ)*I)‖ ≤ D*((q:ℝ)*(|v|+2))^(1/2+δ) := by
    rw [ofReal_neg]
    apply (HA hδ hd χ v).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
      (Real.rpow_nonneg (by positivity) _)
  have hr (v : ℝ) : ‖χ.LFunction (((1+δ:ℝ):ℂ)+(v:ℂ)*I)‖ ≤ D := by
    have he : (((1+δ:ℝ):ℂ)+(v:ℂ)*I).re = 1+δ := by simp
    have H := norm_LFunction_le_one_add_inv χ (show 1<(((1+δ:ℝ):ℂ)+(v:ℂ)*I).re by rw [he]; linarith)
    rw [he,add_sub_cancel_left] at H
    exact H.trans (le_mul_of_one_le_left (by positivity) hB)
  have H := norm_le_conductor_height_interpolation (by linarith : -δ<1+δ) hq hD
    (show 1/2+δ ∈ Icc (0:ℝ) 1 by constructor <;> linarith)
    (differentiable_LFunction_of_ne_one hχ).diffContOnCl hg hl hr hs
  have hex : (1/2+δ)*((1+δ-s.re)/(1+δ- -δ))=(1-s.re)/2+δ/2 := by
    have he : (1/2+δ)/(1+δ- -δ) = 1/2 := (div_eq_iff (by linarith)).mpr (by ring)
    calc _ = ((1/2+δ)/(1+δ- -δ))*(1+δ-s.re) := by ring
         _ = _ := by rw [he]; ring
  rw [hex] at H
  have hw : (1+δ- -δ)^2 ≤ 4 := by
    nlinarith only [mul_nonneg (show 0≤2-(1+δ- -δ) by linarith) (show 0≤2+(1+δ- -δ) by linarith)]
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
  dsimp [D]
  rw [←mul_assoc]
  gcongr

/-- For every nonprincipal character modulo q ≥ 2, the closed critical strip satisfies
|L(σ+it,χ)| ≪ (q(|t|+2))^((1−σ)/2) log(q(|t|+2)), with an absolute constant. -/
theorem norm_LFunction_critical_strip_log_convexity :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q}, χ ≠ 1 →
      ∀ {s : ℂ}, s.re ∈ Icc (0:ℝ) 1 →
      ‖χ.LFunction s‖ ≤ C*((q:ℝ)*(|s.im|+2))^((1-s.re)/2)*Real.log ((q:ℝ)*(|s.im|+2)) := by
  obtain ⟨A,hA,HA⟩ := norm_LFunction_convexity_displaced
  refine ⟨6*A*Real.exp 1,by positivity,?_⟩
  intro q _ hq χ hχ s hs
  let Y := (q:ℝ)*(|s.im|+2)
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hY : 4 ≤ Y := by
    dsimp [Y]; nlinarith only [mul_le_mul hq2 (show 2≤|s.im|+2 by linarith [abs_nonneg s.im])
      (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg (α := ℝ) q)]
  have hY0 : 0 < Y := by linarith
  have hlog : 1 ≤ Real.log Y := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<4) hY
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]
  let δ := (4+Real.log Y)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hd : δ ≤ 1/4 := by
    dsimp [δ]; rw [←one_div]; apply one_div_le_one_div_of_le (by norm_num); linarith
  have hpow : Y^(δ/2) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hY0]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (by linarith : Real.log Y ≤ 4+Real.log Y) hδ.le
    have he : (4+Real.log Y)*δ=1 := mul_inv_cancel₀ (by linarith)
    nlinarith only [h,he]
  have hcoef : 1+1/δ ≤ 6*Real.log Y := by simp only [δ,one_div,inv_inv]; linarith
  have H := HA hδ hd hχ (s := s) ⟨by linarith [hs.1],by linarith [hs.2]⟩
  change ‖χ.LFunction s‖ ≤ A*(1+1/δ)*Y^((1-s.re)/2+δ/2) at H
  rw [Real.rpow_add hY0] at H
  change ‖χ.LFunction s‖ ≤ 6*A*Real.exp 1*Y^((1-s.re)/2)*Real.log Y
  apply H.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hcoef hA.le)
    (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hY0.le _)) (by positivity) (by positivity)).trans_eq ?_)
  ring

end AnalyticNumberTheory.DirichletLFunctions
