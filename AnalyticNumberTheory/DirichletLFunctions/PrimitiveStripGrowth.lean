import AnalyticNumberTheory.DirichletLFunctions.ReflectionStripAsymptotic
import AnalyticNumberTheory.DirichletLFunctions.ZeroFreeRegion

/-! # Polynomial growth of a primitive Dirichlet L-function in every fixed strip -/

noncomputable section

open Complex Set Real

namespace AnalyticNumberTheory.DirichletLFunctions

/-- For primitive characters of level greater than one, every fixed closed vertical strip has a single polynomial growth bound. -/
theorem primitiveLFunction_strip_power {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hq : 2 ≤ q) (a b : ℝ) :
    ∃ A M : ℝ, 0 ≤ A ∧ 0 ≤ M ∧ ∀ s : ℂ, s.re ∈ Icc a b →
      ‖χ.LFunction s‖ ≤ A*(|s.im|+2)^M := by
  have hχ := isPrimitive_ne_one hp hq
  let M := max 2 (1/2-a)
  have hM : 2 ≤ M := le_max_left ..
  have hM0 : 0 ≤ M := le_trans (by norm_num) hM
  let R := |a|+|b|+8
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (differentiable_LFunction_of_ne_one hχ).continuous.continuousOn
  obtain ⟨K,hK,H⟩ := primitiveLFunction_reflection_norm_bounds a b
  let E := (q : ℝ)+48*(q : ℝ)^2+2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let A := max (max E D) (3*K*(q : ℝ)^M)
  have hA : E ≤ A := (le_max_left ..).trans (le_max_left ..)
  refine ⟨A,M,hE.trans hA,hM0,?_⟩
  intro s hs
  have ht1 : 1 ≤ |s.im|+2 := by linarith [abs_nonneg s.im]
  have hpow : 1 ≤ (|s.im|+2)^M := Real.one_le_rpow ht1 hM0
  by_cases ht : |s.im| ≤ 8
  · have hre : |s.re| ≤ |a|+|b| := abs_le.mpr ⟨by linarith [hs.1,neg_abs_le a,abs_nonneg b],
      by linarith [hs.2,le_abs_self b,abs_nonneg a]⟩
    have hball : s ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (Complex.norm_le_abs_re_add_abs_im s).trans (add_le_add hre ht)
    exact ((hD s hball).trans ((le_max_right ..).trans (le_max_left ..))).trans
      (le_mul_of_one_le_right (hE.trans hA) hpow)
  by_cases hleft : -(1/2 : ℝ) ≤ s.re
  · have hstrip : ‖χ.LFunction s‖ ≤ E*(|s.im|+2)^2 := by
      by_cases hr : s.re ≤ 2
      · apply (norm_LFunction_strip_poly_le hχ hleft hr).trans
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        dsimp [E]; linarith
      · exact norm_LFunction_re_ge_half_le hχ (by linarith)
    apply hstrip.trans
    rw [← Real.rpow_natCast]
    exact mul_le_mul hA (Real.rpow_le_rpow_of_exponent_le ht1 (by exact_mod_cast hM))
      (by positivity) (hE.trans hA)
  have hσ : s.re < -(1/2 : ℝ) := lt_of_not_ge hleft
  have hw : 1 < (1-s).re := by simp; linarith
  have hbound : ‖(star χ).LFunction (1-s)‖ ≤ 3 := by
    apply (norm_LFunction_le_one_add_inv (star χ) hw).trans
    have hr : (1/2 : ℝ) ≤ (1-s).re-1 := by simp; linarith
    have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<1/2) hr
    have hh' : 1/((1-s).re-1) ≤ 2 := hh.trans_eq (by norm_num)
    linarith only [hh']
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hqT := mul_le_mul_of_nonneg_right hq1 (abs_nonneg s.im)
  have hbase : 1 ≤ (q : ℝ)*|s.im|/(2*Real.pi) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [Real.pi_lt_four]
  have hbase' : (q : ℝ)*|s.im|/(2*Real.pi) ≤ (q : ℝ)*(|s.im|+2) := by
    apply (div_le_self (by positivity) (by linarith [Real.two_le_pi])).trans
    gcongr <;> linarith
  have hex : 1/2-s.re ≤ M := (sub_le_sub_left hs.1 _).trans (le_max_right ..)
  have hprod : ((q : ℝ)*|s.im|/(2*Real.pi))^(1/2-s.re) ≤ (q : ℝ)^M*(|s.im|+2)^M := by
    rw [← Real.mul_rpow (Nat.cast_nonneg _) (by positivity)]
    exact (Real.rpow_le_rpow_of_exponent_le hbase hex).trans (Real.rpow_le_rpow (by positivity) hbase' hM0)
  have hh := (H hp hs (by linarith)).2
  calc
    ‖χ.LFunction s‖ ≤ K*((q : ℝ)*|s.im|/(2*Real.pi))^(1/2-s.re)*‖(star χ).LFunction (1-s)‖ := hh
    _ ≤ K*((q : ℝ)^M*(|s.im|+2)^M)*3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hprod hK.le) hbound (norm_nonneg _) (by positivity)
    _ = (3*K*(q : ℝ)^M)*(|s.im|+2)^M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

end AnalyticNumberTheory.DirichletLFunctions
