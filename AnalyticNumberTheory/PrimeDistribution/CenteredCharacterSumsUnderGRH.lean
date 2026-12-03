import AnalyticNumberTheory.PrimeDistribution.CharacterSumsUnderGRH
import AnalyticNumberTheory.PrimeDistribution.PrincipalCharacterMainTerm
import AnalyticNumberTheory.PrimeDistribution.VonKoch

/-! # Centered character sums on levels at most x under GRH -/

noncomputable section
open scoped Classical
open AnalyticNumberTheory.DirichletLFunctions AnalyticNumberTheory.RiemannZeta
namespace AnalyticNumberTheory.PrimeDistribution

/-- Under the ordinary RH, deleting the prime powers at primes dividing q
preserves the square-root-log-squared error for the principal character, q ≤ x. -/
theorem principal_psi_character_of_rh (h : RiemannHypothesisProp) :
    ∃ C > 0, ∀ {q : ℕ} [NeZero q] {x : ℝ}, 3 ≤ x → (q : ℝ) ≤ x →
      ‖psiChar x (1 : DirichletCharacter ℂ q)-(x : ℂ)‖ ≤ C*Real.sqrt x*(Real.log x)^2 := by
  obtain ⟨K,hK,HK⟩ := abs_psi_sub_id_le_zetaSupRe_log_sq
  have hΘ := zetaSupRe_eq_half_iff_riemannHypothesis.mpr (riemannHypothesisProp_iff_mathlib.mp h)
  let A := 16/Real.log 2
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨A+K,by positivity,?_⟩
  intro q _ x hx hq
  have hx₁ : 1 ≤ x := by linarith
  have hL := (Real.le_log_iff_exp_le (by linarith : 0 < x)).2 (Real.exp_one_lt_three.le.trans hx)
  let P := psiChar x (1 : DirichletCharacter ℂ q)
  let S : ℂ := Chebyshev.psi x
  have hp : ‖P-S‖ ≤ A*Real.sqrt x :=
    (norm_sub_rev P S).le.trans ((norm_psi_sub_psiChar_one_le hx₁ (NeZero.pos q)).trans
      (log_modulus_partial_le_sqrt hx₁ le_rfl hq))
  have hk := HK x (by linarith)
  rw [hΘ, ← Real.sqrt_eq_rpow] at hk
  have hs : ‖S-(x : ℂ)‖ ≤ K*(Real.sqrt x*(Real.log x)^2) := by
    simpa only [S, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hk
  have hbig := le_mul_of_one_le_right (mul_nonneg hA.le (Real.sqrt_nonneg x)) (one_le_pow₀ hL (n := 2))
  exact (norm_sub_le_norm_sub_add_norm_sub P S (x : ℂ)).trans (by linarith only [hp, hs, hbig])

/-- All character coefficients of the progression error, including the
centered principal coefficient, satisfy one bound for every q ≤ x. -/
theorem centered_psi_character_of_grh (h : GeneralizedRiemannHypothesisProp) :
    ∃ C > 0, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x : ℝ},
      4 ≤ x → (q : ℝ) ≤ x →
      ‖psiChar x χ-(if χ = 1 then (x : ℂ) else 0)‖ ≤ C*Real.sqrt x*(Real.log x)^2 := by
  obtain ⟨K,hK,HK⟩ := nonprincipal_psi_character_of_grh h
  obtain ⟨D,hD,HD⟩ := principal_psi_character_of_rh h.riemannHypothesisProp
  refine ⟨max D (9*K),hD.trans_le (le_max_left ..),?_⟩
  intro q _ χ x hx hqx
  have hx₀ : 0 < x := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq₀ := zero_lt_one.trans_le hq
  have hL : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx₀).2 (Real.exp_one_lt_three.le.trans (by linarith))
  have extend (c : ℝ) (hc : c ≤ max D (9*K)) :
      c*Real.sqrt x*(Real.log x)^2 ≤ max D (9*K)*Real.sqrt x*(Real.log x)^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg x)) (sq_nonneg _)
  by_cases hχ : χ = 1
  · subst χ
    simp only [ite_true, eq_self]
    exact (HD (by linarith) hqx).trans (extend D (le_max_left ..))
  · rw [if_neg hχ,sub_zero]
    apply (HK hχ hx).trans (le_trans _ (extend (9*K) (le_max_right ..)))
    rw [Real.log_mul hq₀.ne' hx₀.ne']
    have hp := pow_le_pow_left₀ (by linarith only [Real.log_nonneg hq,hL] : 0 ≤ 1+(Real.log q+Real.log x))
      (by linarith only [hL,Real.log_le_log hq₀ hqx] : 1+(Real.log q+Real.log x) ≤ 3*Real.log x) 2
    exact (mul_le_mul_of_nonneg_left hp (mul_nonneg hK.le (Real.sqrt_nonneg x))).trans_eq (by ring)

end AnalyticNumberTheory.PrimeDistribution
