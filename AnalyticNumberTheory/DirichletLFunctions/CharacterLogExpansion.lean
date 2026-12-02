import AnalyticNumberTheory.DirichletLFunctions.HorizontalLogVariation

/-! # The local-zero expansion of the Euler-normalized logarithm -/

noncomputable section

open Complex Real Set Finset

namespace AnalyticNumberTheory.DirichletLFunctions

private theorem norm_principal_log_le {z : ℂ} (hz : 1≤‖z‖) :
    ‖Complex.log z‖ ≤ Real.log ‖z‖+Real.pi := by
  have h := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
  rw [Complex.log_re,Complex.log_im,abs_of_nonneg (Real.log_nonneg hz)] at h
  exact h.trans (add_le_add le_rfl (Complex.abs_arg_le_pi z))

/-- At the right endpoint the Euler logarithm and the explicit zero logarithms
give a single-logarithm bound for the analytic remainder, uniformly in the height. -/
theorem norm_characterLogRemainder_three :
    ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ} [NeZero q], ∀ (hq : 2≤q) {χ : DirichletCharacter ℂ q}
      (hp : χ.IsPrimitive) (t : ℝ), ‖characterLogRemainder hp hq t (3+(t:ℂ)*I)‖ ≤
        C*Real.log ((q:ℝ)*(|t|+2)) := by
  obtain ⟨B,hB,HB⟩ := primitive_zero_window_multiplicity
  refine ⟨7+14*B,by positivity,?_⟩
  intro q _ hq χ hp t
  let a : ℂ := 3+(t:ℂ)*I
  let Y := (q:ℝ)*(|t|+2)
  let S := characterZeroWindow χ t 1
  let m (ρ : CriticalStripZerosL χ) := analyticOrderNatAt χ.LFunction (ρ:ℂ)
  have hY : 1≤Real.log Y := (conductor_log_bounds hq (abs_nonneg t)).1
  have har : a.re=3 := by simp [a]
  have hai : a.im=t := by simp [a]
  have hk₀ := Nat.cast_nonneg (α:=ℝ) (parityExp χ)
  have hk₁ : (parityExp χ:ℝ) ≤ 1 := by exact_mod_cast parityExp_le_one χ
  have hq₂ : (2:ℝ)≤q := by exact_mod_cast hq
  have hre : (a+(parityExp χ:ℂ)).re=3+(parityExp χ:ℝ) := by simp [har]
  have him : (a+(parityExp χ:ℂ)).im=t := by simp [hai]
  have hn : 1 ≤ ‖a+(parityExp χ:ℂ)‖ := by
    have hh := Complex.re_le_norm (a+(parityExp χ:ℂ))
    rw [hre] at hh; linarith
  have hnorm : ‖a+(parityExp χ:ℂ)‖ ≤ Y := by
    have hh := Complex.norm_le_abs_re_add_abs_im (a+(parityExp χ:ℂ))
    rw [hre,him,abs_of_nonneg (show 0≤3+(parityExp χ:ℝ) by positivity)] at hh
    dsimp only [Y]
    nlinarith only [hh,hk₁,abs_nonneg t,mul_le_mul_of_nonneg_right hq₂ (show 0≤|t|+2 by positivity)]
  have hfirst := (norm_principal_log_le hn).trans (add_le_add (Real.log_le_log (zero_lt_one.trans_le hn) hnorm) le_rfl)
  have hwin (ρ : CriticalStripZerosL χ) (hρ : ρ∈S) : ‖Complex.log (a-(ρ:ℂ))‖ ≤ 7 := by
    have hgap := mem_characterZeroWindow.mp hρ
    have hz : 1≤‖a-(ρ:ℂ)‖ := by
      have hh := Complex.re_le_norm (a-(ρ:ℂ)); rw [sub_re,har] at hh; linarith [ρ.property.2.1]
    have hz₄ : ‖a-(ρ:ℂ)‖ ≤ 4 := by
      have hh := Complex.norm_le_abs_re_add_abs_im (a-(ρ:ℂ))
      rw [sub_re,sub_im,har,hai,abs_of_nonneg (show 0≤3-(ρ:ℂ).re by linarith [ρ.property.2.1]),
        abs_sub_comm t (ρ:ℂ).im] at hh
      linarith [ρ.property.1]
    have hh := norm_principal_log_le hz
    have hl := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hz)
    linarith [Real.pi_lt_four]
  have hsum := HB hq hp t 1 zero_le_one
  norm_num only [one_pow,one_add_one_eq_two] at hsum
  change (∑ ρ ∈ S, (m ρ:ℝ)) ≤ 2*B*Real.log Y at hsum
  have hP : ‖∑ ρ ∈ S, (m ρ:ℂ)*Complex.log (a-(ρ:ℂ))‖ ≤ 7*(2*B*Real.log Y) := by
    refine (norm_sum_le ..).trans ?_
    calc ∑ ρ ∈ S, ‖(m ρ:ℂ)*Complex.log (a-(ρ:ℂ))‖ ≤ ∑ ρ ∈ S, 7*(m ρ:ℝ) := by
           apply sum_le_sum
           intro ρ hρ
           rw [norm_mul,Complex.norm_natCast,mul_comm]
           exact mul_le_mul_of_nonneg_right (hwin ρ hρ) (Nat.cast_nonneg _)
         _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left hsum (by norm_num)
  have H := Classical.choose_spec (exists_characterLogRemainder hp hq t)
  have he := (characterEulerLog_eq_principal_of_two_le χ (s:=a) (by linarith)).2
  have hT := norm_sub_le (characterEulerLog χ a) (characterPrincipalZeroLogs χ t a)
  have hlogs := norm_add_le (Complex.log (a+(parityExp χ:ℂ))) (∑ ρ ∈ S, (m ρ:ℂ)*Complex.log (a-(ρ:ℂ)))
  change ‖characterPrincipalZeroLogs χ t a‖ ≤ _ at hlogs
  change ‖Classical.choose (exists_characterLogRemainder hp hq t) a‖ ≤ (7+14*B)*Real.log Y
  rw [H.2.1]
  nlinarith only [he,hT,hlogs,hP,hfirst,hY,Real.pi_lt_four,Real.log_two_lt_d9]

/-- For every nonzero value on the closed strip −3/2 ≤ Re(s) ≤ 5/2, the
Euler-normalized logarithm equals the principal logarithms of the first trivial factor
and all nontrivial factors in the unit ordinate window up to one conductor-height logarithm. -/
theorem characterWindowLog_local_zero_expansion :
    ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ} [NeZero q], ∀ (hq : 2≤q) {χ : DirichletCharacter ℂ q}
      (hp : χ.IsPrimitive) (s : ℂ), -(3/2:ℝ)≤s.re → s.re≤5/2 → χ.LFunction s≠0 →
      Complex.exp (characterWindowLog hp hq s.im s)=χ.LFunction s ∧
      ‖characterWindowLog hp hq s.im s-characterPrincipalZeroLogs χ s.im s‖ ≤ C*Real.log ((q:ℝ)*(|s.im|+2)) := by
  obtain ⟨A,hA,HA⟩ := norm_characterLogRemainder_horizontal_sub
  obtain ⟨B,hB,HB⟩ := norm_characterLogRemainder_three
  refine ⟨5*A+B,by positivity,?_⟩
  intro q _ hq χ hp s hl hr hL
  have hU : s∈characterLogDomain s.im := by
    change -(7/4:ℝ)<s.re ∧ s.im-1<s.im ∧ s.im<s.im+1
    exact ⟨by linarith,by linarith,by linarith⟩
  refine ⟨exp_characterWindowLog hp hq hU hL,?_⟩
  let a : ℂ := 3+(s.im:ℂ)*I
  let L := Real.log ((q:ℝ)*(|s.im|+2))
  let g := characterLogRemainder hp hq s.im
  have hL₀ : 0≤L := zero_le_one.trans (conductor_log_bounds hq (abs_nonneg s.im)).1
  have hb := HB hq hp s.im
  change ‖g a‖ ≤ B*L at hb
  have h := HA hq hp s.im s.re 3 hl (by linarith) le_rfl
  rw [Complex.re_add_im] at h
  change ‖g a-g s‖ ≤ A*L*(3-s.re) at h
  have hT := norm_sub_le (g a) (g a-g s)
  rw [sub_sub_cancel] at hT
  change ‖(g s+characterPrincipalZeroLogs χ s.im s)-characterPrincipalZeroLogs χ s.im s‖ ≤ (5*A+B)*L
  rw [add_sub_cancel_right]
  nlinarith only [hT,hb,h,mul_le_mul_of_nonneg_left (show 3-s.re≤5 by linarith) (mul_nonneg hA.le hL₀)]

end AnalyticNumberTheory.DirichletLFunctions
