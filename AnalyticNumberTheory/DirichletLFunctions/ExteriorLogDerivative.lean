import AnalyticNumberTheory.DirichletLFunctions.CompletionLogDerivative
import AnalyticNumberTheory.AnalyticTools.Gamma.DigammaBounds

/-! # Uniform logarithmic derivatives outside the critical strip -/

noncomputable section

open Complex Real
open AnalyticNumberTheory.AnalyticTools.Gamma

namespace AnalyticNumberTheory.DirichletLFunctions

/-- For q ≥ 2 and x ≥ 0, the logarithm of q(x+2) absorbs absolute constants
and both component logarithms. -/
theorem conductor_log_bounds {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : 0 ≤ x) :
    let L := Real.log ((q:ℝ)*(x+2))
    1 ≤ L ∧ Real.log (q:ℝ) ≤ L ∧ Real.log (x+2) ≤ L := by
  intro L
  have hq₂ : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq₁ : (1:ℝ) ≤ q := by linarith
  have hx₂ : 2≤x+2 := by linarith
  have h₄ : 4≤(q:ℝ)*(x+2) := by nlinarith only [mul_le_mul hq₂ hx₂ (by norm_num) (by positivity : 0≤(q:ℝ))]
  have h := Real.log_le_log (by norm_num : (0:ℝ)<4) h₄
  rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at h
  norm_num at h
  exact ⟨by dsimp only [L]; linarith [Real.log_two_gt_d9],
    Real.log_le_log (by linarith) (le_mul_of_one_le_right (by positivity) (by linarith)),
    Real.log_le_log (by linarith) (le_mul_of_one_le_left (by linarith) hq₁)⟩

/-- Throughout Re(s) ≥ 2 the logarithmic derivative of the symmetric completion
costs a single logarithm, uniformly for all nonprincipal characters of level at least two. -/
theorem norm_logDeriv_characterXi_re_ge_two :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q},
      χ ≠ 1 → ∀ s : ℂ, 2 ≤ s.re → ‖logDeriv (characterXi χ) s‖ ≤ C*Real.log ((q:ℝ)*(‖s‖+2)) := by
  obtain ⟨A,hA,HA⟩ := norm_logDeriv_LFunction_re_ge_two
  refine ⟨A+7,by positivity,?_⟩
  intro q _ hq χ hn s hs
  let z := (s+(parityExp χ:ℂ))/2
  let L := Real.log ((q:ℝ)*(‖s‖+2))
  obtain ⟨hL,hqL,hsL⟩ := conductor_log_bounds hq (norm_nonneg s)
  have hk₀ := Nat.cast_nonneg (α:=ℝ) (parityExp χ)
  have hk₁ : (parityExp χ:ℝ) ≤ 1 := by exact_mod_cast parityExp_le_one χ
  have hz₁ : 1≤z.re := by
    have he : z.re=(s.re+(parityExp χ:ℝ))/2 := by simp [z]
    linarith
  have hz : ‖z‖≤‖s‖+2 := by
    have hh := norm_add_le s (parityExp χ:ℂ)
    rw [Complex.norm_natCast] at hh
    rw [show ‖z‖=‖s+(parityExp χ:ℂ)‖/2 by simp [z]]
    linarith [norm_nonneg s]
  have hlogz := Real.log_le_log (zero_lt_one.trans_le (hz₁.trans (Complex.re_le_norm z))) hz
  have hψ := norm_digamma_le_log_of_one_le_re hz₁
  have hreg := χ.LFunction_ne_zero_of_one_le_re (s:=s) (.inl hn) (by linarith)
  have hD := norm_logDeriv_characterXi_sub_LFunction hn hq hreg
  change ‖logDeriv (characterXi χ) s-logDeriv χ.LFunction s‖ ≤
    (Real.log (q:ℝ)+Real.log Real.pi+‖AnalyticTools.Gamma.digamma z‖)/2 at hD
  have hT := norm_sub_le (logDeriv (characterXi χ) s-logDeriv χ.LFunction s) (-(logDeriv χ.LFunction s))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at hT
  have hπ := Real.log_le_sub_one_of_pos Real.pi_pos
  change 1 ≤ L at hL
  change Real.log (q:ℝ) ≤ L at hqL
  change Real.log (‖s‖+2) ≤ L at hsL
  change _ ≤ (A+7)*L
  nlinarith only [hT,hD,hψ,hlogz,hqL,hsL,hL,hπ,Real.pi_lt_four,HA χ s hs,
    mul_nonneg hA.le (sub_nonneg.mpr hL)]

/-- Reflection extends the single-logarithm bound for primitive completions to
both exterior half-planes Re(s) ≤ −1 and Re(s) ≥ 2. -/
theorem norm_logDeriv_characterXi_exterior :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → ∀ s : ℂ, s.re ≤ -1 ∨ 2 ≤ s.re →
      ‖logDeriv (characterXi χ) s‖ ≤ C*Real.log ((q:ℝ)*(‖s‖+2)) := by
  obtain ⟨A,hA,HA⟩ := norm_logDeriv_characterXi_re_ge_two
  refine ⟨2*A,by positivity,?_⟩
  intro q _ hq χ hp s hs
  let Y := (q:ℝ)*(‖s‖+2)
  have hY₀ : 0 < Y := by dsimp [Y]; positivity
  have hL := (conductor_log_bounds hq (norm_nonneg s)).1
  change 1 ≤ Real.log Y at hL
  rcases hs with hs|hs
  · let u := 1-s
    have hu : 2 ≤ u.re := by change 2≤1-s.re; linarith
    have hn := isPrimitive_ne_one (isPrimitive_star hp) hq
    have hF := DirichletCharacter.completedLFunction_ne_zero_of_one_le_re (star χ) (s:=u) (.inl hn) (by linarith)
    have he := logDeriv_characterXi_reflect hp hq hF
    rw [show 1-u=s by dsimp [u]; abel] at he
    rw [he,norm_neg]
    have ht : ‖u‖≤1+‖s‖ := by simpa [u] using norm_sub_le (1:ℂ) s
    have harg : (q:ℝ)*(‖u‖+2) ≤ 2*Y := by
      dsimp only [Y]
      rw [show 2*((q:ℝ)*(‖s‖+2))=(q:ℝ)*(2*(‖s‖+2)) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg s]) (Nat.cast_nonneg q)
    have hlog := Real.log_le_log (by positivity : 0<(q:ℝ)*(‖u‖+2)) harg
    rw [Real.log_mul (by norm_num) hY₀.ne'] at hlog
    have h₂ : Real.log 2 ≤ Real.log Y := by linarith [Real.log_two_lt_d9]
    refine (HA hq hn u hu).trans ?_
    change A*Real.log ((q:ℝ)*(‖u‖+2)) ≤ 2*A*Real.log Y
    nlinarith only [mul_le_mul_of_nonneg_left (show Real.log ((q:ℝ)*(‖u‖+2)) ≤ 2*Real.log Y by linarith) hA.le]
  · refine (HA hq (isPrimitive_ne_one hp hq) s hs).trans ?_
    change A*Real.log Y ≤ 2*A*Real.log Y
    nlinarith only [mul_nonneg hA.le (zero_le_one.trans hL)]

end AnalyticNumberTheory.DirichletLFunctions
