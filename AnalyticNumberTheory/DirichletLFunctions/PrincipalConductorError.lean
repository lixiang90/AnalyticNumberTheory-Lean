import AnalyticNumberTheory.DirichletLFunctions.PrincipalLogDerivative
import AnalyticNumberTheory.DirichletLFunctions.ExplicitComplexZeroFree

/-! # Uniform decay of the principal pole error relative to the conductor logarithm -/

noncomputable section

open Complex Real Filter

namespace AnalyticNumberTheory.DirichletLFunctions

/-- After its pole is subtracted the principal logarithmic derivative is
o(log(q(|t|+2))) uniformly in the level and in the closed half-plane
Re s ≥ 1 away from s = 1. -/
theorem principal_logDeriv_pole_error_small {ε : ℝ} (hε : 0 < ε) :
    ∃ Y₀ : ℝ, 4 ≤ Y₀ ∧ ∀ (q : ℕ) [NeZero q] {s : ℂ}, 1 ≤ s.re → s ≠ 1 →
      Y₀ ≤ (q:ℝ)*(|s.im|+2) →
      ‖logDeriv (1 : DirichletCharacter ℂ q).LFunction s + (s-1)⁻¹‖ ≤ ε*Real.log ((q:ℝ)*(|s.im|+2)) := by
  obtain ⟨C,hC,H⟩ := principal_logDeriv_remainder_le
  have htend : Tendsto (fun u : ℝ => Real.log (Real.log (u+3))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop (3:ℝ) tendsto_id))
  obtain ⟨U,hU⟩ := eventually_atTop.mp (htend.eventually_ge_atTop (4*C/ε))
  let T := max 4 U
  have hT : 4 ≤ T := le_max_left ..
  have hp : 0 < Real.log (Real.log 3) := Real.log_pos ((Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9]))
  let K := C*Real.log (T+3)/Real.log (Real.log 3)
  have hK : 0 ≤ K := div_nonneg (mul_nonneg hC.le (Real.log_nonneg (by linarith))) hp.le
  let B := 2+K
  obtain ⟨Y₀,hY₀,J⟩ := loglog_level_le_analytic_conductor (B:=B) (by dsimp [B]; linarith) (half_pos hε)
  refine ⟨Y₀,hY₀,?_⟩
  intro q _ s hs hn hY
  let u := |s.im|
  let L := Real.log ((q:ℝ)*(u+2))
  let E := Real.log (Real.log ((q:ℝ)+2))
  let X := Real.log (u+3)
  have hu : 0 ≤ u := abs_nonneg _
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hX : 1 < X := (Real.lt_log_iff_exp_lt (by positivity)).mpr (by linarith [Real.exp_one_lt_d9])
  have hE : 0 ≤ E := Real.log_nonneg ((Real.le_log_iff_exp_le (by positivity)).mpr (by linarith [Real.exp_one_lt_d9]))
  obtain ⟨hL,hsmall⟩ := J q s.im hY
  change 1 ≤ L at hL
  change B*(1+E) ≤ ε/2*L at hsmall
  have hmain := H q hs hn
  change _ ≤ 2*E + C*X/Real.log X at hmain
  change _ ≤ ε*L
  have hfirst : 2*E + K ≤ ε/2*L := by dsimp only [B] at hsmall; linarith only [hsmall,mul_nonneg hK hE]
  by_cases ht : u ≤ T
  · have hmax : X ≤ Real.log (T+3) := Real.log_le_log (by positivity) (by linarith)
    have hmin := Real.log_le_log (Real.log_pos (by norm_num : (1:ℝ)<3))
      (Real.log_le_log (by norm_num : (0:ℝ)<3) (by linarith : 3≤u+3))
    have hb : C*X/Real.log X ≤ K := div_le_div₀ (by dsimp [T]; positivity [Real.log_nonneg (by linarith : 1≤T+3)])
      (mul_le_mul_of_nonneg_left hmax hC.le) hp hmin
    linarith only [hmain,hb,hfirst,mul_nonneg hε.le (show 0≤L by linarith)]
  · have hlarge : 4*C/ε ≤ Real.log X := hU u ((le_max_right ..).trans (le_of_not_ge ht))
    have hA : C/Real.log X ≤ ε/4 := (div_le_iff₀ (Real.log_pos hX)).mpr (by linarith only [(div_le_iff₀ hε).mp hlarge])
    have hX₂ : X ≤ 2*L := by
      have harg : u+3 ≤ ((q:ℝ)*(u+2))*2 := by nlinarith only [hu,hq,mul_le_mul_of_nonneg_right hq (show 0≤u+2 by linarith)]
      have h := Real.log_le_log (by positivity : 0<u+3) harg
      rw [Real.log_mul (by positivity) (by norm_num)] at h
      change X ≤ L+Real.log 2 at h
      linarith only [h,hL,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hsecond : C*X/Real.log X ≤ ε/2*L := by
      calc
        _ = (C/Real.log X)*X := by ring
        _ ≤ (ε/4)*(2*L) := mul_le_mul hA hX₂ (zero_lt_one.trans hX).le (by positivity)
        _ = _ := by ring
    linarith only [hmain,hfirst,hsecond,hK]

end AnalyticNumberTheory.DirichletLFunctions
