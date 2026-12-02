import AnalyticNumberTheory.DirichletLFunctions.PrincipalConductorError

/-! # The second-harmonic pole for a real Dirichlet character -/

noncomputable section

open Complex Real

namespace AnalyticNumberTheory.DirichletLFunctions

/-- At a zero of a real nonprincipal character the second harmonic is
principal. Its pole at twice the zero ordinate is retained explicitly,
with a uniform error smaller than ε log(q(|t|+2)) at large conductor. -/
theorem real_character_shifted_pole_inequality {ε : ℝ} (hε : 0 < ε) :
    ∃ Y₀ : ℝ, 4 ≤ Y₀ ∧ ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q},
      IsReal χ → χ ≠ 1 → ∀ {ρ : ℂ}, ρ ∈ CriticalStripZerosL χ → Y₀ ≤ (q:ℝ)*(|ρ.im|+2) →
      ∀ {σ : ℝ}, 1 < σ → σ ≤ 2 →
      (2*Real.sqrt 2)/(σ-ρ.re) ≤ 2/(σ-1) + (2*Real.sqrt 2)*stechkinLogCoefficient*Real.log ((q:ℝ)*(|ρ.im|+2)) +
        (σ-1)/((σ-1)^2+(2*ρ.im)^2) + ε*Real.log ((q:ℝ)*(|ρ.im|+2)) := by
  obtain ⟨C,hC,H⟩ := stechkin_logDeriv_zero_or_single
  obtain ⟨D,hD,J⟩ := norm_logDeriv_LFunction_re_gt_one_le
  let a := 2*Real.sqrt 2
  have ha : 0 < a := by dsimp [a]; positivity
  let B := 2*D+a*(C+2)
  obtain ⟨V,hV,K⟩ := loglog_level_le_analytic_conductor (B:=B) (by dsimp [B]; positivity) (half_pos hε)
  obtain ⟨W,_,P⟩ := principal_logDeriv_pole_error_small (by positivity : 0 < ε/4)
  refine ⟨max V W,hV.trans (le_max_left ..),?_⟩
  intro q _ χ hr hn ρ hρ hY σ hσ hσ'
  let t := ρ.im
  let s := (σ:ℂ)+(t:ℂ)*I
  let s₂ := (σ:ℂ)+((2*t:ℝ):ℂ)*I
  let L := Real.log ((q:ℝ)*(|t|+2))
  let E := Real.log (Real.log ((q:ℝ)+2))
  let α := stechkinLogCoefficient
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hE : 0 ≤ E := Real.log_nonneg ((Real.le_log_iff_exp_le (by positivity)).mpr (by linarith [Real.exp_one_lt_d9]))
  have ⟨hL,herr⟩ := K q t ((le_max_left ..).trans hY)
  change 1 ≤ L at hL
  change B*(1+E) ≤ ε/2*L at herr
  have her₁ : 2*D+a*(2*E+C) ≤ ε/2*L := by
    dsimp only [B] at herr
    linarith only [herr,ha,mul_nonneg hD.le hE,mul_nonneg (mul_nonneg ha.le hC.le) hE]
  have hre : s₂.re=σ := by simp [s₂]
  have him : s₂.im=2*t := by simp [s₂]
  have hheight : W ≤ (q:ℝ)*(|s₂.im|+2) := by
    rw [him,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply ((le_max_right ..).trans hY).trans
    exact mul_le_mul_of_nonneg_left (by dsimp [t]; linarith [abs_nonneg ρ.im]) (Nat.cast_nonneg q)
  have hp := P q (s:=s₂) (by rw [hre]; exact hσ.le)
    (fun he => hσ.ne (by simpa only [←hre,he,one_re])) hheight
  have hlog : Real.log ((q:ℝ)*(|s₂.im|+2)) ≤ 2*L := by
    rw [him,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := Real.log_le_log (by positivity : 0<(q:ℝ)*(2*|t|+2))
      (show (q:ℝ)*(2*|t|+2) ≤ ((q:ℝ)*(|t|+2))*2 by nlinarith)
    rw [Real.log_mul (by positivity : (q:ℝ)*(|t|+2) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)] at h
    change _ ≤ L+Real.log 2 at h
    linarith only [h,hL,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hneg := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hp)
  rw [add_re] at hneg
  have hinv : ((s₂-1)⁻¹).re = (σ-1)/((σ-1)^2+(2*t)^2) := by
    rw [Complex.inv_re,Complex.normSq_apply]; simp only [sub_re,one_re,hre,sub_im,one_im,sub_zero,him,sq]
  rw [hinv] at hneg
  have her₂ : -(logDeriv (1 : DirichletCharacter ℂ q).LFunction s₂).re ≤
      (σ-1)/((σ-1)^2+(2*t)^2)+ε/2*L := by
    linarith only [hneg,mul_le_mul_of_nonneg_left hlog (show 0≤ε/4 by positivity)]
  have htr := two_sqrt_eight_one_neg_logDeriv_nonneg χ hσ t
  rw [(isReal_iff_sq_eq_one χ).mp hr] at htr
  change 0 ≤ 2*(-(logDeriv (1 : DirichletCharacter ℂ q).LFunction (σ:ℂ)).re) +
    a*(-(logDeriv χ.LFunction s).re) + (-(logDeriv (1 : DirichletCharacter ℂ q).LFunction s₂).re) at htr
  have hbase := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
    (J (1 : DirichletCharacter ℂ q) (σ:ℂ) (by simpa using hσ) (by simpa using hσ')))
  change -(logDeriv (1 : DirichletCharacter ℂ q).LFunction (σ:ℂ)).re ≤ 1/(σ-1)+D at hbase
  have hχ := (H hn).2 hρ hσ
  change -(logDeriv χ.LFunction s).re ≤ α*L-1/(σ-ρ.re)+2*E+C at hχ
  have hχ' := mul_le_mul_of_nonneg_left hχ ha.le
  change a/(σ-ρ.re) ≤ 2/(σ-1)+a*α*L+(σ-1)/((σ-1)^2+(2*t)^2)+ε*L
  simp only [div_eq_mul_inv,one_mul] at hbase hχ' her₂ ⊢
  linarith only [htr,hbase,hχ',her₁,her₂]

end AnalyticNumberTheory.DirichletLFunctions
