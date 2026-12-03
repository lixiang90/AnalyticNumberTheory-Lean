import AnalyticNumberTheory.PrimeDistribution.PageModulusWindow

/-! # Effective size of the excluded conductor in a Page window -/

noncomputable section

open AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.PrimeDistribution

/-- With the original, unshifted cutoff Q, the exceptional conductor exceeds
an explicit multiple of (log Q)^2/(log log Q)^4 for log Q ≥ 3. -/
theorem page_conductor_log_fourth_bound {Q c : ℝ} {d : ℕ} {χ : DirichletCharacter ℂ d}
    (he : PageExceptionalCharacter Q c χ) (hc : 0 < c) (hc' : c ≤ 1/4) (hQ : 3 ≤ Real.log Q) :
    (Real.log Q)^2/((max 1 ((7776/Real.pi)*c))^2*(Real.log (Real.log Q))^4) ≤ d := by
  obtain ⟨hNZ,hd,hdQ,hp,hr,hn,β,hβ,hz⟩ := he
  let _ := hNZ
  have hQ₀ : 0 < Q := (Nat.cast_pos.mpr (by omega : 0 < d)).trans_le hdQ
  have hlog : 0 < Real.log Q := by linarith
  have hle := Real.log_le_log hQ₀ (show Q ≤ Q+2 by linarith)
  have hnear := (sub_le_sub_left (div_le_div_of_nonneg_left hc.le hlog hle) 1).trans hβ.1
  have hdiv : c/Real.log Q ≤ 1/2 := (div_le_iff₀ hlog).mpr (by linarith)
  have H := exceptional_conductor_pi_lower_bound hr hn (by linarith : 0 < β) hz hc hQ hnear
  rwa [show χ.conductor=d from hp] at H

/-- One positive constant works for every Q ≥ 3 in the classical eighth-power
bound. The fourth-power estimate supplies the large-Q case. -/
theorem page_conductor_log_eighth_bound {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/4) :
    ∃ k : ℝ, 0 < k ∧ ∀ {Q : ℝ} {d : ℕ} {χ : DirichletCharacter ℂ d},
      3 ≤ Q → PageExceptionalCharacter Q c χ →
        k*(Real.log Q)^2/(Real.log (Real.log Q))^8 ≤ d := by
  let M := max 1 ((7776/Real.pi)*c)
  let m := Real.log (Real.log 3)
  let k := min (1/M^2) (m^8/9)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left ..)
  have hlog₃ : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
  have hm : 0 < m := Real.log_pos hlog₃
  have hk : 0 < k := lt_min (by positivity) (by positivity)
  refine ⟨k,hk,?_⟩
  intro Q d χ hQ he
  let L := Real.log Q
  let V := Real.log L
  have hL₃ : Real.log 3 ≤ L := Real.log_le_log (by norm_num) hQ
  have hL : 0 < L := zero_lt_one.trans (hlog₃.trans_le hL₃)
  have hv : m ≤ V := Real.log_le_log (zero_lt_one.trans hlog₃) hL₃
  have hV := hm.trans_le hv
  change k*L^2/V^8 ≤ d
  by_cases hbig : 3 ≤ L
  · have hsize := page_conductor_log_fourth_bound he hc hc' hbig
    have hV₁ : 1 ≤ V := (Real.le_log_iff_exp_le hL).mpr (Real.exp_one_lt_three.le.trans hbig)
    have h48 : V^4 ≤ V^8 := pow_le_pow_right₀ hV₁ (by decide)
    calc
      _ ≤ ((1/M^2)*L^2)/V^8 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg L)) (pow_nonneg hV.le _)
      _ ≤ ((1/M^2)*L^2)/V^4 := div_le_div_of_nonneg_left (by positivity) (pow_pos hV _) h48
      _ = L^2/(M^2*V^4) := by ring
      _ ≤ _ := hsize
  · have h9 : 9*k ≤ V^8 := calc
      _ ≤ 9*(m^8/9) := mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num)
      _ = m^8 := by ring
      _ ≤ _ := pow_le_pow_left₀ hm.le hv _
    have hs : L^2 ≤ 9 := by nlinarith [sq_nonneg (3-L),mul_nonneg hL.le (sub_nonneg.mpr (le_of_not_ge hbig))]
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from le_trans (by decide : 1 ≤ 2) he.choose_spec.1)
    exact ((div_le_one (pow_pos hV _)).mpr (by linarith only [mul_le_mul_of_nonneg_left hs hk.le,h9])).trans hd

end AnalyticNumberTheory.PrimeDistribution
