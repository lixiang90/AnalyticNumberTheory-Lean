import AnalyticNumberTheory.DirichletLFunctions.ZeroCounting

/-! # Divergence of the reciprocal sum of character zeros

The zero-counting formula makes N(T)/T unbounded for every fixed character.
Every zero counted up to height T has modulus at most T+1, which also proves
divergence of the sum of reciprocal moduli, counted with multiplicity.
-/

noncomputable section

open Real Complex Set Finset Filter

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

/-- For every fixed character the multiplicity-weighted number of nontrivial zeros per
unit height tends to infinity. -/
theorem tendsto_zeroCountL_div_height (χ : DirichletCharacter ℂ q) :
    Tendsto (fun T : ℝ => (zeroCountL χ T:ℝ)/T) atTop atTop := by
  obtain ⟨C,hC,HC⟩ := zeroCountL_riemannVonMangoldt χ
  let d : ℝ := χ.conductor
  let K := 2*Real.pi*Real.exp 1
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hK : 0 < K := by dsimp [K]; positivity
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [eventually_ge_atTop (max 2 (K*Real.exp (Real.pi*(M+C*d))/d))] with T hT
  have hT2 := (le_max_left ..).trans hT
  have hT0 : 0 < T := by linarith
  have he := (div_le_iff₀ hd).mp ((le_max_right ..).trans hT)
  have hl : Real.pi*(M+C*d) ≤ Real.log (d*T/K) := (Real.le_log_iff_exp_le (by positivity)).mpr
    ((le_div_iff₀ hK).mpr (by linarith only [he]))
  have h := (abs_le.mp (HC T hT2)).1
  change -(C*Real.log (d*T)) ≤ (zeroCountL χ T:ℝ)-(T/Real.pi)*Real.log (d*T/K) at h
  have hr := mul_le_mul_of_nonneg_left (Real.log_le_self (mul_nonneg hd.le hT0.le)) hC
  have hmain := mul_le_mul_of_nonneg_left hl (div_nonneg hT0.le Real.pi_pos.le)
  have hmain' : T*(M+C*d) ≤ (T/Real.pi)*Real.log (d*T/K) := by
    convert hmain using 1
    field_simp [Real.pi_ne_zero]
  apply (le_div_iff₀ hT0).mpr
  nlinarith only [hmain',hr,h]

/-- Every Dirichlet L-function has infinitely many distinct zeros strictly inside the critical strip. -/
theorem infinite_criticalStripZerosL (χ : DirichletCharacter ℂ q) : (CriticalStripZerosL χ).Infinite := by
  classical
  intro hfin
  let S := hfin.toFinset
  let B := ∑ ρ ∈ S, analyticOrderNatAt χ.LFunction ρ
  obtain ⟨T,hT,H⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_zeroCountL_div_height χ).eventually_gt_atTop (B:ℝ))).exists
  have hsub : criticalStripZeroFinset χ (-T) T ⊆ S := by
    intro z hz
    obtain ⟨hz0,hz1,_,_,hl⟩ := (mem_criticalStripZeroFinset χ).mp hz
    exact hfin.mem_toFinset.mpr ⟨hz0,hz1,hl⟩
  have hb : zeroCountL χ T ≤ B := sum_le_sum_of_subset hsub
  exact H.not_ge ((div_le_self (Nat.cast_nonneg _) hT).trans (by exact_mod_cast hb))

/-- The sum of reciprocal moduli over all nontrivial zeros up to height T tends to infinity.
Each term is weighted by the analytic order, and both signs of the height are included. -/
theorem tendsto_sum_criticalStripZerosL_inv_norm (χ : DirichletCharacter ℂ q) :
    Tendsto (fun T : ℝ => ∑ ρ ∈ criticalStripZeroFinset χ (-T) T,
      (analyticOrderNatAt χ.LFunction ρ:ℝ)/‖ρ‖) atTop atTop := by
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_zeroCountL_div_height χ).eventually_ge_atTop (2*M)] with T hT hN
  have hT0 := zero_lt_one.trans_le hT
  have hpoint (ρ : ℂ) (hρ : ρ ∈ criticalStripZeroFinset χ (-T) T) :
      (analyticOrderNatAt χ.LFunction ρ:ℝ)/(2*T) ≤ (analyticOrderNatAt χ.LFunction ρ:ℝ)/‖ρ‖ := by
    obtain ⟨h0,h1,hlo,hhi,_⟩ := (mem_criticalStripZeroFinset χ).mp hρ
    have hρ0 : 0 < ‖ρ‖ := norm_pos_iff.mpr (by intro e; simp [e] at h0)
    have hm := Complex.norm_le_abs_re_add_abs_im ρ
    rw [abs_of_pos h0] at hm
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hρ0 (by linarith [abs_le.mpr ⟨hlo,hhi⟩])
  have hsum := sum_le_sum hpoint
  rw [←sum_div,←Nat.cast_sum] at hsum
  have hN' := (le_div_iff₀ hT0).mp hN
  have hh : M ≤ (zeroCountL χ T:ℝ)/(2*T) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hN'])
  exact hh.trans hsum

end AnalyticNumberTheory.DirichletLFunctions
