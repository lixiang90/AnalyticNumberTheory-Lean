import AnalyticNumberTheory.DirichletLFunctions.ZeroCounting

/-! # Character zero counts on height intervals -/

noncomputable section

open Complex Real Set Finset

namespace AnalyticNumberTheory.DirichletLFunctions

/-- On every sufficiently long interval of sufficiently large heights the
increase in the symmetric count is at least H log(f T)/(4π), with absolute
thresholds. The conductor f also covers imprimitive and principal characters. -/
theorem zeroCountL_interval_lower :
    ∃ T₀ H₀ : ℝ, 2≤T₀ ∧ 0<H₀ ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      {T H : ℝ}, T₀≤T → H₀≤H →
      H/(4*Real.pi)*Real.log ((χ.conductor:ℝ)*T) ≤
        (zeroCountL χ (T+H):ℝ)-(zeroCountL χ T:ℝ) := by
  obtain ⟨C,hC,HC⟩ := zeroCountL_riemannVonMangoldt_uniform
  let D := 2*Real.pi*Real.exp 1
  have hD : 0<D := by dsimp [D]; positivity
  refine ⟨max 2 (max (D^2) (C*Real.pi)),8*Real.pi*(C+1),le_max_left _ _,by positivity,?_⟩
  intro q _ χ T H hT hH
  let f : ℝ := χ.conductor
  have hf : 1≤f := by dsimp [f]; exact_mod_cast conductor_pos χ
  have hT₂ : 2≤T := (le_max_left ..).trans hT
  have hT₀ : 0<T := by linarith
  have hH₀ : 0<H := lt_of_lt_of_le (by positivity) hH
  have hU : 2≤T+H := by linarith
  have hfT : 0<f*T := mul_pos (by linarith) hT₀
  have hTU : T≤T+H := by linarith
  let L := Real.log (f*T)
  let R := Real.log ((T+H)/T)
  have hL : 0≤L := Real.log_nonneg (le_trans (by linarith : 1≤T) (le_mul_of_one_le_left hT₀.le hf))
  have hR : 0≤R := Real.log_nonneg ((one_le_div hT₀).mpr hTU)
  have hlog : Real.log (f*(T+H))=L+R := by
    rw [show f*(T+H)=(f*T)*((T+H)/T) by field_simp,Real.log_mul hfT.ne' (by positivity)]
  have hlo : L/2≤L-Real.log D := by
    have hD' : D^2≤T := ((le_max_left ..).trans (le_max_right ..)).trans hT
    have h := Real.log_le_log (sq_pos_of_pos hD) (hD'.trans (le_mul_of_one_le_left hT₀.le hf))
    rw [Real.log_pow] at h
    norm_num at h
    dsimp only [L]
    linarith
  have h₁ := (abs_le.mp (HC χ (T+H) hU)).1
  have h₂ := (abs_le.mp (HC χ T hT₂)).2
  change -(C*Real.log (f*(T+H))) ≤ (zeroCountL χ (T+H):ℝ)-(T+H)/Real.pi*Real.log (f*(T+H)/D) at h₁
  change (zeroCountL χ T:ℝ)-T/Real.pi*Real.log (f*T/D) ≤ C*L at h₂
  rw [Real.log_div (by positivity) hD.ne',hlog] at h₁
  rw [Real.log_div hfT.ne' hD.ne'] at h₂
  change (zeroCountL χ T:ℝ)-T/Real.pi*(L-Real.log D)≤C*L at h₂
  have hcost : 2*C≤H/(4*Real.pi) := (le_div_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])
  have hcost' : C≤(T+H)/Real.pi := (le_div_iff₀ Real.pi_pos).mpr
    (((le_max_right (D^2) (C*Real.pi)).trans ((le_max_right ..).trans hT)).trans hTU)
  have hm := mul_le_mul_of_nonneg_left hlo (div_nonneg hH₀.le Real.pi_pos.le)
  have he := mul_le_mul_of_nonneg_right hcost hL
  have he' := mul_le_mul_of_nonneg_right hcost' hR
  change H/(4*Real.pi)*L≤_
  simp only [div_eq_mul_inv,mul_inv_rev] at h₁ h₂ hm he he' ⊢
  linarith only [h₁,h₂,hm,he,he']

/-- A universal height increment suffices to locate a nontrivial zero of every
Dirichlet L-function by absolute ordinate, for all sufficiently large starting heights. -/
theorem exists_zero_in_uniform_height_interval :
    ∃ T₀ H₀ : ℝ, 2≤T₀ ∧ 0<H₀ ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      {T : ℝ}, T₀≤T → ∃ ρ ∈ CriticalStripZerosL χ, T < |ρ.im| ∧ |ρ.im| ≤ T+H₀ := by
  obtain ⟨T₀,H₀,hT₀,hH₀,h⟩ := zeroCountL_interval_lower
  refine ⟨T₀,H₀,hT₀,hH₀,fun {q} _ χ T hT => ?_⟩
  have hf : 1≤(χ.conductor:ℝ) := by exact_mod_cast conductor_pos χ
  have ht : 1<T := lt_of_lt_of_le (by norm_num) (hT₀.trans hT)
  have hlog : 0<Real.log ((χ.conductor:ℝ)*T) :=
    Real.log_pos (ht.trans_le (le_mul_of_one_le_left (by linarith) hf))
  have hpos : 0<(zeroCountL χ (T+H₀):ℝ)-(zeroCountL χ T:ℝ) := lt_of_lt_of_le (by positivity) (h χ hT le_rfl)
  by_contra! hno
  have hsub : criticalStripZeroFinset χ (-(T+H₀)) (T+H₀) ⊆ criticalStripZeroFinset χ (-T) T := by
    intro ρ hρ
    obtain ⟨h₁,h₂,hl,hu,hL⟩ := (mem_criticalStripZeroFinset χ).mp hρ
    have ha := abs_le.mpr ⟨hl,hu⟩
    have hb : |ρ.im|≤T := le_of_not_gt fun hb => (ha.not_gt (hno ρ ⟨h₁,h₂,hL⟩ hb))
    exact (mem_criticalStripZeroFinset χ).mpr ⟨h₁,h₂,(abs_le.mp hb).1,(abs_le.mp hb).2,hL⟩
  have hle : zeroCountL χ (T+H₀)≤zeroCountL χ T := sum_le_sum_of_subset hsub
  exact (not_le_of_gt (sub_pos.mp hpos)) (by exact_mod_cast hle)

end AnalyticNumberTheory.DirichletLFunctions
