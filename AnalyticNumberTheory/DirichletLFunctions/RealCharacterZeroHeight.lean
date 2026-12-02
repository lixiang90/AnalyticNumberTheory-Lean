import AnalyticNumberTheory.DirichletLFunctions.ShiftedPrincipalPole

/-! # The height of a near-one zero of a real character -/

noncomputable section

open Complex Real

namespace AnalyticNumberTheory.DirichletLFunctions

/-- Beyond the scaled ordinate 3/5 the twice-shifted principal pole costs
at most a quarter of the conductor logarithm at the test point. -/
private theorem shifted_pole_le_quarter {L t : ℝ} (hL : 0 < L) (ht : 3/5 ≤ |t| * L) :
    ((7/20)/L) / (((7/20)/L)^2+(2*t)^2) ≤ L/4 := by
  let u : ℝ := 7/20
  have habs : 6/5 ≤ |2*t*L| := by rw [abs_mul,abs_mul,abs_of_pos hL,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤6/5) habs 2
  rw [sq_abs] at hsq
  have hp : 0 < u^2+(2*t*L)^2 := by dsimp only [u]; positivity
  have h : u/(u^2+(2*t*L)^2) ≤ 1/4 := (div_le_iff₀ hp).mpr (by dsimp only [u]; linarith only [hsq])
  calc
    _ = L*(u/(u^2+(2*t*L)^2)) := by dsimp only [u]; field_simp
    _ ≤ L*(1/4) := mul_le_mul_of_nonneg_left h hL.le
    _ = _ := by ring

private theorem real_character_test_constants :
    2/(7/20:ℝ) + (2*Real.sqrt 2)*stechkinLogCoefficient + 1/4 + 1/1000 <
      (2*Real.sqrt 2)/(7/20+67/1000) := by
  have hlo : (141/100 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hhi : Real.sqrt 2 ≤ (142/100:ℝ) := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hp : (2*Real.sqrt 2)*stechkinLogCoefficient ≤ (284/100)*(553/2000:ℝ) :=
    (mul_le_mul_of_nonneg_left stechkinLogCoefficient_le (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hhi]) (by norm_num))
  calc
    _ ≤ 2/(7/20:ℝ)+(284/100)*(553/2000)+1/4+1/1000 := by linarith only [hp]
    _ < (282/100:ℝ)/(7/20+67/1000) := by norm_num
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hlo]) (by norm_num)

/-- A zero of a real nonprincipal character inside the explicit 67/1000
strip must have scaled ordinate less than 3/5 once the analytic conductor
is large. The bound includes the horizontal boundary of the strip. -/
theorem real_character_near_one_zero_height :
    ∃ Y₀ : ℝ, 4 ≤ Y₀ ∧ ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}, IsReal χ → χ ≠ 1 →
      ∀ {ρ : ℂ}, ρ ∈ CriticalStripZerosL χ → Y₀ ≤ (q:ℝ)*(|ρ.im|+2) →
      1-(67/1000)/Real.log ((q:ℝ)*(|ρ.im|+2)) ≤ ρ.re → |ρ.im| * Real.log ((q:ℝ)*(|ρ.im|+2)) < 3/5 := by
  obtain ⟨Y₀,hY₀,H⟩ := real_character_shifted_pole_inequality (by norm_num : (0:ℝ)<1/1000)
  refine ⟨Y₀,hY₀,?_⟩
  intro q _ χ hr hn ρ hρ hY hβ
  let L := Real.log ((q:ℝ)*(|ρ.im|+2))
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le (by linarith only [hY,hY₀] : 0 < (q:ℝ)*(|ρ.im|+2))).mpr (by linarith [Real.exp_one_lt_d9])
  have hLp : 0 < L := by linarith
  let u : ℝ := 7/20
  let c : ℝ := 67/1000
  let a := 2*Real.sqrt 2
  let σ := 1+u/L
  have hu : 0 < u := by norm_num [u]
  have hσ : 1 < σ := by dsimp only [σ]; linarith [div_pos hu hLp]
  have hσ' : σ ≤ 2 := by
    have h : u/L ≤ 1 := (div_le_iff₀ hLp).mpr (by dsimp only [u]; linarith)
    dsimp only [σ]; linarith
  have hs' : σ-1=u/L := by dsimp only [σ]; ring
  change 1-c/L ≤ ρ.re at hβ
  have hden : σ-ρ.re ≤ (u+c)/L := by rw [add_div]; dsimp only [σ]; linarith only [hβ]
  have hlow : a/(u+c)*L ≤ a/(σ-ρ.re) := by
    calc
      _ = a/((u+c)/L) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by dsimp [a]; positivity) (by linarith only [hρ.2.1,hσ]) hden
  by_contra! ht
  have hpole := shifted_pole_le_quarter (t:=ρ.im) hLp ht
  have h := H hr hn hρ hY hσ hσ'
  rw [hs'] at h
  have hid : 2/(u/L)=2/u*L := by field_simp
  rw [hid] at h
  change a/(σ-ρ.re) ≤ 2/u*L+a*stechkinLogCoefficient*L+(u/L)/((u/L)^2+(2*ρ.im)^2)+1/1000*L at h
  change (u/L)/((u/L)^2+(2*ρ.im)^2) ≤ L/4 at hpole
  have hnum : 2/u+a*stechkinLogCoefficient+1/4+1/1000 < a/(u+c) := real_character_test_constants
  linarith only [h,hlow,hpole,mul_lt_mul_of_pos_right hnum hLp]

end AnalyticNumberTheory.DirichletLFunctions
