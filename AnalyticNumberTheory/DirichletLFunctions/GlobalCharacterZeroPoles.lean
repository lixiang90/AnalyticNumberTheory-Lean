import AnalyticNumberTheory.DirichletLFunctions.LocalCharacterZeroPoles
import AnalyticNumberTheory.DirichletLFunctions.ExteriorLogDerivative

/-! # A global unit-window pole expansion of the symmetric completion -/

noncomputable section

open Complex Real Finset

namespace AnalyticNumberTheory.DirichletLFunctions

/-- The total multiplicity in any closed ordinate window of radius r is bounded
by (1+r²) times one conductor-height logarithm. -/
theorem primitive_zero_window_multiplicity :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → ∀ t r : ℝ, 0 ≤ r →
      (∑ ρ ∈ characterZeroWindow χ t r, (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℝ)) ≤
        (1+r^2)*C*Real.log ((q:ℝ)*(|t|+2)) := by
  obtain ⟨C,hC,HC⟩ := primitive_zero_ordinate_weight_bound
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hp t r hr
  let S := characterZeroWindow χ t r
  let m (ρ : CriticalStripZerosL χ) : ℝ := analyticOrderNatAt χ.LFunction (ρ:ℂ)
  let f (ρ : CriticalStripZerosL χ) := m ρ/(1+((ρ:ℂ).im-t)^2)
  obtain ⟨hf,hF⟩ := HC hq hp t
  change Summable f at hf
  calc ∑ ρ ∈ S, m ρ ≤ ∑ ρ ∈ S, (1+r^2)*f ρ := by
         apply sum_le_sum
         intro ρ hρ
         have hh := pow_le_pow_left₀ (abs_nonneg ((ρ:ℂ).im-t)) (mem_characterZeroWindow.mp hρ) 2
         rw [sq_abs] at hh
         dsimp only [f]
         rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
         nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤m ρ from Nat.cast_nonneg _)]
       _ ≤ (1+r^2)*(∑' ρ, f ρ) := by
         rw [←mul_sum]
         exact mul_le_mul_of_nonneg_left (hf.sum_le_tsum S (fun ρ _ => by dsimp [f,m]; positivity)) (by positivity)
       _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hF (by positivity)

/-- Subtracting the finite simple poles with |Im(ρ)−Im(s)| ≤ 1 leaves a single
logarithm throughout the complex plane. The absolute constant is independent of the
primitive character, its modulus, the real part and the height. -/
theorem exists_characterXi_global_zero_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → ∀ s : ℂ, characterXi χ s ≠ 0 →
      ‖logDeriv (characterXi χ) s - ∑ ρ ∈ characterZeroWindow χ s.im 1,
        (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℂ)*(s-(ρ:ℂ))⁻¹‖ ≤ C*Real.log ((q:ℝ)*(‖s‖+2)) := by
  obtain ⟨A,hA,HA⟩ := exists_characterXi_local_zero_bound
  obtain ⟨B,hB,HB⟩ := norm_logDeriv_characterXi_exterior
  obtain ⟨D,hD,HD⟩ := primitive_zero_window_multiplicity
  refine ⟨4*A+B+2*D,by positivity,?_⟩
  intro q _ hq χ hp s hs
  let S := characterZeroWindow χ s.im 1
  let M (ρ : CriticalStripZerosL χ) := (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℂ)*(s-(ρ:ℂ))⁻¹
  let L := Real.log ((q:ℝ)*(‖s‖+2))
  let T := Real.log ((q:ℝ)*(|s.im|+2))
  have hL : 0 ≤ L := zero_le_one.trans (conductor_log_bounds hq (norm_nonneg s)).1
  have hT : 0 ≤ T := zero_le_one.trans (conductor_log_bounds hq (abs_nonneg s.im)).1
  have hTL : T ≤ L := Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left
    (add_le_add (Complex.abs_im_le_norm s) le_rfl) (Nat.cast_nonneg q))
  change ‖logDeriv (characterXi χ) s - ∑ ρ ∈ S, M ρ‖ ≤ (4*A+B+2*D)*L
  by_cases he : s.re ≤ -1 ∨ 2 ≤ s.re
  · have hb := HB hq hp s he
    change ‖logDeriv (characterXi χ) s‖ ≤ B*L at hb
    have hm := HD hq hp s.im 1 zero_le_one
    norm_num only [one_pow,one_add_one_eq_two] at hm
    change (∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℝ)) ≤ 2*D*T at hm
    have hd (ρ : CriticalStripZerosL χ) : 1 ≤ ‖s-(ρ:ℂ)‖ := by
      rcases he with he|he
      · have hh := Complex.re_le_norm ((ρ:ℂ)-s)
        rw [sub_re,norm_sub_rev] at hh; linarith [ρ.property.1]
      · have hh := Complex.re_le_norm (s-(ρ:ℂ))
        rw [sub_re] at hh; linarith [ρ.property.2.1]
    have hM : ‖∑ ρ ∈ S, M ρ‖ ≤ 2*D*T := by
      refine (norm_sum_le ..).trans ((sum_le_sum ?_).trans hm)
      intro ρ _
      dsimp only [M]
      rw [norm_mul,Complex.norm_natCast,norm_inv]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (inv_le_one_of_one_le₀ (hd ρ))
    refine (norm_sub_le _ _).trans ?_
    nlinarith only [hb,hM,mul_le_mul_of_nonneg_left hTL (by positivity : 0≤2*D),mul_nonneg hA.le hL]
  · push Not at he
    have hab : |s.re-2| ≤ 3 := abs_le.mpr ⟨by linarith [he.1],by linarith [he.2]⟩
    have hh := HA hq hp s hs
    change ‖logDeriv (characterXi χ) s - ∑ ρ ∈ S, M ρ‖ ≤ A*(1+|s.re-2|)*T at hh
    refine hh.trans ?_
    calc A*(1+|s.re-2|)*T ≤ (4*A)*L := by
           apply mul_le_mul _ hTL hT (by positivity)
           nlinarith only [mul_le_mul_of_nonneg_left hab hA.le]
         _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hL

end AnalyticNumberTheory.DirichletLFunctions
