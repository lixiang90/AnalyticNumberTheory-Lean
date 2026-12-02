import AnalyticNumberTheory.DirichletLFunctions.PoissonZeroMass

/-! # Character zeros outside a height window -/

noncomputable section

open Complex Real Set

namespace AnalyticNumberTheory.DirichletLFunctions

/-- Outside a window of radius r, the sum of the inverse squares of the ordinate
differences is at most (1+r²)/r² times an absolute multiple of the conductor-height
logarithm. Zeros are counted with their analytic multiplicities. -/
theorem primitive_zero_inverse_square_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → ∀ t : ℝ, ∀ r : ℝ, 0 < r →
      let g := fun ρ : CriticalStripZerosL χ => if r ≤ |(ρ:ℂ).im-t|
        then (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℝ)/((ρ:ℂ).im-t)^2 else 0
      Summable g ∧ (∑' ρ, g ρ) ≤ ((1+r^2)/r^2)*C*Real.log ((q:ℝ)*(|t|+2)) := by
  obtain ⟨C,hC,HC⟩ := primitive_zero_ordinate_weight_bound
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hp t r hr g
  let f := fun ρ : CriticalStripZerosL χ => (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℝ)/(1+((ρ:ℂ).im-t)^2)
  let K := (1+r^2)/r^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨hf,hF⟩ := HC hq hp t
  change Summable f at hf
  have hcmp (ρ : CriticalStripZerosL χ) : g ρ ≤ K*f ρ := by
    let u := (ρ:ℂ).im-t
    let m : ℝ := analyticOrderNatAt χ.LFunction (ρ:ℂ)
    have hm : 0 ≤ m := Nat.cast_nonneg _
    change (if r ≤ |u| then m/u^2 else 0) ≤ K*(m/(1+u^2))
    split_ifs with h
    · have hs : r^2 ≤ u^2 := (pow_le_pow_left₀ hr.le h 2).trans_eq (sq_abs u)
      have hu : 0 < u^2 := (sq_pos_of_pos hr).trans_le hs
      dsimp only [K]
      rw [div_mul_div_comm,div_le_div_iff₀ hu (by positivity)]
      nlinarith only [mul_nonneg hm (sub_nonneg.mpr hs)]
    · positivity
  have hg : Summable g := Summable.of_nonneg_of_le (fun ρ => by
    dsimp only [g]; split_ifs <;> positivity) hcmp (hf.mul_left K)
  refine ⟨hg,(hg.tsum_le_tsum hcmp (hf.mul_left K)).trans ?_⟩
  rw [tsum_mul_left,mul_assoc]
  exact mul_le_mul_of_nonneg_left hF hK

/-- A unit radius gives a uniform estimate for every real height with the same
absolute constant, independently of the modulus and character. -/
theorem primitive_zero_unit_inverse_square_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → ∀ t : ℝ,
      let g := fun ρ : CriticalStripZerosL χ => if 1 ≤ |(ρ:ℂ).im-t|
        then (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℝ)/((ρ:ℂ).im-t)^2 else 0
      Summable g ∧ (∑' ρ, g ρ) ≤ C*Real.log ((q:ℝ)*(|t|+2)) := by
  obtain ⟨C,hC,HC⟩ := primitive_zero_inverse_square_tail
  refine ⟨2*C,by positivity,?_⟩
  intro q _ hq χ hp t
  convert HC hq hp t 1 (by norm_num) using 1
  norm_num

end AnalyticNumberTheory.DirichletLFunctions
