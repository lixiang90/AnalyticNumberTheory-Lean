import AnalyticNumberTheory.PrimeDistribution.SharpCharacterHeight

/-! # Varying both endpoints of a sharp zero sum within one height interval -/

noncomputable section

open Complex Set
open AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.PrimeDistribution

/-- Any pair of symmetric truncation heights from the same unit interval gives the
same uniform zero-sum error bound, irrespective of which height is larger. -/
theorem norm_sharpCharacterZeroSum_sub_in_unit_interval {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hn : χ ≠ 1) {x a T U : ℝ} (hx : 1 ≤ x) (ha : 0 < a)
    (hT : T ∈ Icc a (a+1)) (hU : U ∈ Icc a (a+1)) :
    ‖sharpCharacterZeroSum χ x U - sharpCharacterZeroSum χ x T‖ ≤
      (x/a)*(3*jensenUnitZeroDensityConst*Real.log ((q : ℝ)*(a+3))) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hx₀ := zero_le_one.trans hx
  have hJ : 0 ≤ 3*jensenUnitZeroDensityConst := mul_nonneg (by norm_num) jensenUnitZeroDensityConst_pos.le
  have hbound {s t : ℝ} (hs : s ∈ Icc a (a+1)) (ht : t ∈ Icc a (a+1)) (hst : s ≤ t) :
      ‖sharpCharacterZeroSum χ x t - sharpCharacterZeroSum χ x s‖ ≤
        (x/a)*(3*jensenUnitZeroDensityConst*Real.log ((q : ℝ)*(a+3))) := by
    have hs₀ := ha.trans_le hs.1
    have hlog₀ := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq
      (by linarith : 1 ≤ s+2))
    have hlog : Real.log ((q : ℝ)*(s+2)) ≤ Real.log ((q : ℝ)*(a+3)) := by
      apply Real.log_le_log (mul_pos (by linarith) (by linarith))
      exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) (Nat.cast_nonneg q)
    exact (norm_sharpCharacterZeroSum_sub_height hn hx hs₀ hst (by linarith [ht.2,hs.1])).trans
      (mul_le_mul (div_le_div_of_nonneg_left hx₀ ha hs.1) (mul_le_mul_of_nonneg_left hlog hJ)
        (mul_nonneg hJ hlog₀) (div_nonneg hx₀ ha.le))
  rcases le_total T U with h | h
  · exact hbound hT hU h
  · rw [norm_sub_rev]
    exact hbound hU hT h

end AnalyticNumberTheory.PrimeDistribution
