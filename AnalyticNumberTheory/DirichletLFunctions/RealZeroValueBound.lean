import AnalyticNumberTheory.DirichletLFunctions.ZeroFreeRegion

/-! # An explicit comparison between a real zero and the value at one -/

noncomputable section

open Complex Set

namespace AnalyticNumberTheory.DirichletLFunctions

/-- A real zero bounds the value at one by 72 times the square of the
level logarithm times the distance from one, including for nonreal characters. -/
theorem norm_LFunction_one_le_real_zero_gap_explicit {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {β : ℝ} (hz : χ.LFunction (β : ℂ) = 0) :
    ‖χ.LFunction 1‖ ≤ 72 * (Real.log ((q : ℝ)+2))^2 * (1-β) := by
  have hq := three_le_level_of_ne_one hχ
  let L := Real.log ((q : ℝ)+2)
  have hL : 0 < L := Real.log_pos (by linarith only [Nat.cast_nonneg (α := ℝ) q])
  have hβ : β < 1 := lt_of_not_ge fun h => χ.LFunction_ne_zero_of_one_le_re (.inl hχ) h hz
  by_cases hnear : 1-1/(4*L) ≤ β
  · let g (t : ℝ) := χ.LFunction (t:ℂ)
    have hg (t : ℝ) : HasDerivAt g (deriv χ.LFunction (t:ℂ)) t :=
      (DirichletCharacter.differentiable_LFunction hχ _).hasDerivAt.comp_ofReal
    have hm := (convex_Icc (1-1/(4*L)) 1).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (hg t).differentiableAt)
      (fun t ht => by rw [(hg t).deriv]; exact norm_deriv_LFunction_near_one_explicit (by omega) hχ t ht.1 ht.2)
      (x:=β) (y:=1) ⟨hnear,hβ.le⟩ ⟨sub_le_self _ (by positivity),le_rfl⟩
    simpa only [g,hz,sub_zero,Complex.ofReal_one,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hβ)] using hm
  · have hgap : 1/(4*L) ≤ 1-β := by linarith only [hnear]
    calc
      _ ≤ 2*L := norm_LFunction_one_le hχ
      _ = 8*L^2*(1/(4*L)) := by field_simp; ring
      _ ≤ 8*L^2*(1-β) := mul_le_mul_of_nonneg_left hgap (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (8:ℝ) ≤ 72)
        (sq_nonneg _)) (sub_nonneg.mpr hβ.le)

/-- Any positive lower bound for the norm at one gives an effective separation
of every real zero. The same statement applies to primitive and induced characters. -/
theorem real_zero_gap_of_value_lower_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {β B : ℝ} (hz : χ.LFunction (β : ℂ) = 0) (hb : B ≤ ‖χ.LFunction 1‖) :
    B / (72*(Real.log ((q : ℝ)+2))^2) ≤ 1-β := by
  have hL : 0 < Real.log ((q : ℝ)+2) := Real.log_pos (by linarith only [Nat.cast_nonneg (α := ℝ) q])
  apply (div_le_iff₀ (by positivity)).mpr
  simpa only [mul_comm (1-β)] using hb.trans (norm_LFunction_one_le_real_zero_gap_explicit hχ hz)

end AnalyticNumberTheory.DirichletLFunctions
