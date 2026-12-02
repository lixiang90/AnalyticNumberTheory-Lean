import AnalyticNumberTheory.AnalyticTools.Gamma.DigammaRealPart

/-! # The digamma real part on a closed positive strip -/

noncomputable section

open Complex

namespace AnalyticNumberTheory.AnalyticTools.Gamma

/-- Throughout any bounded positive vertical strip, including small heights,
the digamma real part differs from log(1+|Im z|) by a bounded amount. -/
theorem abs_re_digamma_sub_log_one_add_height (a b : ℝ) (ha : 0<a) :
    ∃ C : ℝ, 0<C ∧ ∀ z : ℂ, z.re∈Set.Icc a b →
      |(digamma z).re-Real.log (|z.im|+1)|≤C := by
  let K := Set.Icc a b ×ℂ Set.Icc (-1:ℝ) 1
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hd : ContinuousOn digamma K := fun z hz =>
    (differentiableAt_digamma (mem_nonPoleSet_of_re_pos (ha.trans_le hz.1.1))).continuousAt.continuousWithinAt
  obtain ⟨M,HM⟩ := hK.exists_bound_of_continuousOn hd
  obtain ⟨B,hB,HB⟩ := abs_re_digamma_sub_log_height_le |b| (abs_nonneg b)
  have h₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨|M|+B+Real.log 2,by positivity,fun z hz => ?_⟩
  have hlog : 0≤Real.log (|z.im|+1) := Real.log_nonneg (by linarith [abs_nonneg z.im])
  by_cases ht : 1≤|z.im|
  · have ht₀ := zero_lt_one.trans_le ht
    have h := HB z (by rw [abs_of_pos (ha.trans_le hz.1)]; exact hz.2.trans (le_abs_self _)) ht
    have h' : Real.log (|z.im|+1)≤Real.log |z.im|+Real.log 2 := by
      rw [←Real.log_mul ht₀.ne' (by norm_num)]
      apply Real.log_le_log (by positivity)
      linarith
    have hl := Real.log_le_log ht₀ (show |z.im|≤|z.im|+1 by linarith)
    have he := (div_le_self hB.le ht)
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1,abs_nonneg M],
      by linarith [(abs_le.mp h).2,abs_nonneg M]⟩
  · have ht' : |z.im|≤1 := le_of_lt (lt_of_not_ge ht)
    have hm := HM z (show z∈K from ⟨hz,abs_le.mp ht'⟩)
    have hx := (Complex.abs_re_le_norm (digamma z)).trans hm
    have hl := Real.log_le_log (show 0 < |z.im|+1 by positivity) (show |z.im|+1≤2 by linarith)
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hx).1,le_abs_self M],
      by linarith [(abs_le.mp hx).2,le_abs_self M]⟩

end AnalyticNumberTheory.AnalyticTools.Gamma
