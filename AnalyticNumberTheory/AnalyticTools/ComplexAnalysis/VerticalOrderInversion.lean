import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.SignedVerticalOrder

/-! # Products and reciprocals of functions of signed order -/

noncomputable section
open Complex
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

variable {f g : ℂ → ℂ} {x μ ν : ℝ}

/-- A product admits the sum of two admissible exponents. -/
theorem HasHeightPower.mul (hf : HasHeightPower f x μ) (hg : HasHeightPower g x ν) :
    HasHeightPower (fun z => f z * g z) x (μ+ν) := by
  obtain ⟨C,T,hC,hT,hf⟩ := hf
  obtain ⟨D,U,hD,_,hg⟩ := hg
  refine ⟨C*D,max T U,mul_nonneg hC hD,hT.trans (le_max_left _ _),fun t ht => ?_⟩
  have ht' := (le_max_left T U).trans ht
  have hu := (le_max_right T U).trans ht
  rw [norm_mul, Real.rpow_add (zero_lt_one.trans_le (hT.trans ht')), mul_mul_mul_comm]
  exact mul_le_mul (hf t ht') (hg t hu) (norm_nonneg _)
    (mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _))

/-- A rapidly decreasing function that is eventually nonzero has reciprocal of
order positive infinity. The two functions need not be continuous. -/
theorem signedVerticalOrder_inv_eq_top_of_bot {T : ℝ} (hf : signedVerticalOrder f x = ⊥)
    (hne : ∀ t : ℝ, T ≤ |t| → f ((x:ℂ)+t*I) ≠ 0) :
    signedVerticalOrder (fun z => (f z)⁻¹) x = ⊤ := by
  apply signedVerticalOrder_eq_top_iff.mpr
  rintro ⟨ν,hν⟩
  have h := (signedVerticalOrder_eq_bot_iff.mp hf (-1-ν)).mul hν
  rw [sub_add_cancel] at h
  obtain ⟨C,U,_,hU,h⟩ := h
  obtain ⟨t,ht⟩ := exists_gt (max T (max U C))
  have htT := (le_max_left _ _).trans_lt ht
  have htU := (le_max_left U C).trans_lt ((le_max_right _ _).trans_lt ht)
  have htC := (le_max_right U C).trans_lt ((le_max_right _ _).trans_lt ht)
  have ht0 := zero_lt_one.trans (hU.trans_lt htU)
  have h1 := h t (htU.le.trans (le_abs_self _))
  dsimp only at h1
  rw [mul_inv_cancel₀ (hne t (htT.le.trans (le_abs_self _))), norm_one, Real.rpow_neg_one,
    abs_of_pos ht0, ← div_eq_mul_inv, le_div_iff₀ ht0, one_mul] at h1
  exact htC.not_ge h1

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
