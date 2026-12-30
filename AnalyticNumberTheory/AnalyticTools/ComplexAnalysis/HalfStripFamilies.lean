import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HalfStripInterpolation

/-! # Uniform polynomial bounds in families on an upper half-strip -/

noncomputable section
open Complex Set
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {a b T α β D : ℝ} {F : ι → ℂ → E} {Q : ι → ℝ}

/-- Uniform interpolation for an arbitrary family, with no uniformity required in
the interior exponential growth estimates. -/
theorem phragmen_lindelof_half_strip_family (hab : a < b) (hT : 1 ≤ T)
    (hQ : ∀ i, 0 < Q i) (hD : 0 ≤ D)
    (hf : ∀ i, DiffContOnCl ℂ (F i) (upperHalfStripOpen a b T))
    (hg : ∀ i, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ z ∈ upperHalfStripOpen a b T,
      ‖F i z‖ ≤ A * Real.exp (B*z.im))
    (he : ∀ i, HasHalfStripBoundaryBound (F i) a b T α β (Q i) D) :
    ∀ i, ∀ s ∈ upperHalfStripClosed a b T, ‖F i s‖ ≤
      (D * Real.exp ((b-a)^2 + (max |α| |β|)^2 / 4)) *
        (Q i*s.im) ^ linearInterp a b α β s.re := by
  intro i s hs
  obtain ⟨A,B,hA,hB,h⟩ := hg i
  exact phragmen_lindelof_half_strip_of_exp hab hT (hQ i) hD (hf i) hA hB h (he i) hs

/-- With fixed uniform side bounds, a uniform estimate in the entire half-strip is
equivalent to a uniform estimate for the normalized values on its bottom segment. -/
theorem half_strip_family_bound_iff_bottom (hab : a < b) (hT : 1 ≤ T)
    (hQ : ∀ i, 0 < Q i) (hD : 0 ≤ D)
    (hf : ∀ i, DiffContOnCl ℂ (F i) (upperHalfStripOpen a b T))
    (hg : ∀ i, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ z ∈ upperHalfStripOpen a b T,
      ‖F i z‖ ≤ A * Real.exp (B*z.im))
    (hl : ∀ i, ∀ t : ℝ, T ≤ t → ‖F i ((a:ℂ)+t*I)‖ ≤ D * (Q i*t)^α)
    (hr : ∀ i, ∀ t : ℝ, T ≤ t → ‖F i ((b:ℂ)+t*I)‖ ≤ D * (Q i*t)^β) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ s ∈ upperHalfStripClosed a b T, ‖F i s‖ ≤
      C * (Q i*s.im) ^ linearInterp a b α β s.re) ↔
    (∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ Icc a b, ‖F i ((x:ℂ)+T*I)‖ ≤
      C * (Q i*T) ^ linearInterp a b α β x) := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,fun i x hx => ?_⟩
    simpa using h i ((x:ℂ)+T*I) (by simp [upperHalfStripClosed,hx.1,hx.2])
  · rintro ⟨C,hC,h⟩
    have hT' := zero_lt_one.trans_le hT
    have hm : 0 ≤ max D C := hD.trans (le_max_left _ _)
    have he (i : ι) : HasHalfStripBoundaryBound (F i) a b T α β (Q i) (max D C) := by
      refine HasHalfStripBoundaryBound.of_edges hab (fun t ht => ?_)
        (fun t ht => ?_) (fun x hx => ?_)
      · exact (hl i t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (mul_pos (hQ i) (hT'.trans_le ht)).le _))
      · exact (hr i t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (mul_pos (hQ i) (hT'.trans_le ht)).le _))
      · exact (h i x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg (mul_pos (hQ i) hT').le _))
    exact ⟨_,mul_nonneg hm (Real.exp_pos _).le,
      phragmen_lindelof_half_strip_family hab hT hQ hm hf hg he⟩

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
