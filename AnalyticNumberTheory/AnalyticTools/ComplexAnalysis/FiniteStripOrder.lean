import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.SignedVerticalOrder

/-! # Finite vertical order on a strip outside a bounded range of heights -/

noncomputable section
open Complex Set
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Holomorphy and a common polynomial bound on both ends of the strip, with continuity
up to their edges. The function can have singularities in the omitted rectangle. -/
def HasFiniteStripOrder (f : ℂ → E) (a b : ℝ) : Prop :=
  ∃ T A γ : ℝ, 1 ≤ T ∧ 0 ≤ A ∧ DiffContOnCl ℂ f (highStripOpen a b T) ∧
    ∀ z ∈ highStripClosed a b T, ‖f z‖ ≤ A * |z.im| ^ γ

variable {f : ℂ → E} {a b x y α β : ℝ}

/-- Restriction to a smaller closed interval of real parts preserves finite order. -/
theorem HasFiniteStripOrder.mono (h : HasFiniteStripOrder f a b) (hx : a ≤ x) (hy : y ≤ b) :
    HasFiniteStripOrder f x y := by
  obtain ⟨T,A,γ,hT,hA,hf,hg⟩ := h
  exact ⟨T,A,γ,hT,hA,hf.mono (highStripOpen_mono hx hy le_rfl),
    fun z hz => hg z (highStripClosed_mono hx hy le_rfl hz)⟩

/-- A uniform strip bound provides an admissible exponent on every vertical line,
including the two boundary lines. -/
theorem HasFiniteStripOrder.exists_height_power (h : HasFiniteStripOrder f a b) (hx : x ∈ Icc a b) :
    ∃ μ : ℝ, HasHeightPower f x μ := by
  obtain ⟨T,A,γ,hT,hA,_,hg⟩ := h
  exact ⟨γ,A,T,hA,hT,fun t ht => by
    simpa using hg ((x:ℂ)+t*I) (by simp [highStripClosed,hx.1,hx.2,ht])⟩

/-- No line in a strip of finite order has order positive infinity. -/
theorem HasFiniteStripOrder.order_ne_top (h : HasFiniteStripOrder f a b) (hx : x ∈ Icc a b) :
    signedVerticalOrder f x ≠ ⊤ :=
  fun e => signedVerticalOrder_eq_top_iff.mp e (h.exists_height_power hx)

/-- Interpolate two admissible exponents. Different height cutoffs and different
constants on the two lines are allowed. -/
theorem HasFiniteStripOrder.interpolate (h : HasFiniteStripOrder f a b) (hab : a < b)
    (hl : HasHeightPower f a α) (hr : HasHeightPower f b β) (hx : x ∈ Icc a b) :
    HasHeightPower f x (linearInterp a b α β x) := by
  obtain ⟨T,A,γ,hT,hA,hf,hg⟩ := h
  obtain ⟨C,U,hC,_,hl⟩ := hl
  obtain ⟨D,V,_,_,hr⟩ := hr
  let R := max T (max U V)
  have ht : T ≤ R := le_max_left _ _
  have hu : U ≤ R := (le_max_left U V).trans (le_max_right _ _)
  have hv : V ≤ R := (le_max_right U V).trans (le_max_right _ _)
  obtain ⟨K,hK,H⟩ := phragmen_lindelof_high_strip (α := α) (β := β) (γ := γ) hab
    (hT.trans ht) (hf.mono (highStripOpen_mono le_rfl le_rfl ht))
    (hC.trans (le_max_left C D)) hA
    (fun z hz => hg z ⟨hz.1.le,hz.2.1.le,ht.trans hz.2.2.le⟩)
    (fun t hrt => (hl t (hu.trans hrt)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _)))
    (fun t hrt => (hr t (hv.trans hrt)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg _) _)))
  exact ⟨K,R,hK,hT.trans ht,fun t hrt => by
    simpa using H ((x:ℂ)+t*I) (by simp [highStripClosed,hx.1,hx.2,hrt])⟩

/-- Increasing both boundary exponents by the same error adds exactly this
error to the interpolated exponent. -/
theorem linearInterp_add_same (hab : a < b) (α β ε x : ℝ) :
    linearInterp a b (α+ε) (β+ε) x = linearInterp a b α β x + ε := by
  unfold linearInterp
  have hn := sub_ne_zero.mpr hab.ne'
  field_simp
  ring

/-- The two endpoint orders need only be bounded above. Neither order has to be
attained by a power bound and either can be negative infinity. -/
theorem HasFiniteStripOrder.order_le_linearInterp (h : HasFiniteStripOrder f a b) (hab : a < b)
    (hl : signedVerticalOrder f a ≤ α) (hr : signedVerticalOrder f b ≤ β) (hx : x ∈ Icc a b) :
    signedVerticalOrder f x ≤ (linearInterp a b α β x : ℝ) := by
  apply signedVerticalOrder_le_iff.mpr
  intro ε hε
  rw [← linearInterp_add_same hab]
  exact h.interpolate hab (signedVerticalOrder_le_iff.mp hl ε hε)
    (signedVerticalOrder_le_iff.mp hr ε hε) hx

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
