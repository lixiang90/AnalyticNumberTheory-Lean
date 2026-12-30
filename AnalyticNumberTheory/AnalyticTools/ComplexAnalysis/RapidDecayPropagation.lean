import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.SignedOrderConvexity

/-! # Propagation of rapid decay and continuity of the order inside a strip -/

noncomputable section
open Set
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {a b x y : ℝ}

/-- Rapid decay on the left edge propagates to every line except possibly the right edge. -/
theorem HasFiniteStripOrder.bot_of_left (h : HasFiniteStripOrder f a b)
    (hl : signedVerticalOrder f a = ⊥) (hx : x ∈ Ico a b) : signedVerticalOrder f x = ⊥ := by
  have hab := hx.1.trans_lt hx.2
  obtain ⟨β,hβ⟩ := h.exists_height_power (show b ∈ Icc a b from ⟨hab.le,le_rfl⟩)
  apply signedVerticalOrder_eq_bot_iff.mpr
  intro μ
  let α := (μ*(b-a)-β*(x-a))/(b-x)
  have he : linearInterp a b α β x = μ := by
    have h₁ := sub_pos.mpr hab
    have h₂ := sub_pos.mpr hx.2
    unfold linearInterp α
    field_simp
    ring
  rw [← he]
  exact h.interpolate hab (signedVerticalOrder_eq_bot_iff.mp hl α) hβ ⟨hx.1,hx.2.le⟩

/-- Rapid decay on the right edge propagates to every line except possibly the left edge. -/
theorem HasFiniteStripOrder.bot_of_right (h : HasFiniteStripOrder f a b)
    (hr : signedVerticalOrder f b = ⊥) (hx : x ∈ Ioc a b) : signedVerticalOrder f x = ⊥ := by
  have hab := hx.1.trans_le hx.2
  obtain ⟨α,hα⟩ := h.exists_height_power (show a ∈ Icc a b from ⟨le_rfl,hab.le⟩)
  apply signedVerticalOrder_eq_bot_iff.mpr
  intro μ
  let β := (μ*(b-a)-α*(b-x))/(x-a)
  have he : linearInterp a b α β x = μ := by
    have h₁ := sub_pos.mpr hab
    have h₂ := sub_pos.mpr hx.1
    unfold linearInterp β
    field_simp
    ring
  rw [← he]
  exact h.interpolate hab hα (signedVerticalOrder_eq_bot_iff.mp hr β) ⟨hx.1.le,hx.2⟩

/-- One rapidly decreasing line anywhere in the closed strip forces rapid decay on
each interior line. No corresponding assertion is needed at either outer edge. -/
theorem HasFiniteStripOrder.bot_on_interior (h : HasFiniteStripOrder f a b)
    (hy : y ∈ Icc a b) (he : signedVerticalOrder f y = ⊥) (hx : x ∈ Ioo a b) :
    signedVerticalOrder f x = ⊥ := by
  rcases le_total x y with hxy|hyx
  · exact (h.mono le_rfl hy.2).bot_of_right he ⟨hx.1,hxy⟩
  · exact (h.mono hy.1 le_rfl).bot_of_left he ⟨hyx,hx.2⟩

/-- If a single interior line has real order then all lines have real order,
and the order function is continuous in the open interval. -/
theorem HasFiniteStripOrder.continuousOn_order_of_ne_bot (h : HasFiniteStripOrder f a b)
    (hx : x ∈ Ioo a b) (he : signedVerticalOrder f x ≠ ⊥) :
    ContinuousOn (fun y => (signedVerticalOrder f y).toReal) (Ioo a b) := by
  have hn : ∀ y ∈ Icc a b, signedVerticalOrder f y ≠ ⊥ :=
    fun _ hy he' => he (h.bot_on_interior hy he' hx)
  simpa only [interior_Icc] using (h.convexOn_order hn).continuousOn_interior

/-- Every lower truncation is continuous in the open interval, including the case
where the order is negative infinity throughout the interior. -/
theorem HasFiniteStripOrder.continuousOn_truncated (h : HasFiniteStripOrder f a b) (m : ℝ) :
    ContinuousOn (truncatedVerticalOrder f m) (Ioo a b) := by
  simpa only [interior_Icc] using (h.convexOn_truncated m).continuousOn_interior

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
