import AnalyticNumberTheory.AnalyticTools.Summation.VariationExtension
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Total variation of integrable functions with monotone tails -/

noncomputable section
open MeasureTheory Set Function
open scoped ENNReal
namespace AnalyticNumberTheory.AnalyticTools.Summation

private theorem no_positive_lower_bound {f : ℝ → ℝ} (hf : Integrable f)
    {J : Set ℝ} (hJ : MeasurableSet J) (hinf : volume J = ⊤)
    {c : ℝ} (hc : 0 < c) (h : ∀ t ∈ J, c ≤ |f t|) : False := by
  have hi : IntegrableOn (fun _ => c) J := by
    apply hf.norm.integrableOn.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem hJ] with t ht
    simpa only [Real.norm_eq_abs,abs_of_pos hc] using h t ht
  rw [integrableOn_const_iff] at hi
  simp [hinf,hc.ne'] at hi

/-- A nondecreasing integrable function on a right tail is nonpositive
there and has bounded variation there. -/
theorem boundedVariationOn_Ici_of_integrable_monotone {f : ℝ → ℝ} {b : ℝ}
    (hf : Integrable f) (h : MonotoneOn f (Ici b)) : BoundedVariationOn f (Ici b) := by
  apply h.boundedVariationOn (C := |f b|)
  intro x hx
  have hn : f x ≤ 0 := by
    by_contra! hp
    exact no_positive_lower_bound hf (J := Ioi x) measurableSet_Ioi Real.volume_Ioi hp
      fun t ht => (h hx (mem_Ici.mpr ((mem_Ici.mp hx).trans (mem_Ioi.mp ht).le)) (mem_Ioi.mp ht).le).trans (le_abs_self _)
  rw [abs_of_nonpos hn]
  exact (neg_le_neg (h (mem_Ici.mpr le_rfl) hx (mem_Ici.mp hx))).trans (neg_le_abs _)

/-- A nondecreasing integrable function on a left tail is nonnegative
there and has bounded variation there. -/
theorem boundedVariationOn_Iic_of_integrable_monotone {f : ℝ → ℝ} {a : ℝ}
    (hf : Integrable f) (h : MonotoneOn f (Iic a)) : BoundedVariationOn f (Iic a) := by
  apply h.boundedVariationOn (C := |f a|)
  intro x hx
  have hn : 0 ≤ f x := by
    by_contra! hp
    exact no_positive_lower_bound hf (J := Iio x) measurableSet_Iio Real.volume_Iio
      (neg_pos.mpr hp) fun t ht =>
        (neg_le_neg (h (mem_Iic.mpr ((mem_Iio.mp ht).le.trans (mem_Iic.mp hx))) hx (mem_Iio.mp ht).le)).trans (neg_le_abs _)
  rw [abs_of_nonneg hn]
  exact (h hx (mem_Iic.mpr le_rfl) (mem_Iic.mp hx)).trans (le_abs_self _)

private theorem variation_of_neg {f : ℝ → ℝ} {s : Set ℝ}
    (h : BoundedVariationOn (fun x => -f x) s) : BoundedVariationOn f s := by
  have hl : LipschitzWith 1 (fun x : ℝ => -x) := LipschitzWith.id.neg
  simpa only [comp_def,neg_neg] using hl.comp_boundedVariationOn h

/-- An integrable real function of bounded variation on a compact core,
monotone in either direction on each of the two remaining tails, has
finite total variation on the real line. The two directions are independent. -/
theorem boundedVariationOn_of_monotone_tails {f : ℝ → ℝ} (hf : Integrable f)
    {a b : ℝ} (hab : a ≤ b) (hv : BoundedVariationOn f (Icc a b))
    (hl : MonotoneOn f (Iic a) ∨ AntitoneOn f (Iic a))
    (hr : MonotoneOn f (Ici b) ∨ AntitoneOn f (Ici b)) :
    BoundedVariationOn f univ := by
  have hL : BoundedVariationOn f (Iic a) := by
    rcases hl with h | h
    · exact boundedVariationOn_Iic_of_integrable_monotone hf h
    · exact variation_of_neg (boundedVariationOn_Iic_of_integrable_monotone hf.neg h.neg)
  have hR : BoundedVariationOn f (Ici b) := by
    rcases hr with h | h
    · exact boundedVariationOn_Ici_of_integrable_monotone hf h
    · exact variation_of_neg (boundedVariationOn_Ici_of_integrable_monotone hf.neg h.neg)
  have h₁ := eVariationOn.union f isGreatest_Iic (isLeast_Icc hab)
  rw [Iic_union_Icc_eq_Iic hab] at h₁
  have h₂ := eVariationOn.union f (isGreatest_Iic (a := b)) isLeast_Ici
  rw [Iic_union_Ici, h₁] at h₂
  exact h₂.trans_ne (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hL,hv⟩,hR⟩)

end AnalyticNumberTheory.AnalyticTools.Summation
