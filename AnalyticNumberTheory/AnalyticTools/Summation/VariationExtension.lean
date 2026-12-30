import Mathlib.Analysis.BoundedVariation
import Mathlib.Tactic.Linarith

/-! # Extending a function of bounded variation by zero -/

noncomputable section
open MeasureTheory Set Function
namespace AnalyticNumberTheory.AnalyticTools.Summation

private def step (a t : ℝ) : ℝ := if a ≤ t then 1 else 0

private theorem step_bv (a : ℝ) : BoundedVariationOn (step a) univ := by
  have h : Monotone (step a) := by
    intro x y hxy
    unfold step
    split_ifs <;> first | exact le_rfl | exact zero_le_one | linarith
  exact (h.monotoneOn univ).boundedVariationOn (C := 1) fun t _ => by unfold step; split <;> simp

/-- The indicator of a closed interval has bounded variation on the whole line. -/
theorem boundedVariationOn_indicator_Icc_one (a b : ℝ) :
    BoundedVariationOn ((Icc a b).indicator (fun _ => (1:ℝ))) univ := by
  have h : BoundedVariationOn (step (-b) ∘ fun t => -t) univ := by
    apply ne_top_of_le_ne_top (step_bv (-b))
    exact eVariationOn.comp_le_of_antitoneOn _ _ (fun _ _ _ _ h => neg_le_neg h)
      (fun _ _ => mem_univ _)
  have he : (Icc a b).indicator (fun _ => (1:ℝ)) = step a * (step (-b) ∘ fun t => -t) := by
    funext x
    by_cases h₁ : a ≤ x <;> by_cases h₂ : x ≤ b <;> simp [step,h₁,h₂]
  rw [he]
  exact (step_bv a).mul h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A BV function on a closed real interval remains BV after extension
by zero, even when its endpoint values or one-sided limits are nonzero. -/
theorem boundedVariationOn_zeroExtension {a b : ℝ} (hab : a ≤ b) {f : ℝ → E}
    (hv : BoundedVariationOn f (Icc a b)) :
    BoundedVariationOn ((Icc a b).indicator f) univ := by
  let p := fun t => min b (max a t)
  have hp : Monotone p := fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)
  have hvp : BoundedVariationOn (f ∘ p) univ := by
    apply ne_top_of_le_ne_top hv
    exact eVariationOn.comp_le_of_monotoneOn _ _ (hp.monotoneOn univ) fun t _ =>
      ⟨le_min hab (le_max_left _ _), min_le_left _ _⟩
  have he : (Icc a b).indicator f = ((Icc a b).indicator (fun _ => (1:ℝ))) • (f ∘ p) := by
    funext t
    change (Icc a b).indicator f t = (Icc a b).indicator (fun _ => (1:ℝ)) t • f (p t)
    by_cases ht : t ∈ Icc a b
    · simp only [indicator_of_mem ht, p,
        max_eq_right ht.1, min_eq_right ht.2, one_smul]
    · simp only [indicator_of_notMem ht, zero_smul]
  rw [he]
  exact (boundedVariationOn_indicator_Icc_one a b).smul hvp

omit [NormedSpace ℝ E] in
/-- The extension by zero of a function of bounded variation on a compact
interval is integrable over the whole real line. -/
theorem integrable_zeroExtension_of_boundedVariation {a b : ℝ} (hab : a ≤ b) {f : ℝ → E}
    (hv : BoundedVariationOn f (Icc a b)) :
    Integrable ((Icc a b).indicator f) := by
  rw [integrable_indicator_iff measurableSet_Icc, ← intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact hv.intervalIntegrable (by rw [uIcc_of_le hab])

end AnalyticNumberTheory.AnalyticTools.Summation
