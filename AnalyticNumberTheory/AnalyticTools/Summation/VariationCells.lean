import AnalyticNumberTheory.AnalyticTools.Summation.VariationExtension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Summable bounds for all integer translates of a BV function -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace AnalyticNumberTheory.AnalyticTools.Summation

variable {E : Type*} [NormedAddCommGroup E]

/-- Variation on the translate by n of the interval from y to y+1. -/
def integerCellVariation (f : ℝ → E) (y : ℝ) (n : ℤ) : ℝ :=
  (eVariationOn f (Icc (y+n) (y+n+1))).toReal

/-- Variations on ordered sets with possible touching endpoints add to at
most the variation on their union. -/
theorem sum_eVariationOn_ordered (f : ℝ → E) (J : ℤ → Set ℝ)
    (hJ : ∀ i j, i < j → ∀ x ∈ J i, ∀ z ∈ J j, x ≤ z) (s : Finset ℤ) :
    ∑ i ∈ s, eVariationOn f (J i) ≤ eVariationOn f (⋃ i ∈ s, J i) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have h : ∀ x ∈ ⋃ i ∈ s, J i, ∀ z ∈ J a, x ≤ z := by
      intro x hx
      obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
      exact hJ i a (ha i hi) x hx
    have he : (⋃ i ∈ insert a s, J i) = (⋃ i ∈ s, J i) ∪ J a := by
      ext x
      simp [or_comm]
    rw [Finset.sum_insert (fun h => (lt_irrefl a) (ha a h)),add_comm,he]
    exact (add_le_add_left ih _).trans (eVariationOn.add_le_union f h)

/-- Extended-real version of the variation bound for a finite
collection of translates. No boundedness is required. -/
theorem sum_eVariationOn_integerCells_le (f : ℝ → E) (y : ℝ) (s : Finset ℤ) :
    ∑ n ∈ s, eVariationOn f (Icc (y+n) (y+n+1)) ≤ eVariationOn f univ := by
  let J := fun n : ℤ => Icc (y+n) (y+n+1)
  have hJ (i j : ℤ) (hij : i < j) (x : ℝ) (hx : x ∈ J i) (z : ℝ) (hz : z ∈ J j) : x ≤ z := by
    have h : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
    exact hx.2.trans (le_trans (by linarith : y+i+1 ≤ y+j) hz.1)
  exact (sum_eVariationOn_ordered f J hJ s).trans (eVariationOn.mono f (subset_univ _))

/-- A finite selection of translated unit intervals uses at most the
total variation of the function on the line. -/
theorem sum_integerCellVariation_le {f : ℝ → E} (hv : BoundedVariationOn f univ)
    (y : ℝ) (s : Finset ℤ) :
    ∑ n ∈ s, integerCellVariation f y n ≤ (eVariationOn f univ).toReal := by
  have h := sum_eVariationOn_integerCells_le f y s
  have ht := ENNReal.toReal_mono hv h
  rw [ENNReal.toReal_sum (fun (n : ℤ) _ => hv.mono (subset_univ (Icc (y+n) (y+n+1))))] at ht
  exact ht

/-- The variations over all translated unit intervals form a summable family. -/
theorem summable_integerCellVariation {f : ℝ → E} (hv : BoundedVariationOn f univ) (y : ℝ) :
    Summable (integerCellVariation f y) :=
  summable_of_sum_le (fun _ => ENNReal.toReal_nonneg) (sum_integerCellVariation_le hv y)

/-- The integral of the norm on one cell plus its variation controls the
function at every point of that cell, including both endpoints. -/
def integerCellBound (f : ℝ → E) (y : ℝ) (n : ℤ) : ℝ :=
  (∫ t in y+n..y+n+1, ‖f t‖) + integerCellVariation f y n

/-- Uniform estimate for a shifted sample, valid without continuity. -/
theorem norm_translate_le_integerCellBound {f : ℝ → E} (hf : Integrable f)
    (hv : BoundedVariationOn f univ) {x y : ℝ} (hx : x ∈ Icc y (y+1)) (n : ℤ) :
    ‖f (x+n)‖ ≤ integerCellBound f y n := by
  have hxn : x+n ∈ Icc (y+n) (y+n+1) :=
    ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have h : (∫ _ in y+n..y+n+1, ‖f (x+n)‖ - integerCellVariation f y n) ≤
      ∫ t in y+n..y+n+1, ‖f t‖ := by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      hf.norm.intervalIntegrable
    intro t ht
    rw [sub_le_comm]
    exact (norm_sub_norm_le _ _).trans (by
      rw [← dist_eq_norm]
      exact (hv.mono (subset_univ _)).dist_le hxn ht)
  rw [intervalIntegral.integral_const, add_sub_cancel_left, one_smul] at h
  exact sub_le_iff_le_add.mp h

/-- Summable majorants for all shifts in a unit interval. -/
theorem summable_integerCellBound {f : ℝ → E} (hf : Integrable f)
    (hv : BoundedVariationOn f univ) (y : ℝ) :
    Summable (integerCellBound f y) :=
  (hf.norm.hasSum_intervalIntegral y).summable.add (summable_integerCellVariation hv y)

/-- Every translate of an integrable BV function is absolutely summable
on the integer lattice. -/
theorem summable_integer_translate {f : ℝ → E} [CompleteSpace E] (hf : Integrable f)
    (hv : BoundedVariationOn f univ) (x : ℝ) :
    Summable (fun n : ℤ => f (x+n)) :=
  (summable_integerCellBound hf hv x).of_norm_bounded
    (norm_translate_le_integerCellBound hf hv ⟨le_rfl, by linarith⟩)

end AnalyticNumberTheory.AnalyticTools.Summation
