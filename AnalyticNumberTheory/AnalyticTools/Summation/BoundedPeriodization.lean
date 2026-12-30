import AnalyticNumberTheory.AnalyticTools.Summation.VariationCells
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Periodization does not increase the total variation -/

noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace AnalyticNumberTheory.AnalyticTools.Summation

variable {E : Type*} [NormedAddCommGroup E]

/-- The variation of a finite sum is bounded by the sum of the variations. -/
theorem eVariationOn_finsetSum_le {ι : Type*} (s : Finset ι) (F : ι → ℝ → E) (J : Set ℝ) :
    eVariationOn (fun x => ∑ n ∈ s, F n x) J ≤ ∑ n ∈ s, eVariationOn (F n) J := by
  refine iSup_le ?_
  rintro ⟨N,u,hu,hJ⟩
  refine le_trans (b := ∑ i ∈ Finset.range N, ∑ n ∈ s, edist (F n (u (i+1))) (F n (u i))) ?_ ?_
  · refine Finset.sum_le_sum fun i _ => ?_
    simp only [edist_dist]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
    exact ENNReal.ofReal_le_ofReal (dist_sum_sum_le _ _ _)
  · rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun n _ => eVariationOn.sum_le hu hJ

/-- The sum of all integer translates of a function. -/
def integerPeriodization (f : ℝ → E) (x : ℝ) : E := ∑' n : ℤ, f (x+n)

/-- Reindexing by one shows that the periodization is one-periodic. -/
theorem integerPeriodization_periodic (f : ℝ → E) :
    Function.Periodic (integerPeriodization f) 1 := by
  intro x
  simpa only [integerPeriodization, show ∀ n : ℤ, Equiv.addRight 1 n = n+1 from fun _ => rfl, Int.cast_add, Int.cast_one,
    ← add_assoc, add_right_comm x (1:ℝ)] using
    (Equiv.addRight (1:ℤ)).tsum_eq (fun n : ℤ => f (x+n))

variable [CompleteSpace E]

/-- The integer translates of an integrable BV function converge uniformly
on each unit interval, for the net of arbitrary finite subsets of the integers. -/
theorem tendstoUniformlyOn_integerPeriodization {f : ℝ → E} (hf : Integrable f)
    (hv : BoundedVariationOn f univ) (y : ℝ) :
    TendstoUniformlyOn (fun s : Finset ℤ => fun x : ℝ => ∑ n ∈ s, f (x+n))
      (integerPeriodization f) atTop (Icc y (y+1)) :=
  tendstoUniformlyOn_tsum (summable_integerCellBound hf hv y)
    fun n _ hx => norm_translate_le_integerCellBound hf hv hx n

omit [CompleteSpace E] in
private theorem variation_integer_partial_sum (f : ℝ → E) (s : Finset ℤ) (y : ℝ) :
    eVariationOn (fun x => ∑ n ∈ s, f (x+n)) (Icc y (y+1)) ≤ eVariationOn f univ := by
  refine (eVariationOn_finsetSum_le s (fun n x => f (x+n)) _).trans ?_
  refine le_trans ?_ (sum_eVariationOn_integerCells_le f y s)
  apply Finset.sum_le_sum
  intro n _
  apply eVariationOn.comp_le_of_monotoneOn f (fun x : ℝ => x+n)
    (fun _ _ _ _ h => by dsimp; linarith)
  exact fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩

/-- On any full period, the variation of the periodization is no greater
than the total variation of the original function on the whole line. -/
theorem eVariationOn_integerPeriodization_le {f : ℝ → E} (hf : Integrable f)
    (hv : BoundedVariationOn f univ) (y : ℝ) :
    eVariationOn (integerPeriodization f) (Icc y (y+1)) ≤ eVariationOn f univ := by
  by_contra! h
  have ht (x : ℝ) (_ : x ∈ Icc y (y+1)) :
      Tendsto (fun s : Finset ℤ => ∑ n ∈ s, f (x+n)) atTop (𝓝 (integerPeriodization f x)) :=
    (summable_integer_translate hf hv x).hasSum
  obtain ⟨s,hs⟩ := (eVariationOn.lowerSemicontinuous_aux
    (F := fun s : Finset ℤ => fun x : ℝ => ∑ n ∈ s, f (x+n)) ht h).exists
  exact hs.not_ge (variation_integer_partial_sum f s y)

/-- Periodizing an integrable BV function preserves bounded variation
on each period, without requiring continuity at the integers. -/
theorem boundedVariationOn_integerPeriodization {f : ℝ → E} (hf : Integrable f)
    (hv : BoundedVariationOn f univ) (y : ℝ) :
    BoundedVariationOn (integerPeriodization f) (Icc y (y+1)) :=
  ne_top_of_le_ne_top hv (eVariationOn_integerPeriodization_le hf hv y)

end AnalyticNumberTheory.AnalyticTools.Summation
