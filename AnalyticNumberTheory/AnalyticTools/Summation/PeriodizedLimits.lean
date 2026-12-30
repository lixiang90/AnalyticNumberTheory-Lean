import AnalyticNumberTheory.AnalyticTools.Summation.BoundedPeriodization
import AnalyticNumberTheory.AnalyticTools.Summation.PoissonCells
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Interchanging one-sided limits with the sum over the integer lattice -/

noncomputable section
open MeasureTheory Set Filter Function Complex
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.Summation

private theorem periodized_limit {f : ℝ → ℂ} (hf : Integrable f) (hv : BoundedVariationOn f univ)
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 0) {g : ℤ → ℂ}
    (hg : ∀ n : ℤ, Tendsto (fun t : ℝ => f (t+n)) l (𝓝 (g n))) :
    Summable g ∧ Tendsto (integerPeriodization f) l (𝓝 (∑' n, g n)) := by
  let y : ℝ := -(1/2)
  have hm : Icc y (y+1) ∈ l := hl (Icc_mem_nhds (by norm_num [y]) (by norm_num [y]))
  have hbd : ∀ᶠ t : ℝ in l, ∀ n : ℤ, ‖f (t+n)‖ ≤ integerCellBound f y n := by
    filter_upwards [hm] with t ht
    exact norm_translate_le_integerCellBound hf hv ht
  have hs := summable_integerCellBound hf hv y
  exact ⟨hs.of_norm_bounded fun n => le_of_tendsto (hg n).norm (hbd.mono fun _ ht => ht n),
    tendsto_tsum_of_dominated_convergence (f := fun (t : ℝ) (n : ℤ) => f (t+n)) hs hg hbd⟩

/-- The left limits at integers are absolutely summable. Their sum gives
the left limit at zero of the integer periodization. -/
theorem leftLim_integerPeriodization {f : ℝ → ℂ} (hf : Integrable f)
    (hv : BoundedVariationOn f univ) :
    Summable (fun n : ℤ => leftLim f n) ∧
      leftLim (integerPeriodization f) 0 = ∑' n : ℤ, leftLim f n := by
  have h := periodized_limit hf hv (g := fun n => leftLim f n)
    (nhdsWithin_le_nhds : 𝓝[<] (0:ℝ) ≤ 𝓝 0) fun n => (tendsto_translate_zero_limits hv n).1
  exact ⟨h.1,leftLim_eq_of_tendsto h.2⟩

/-- The right limits at integers are absolutely summable. Their sum gives
the right limit at zero of the integer periodization. -/
theorem rightLim_integerPeriodization {f : ℝ → ℂ} (hf : Integrable f)
    (hv : BoundedVariationOn f univ) :
    Summable (fun n : ℤ => rightLim f n) ∧
      rightLim (integerPeriodization f) 0 = ∑' n : ℤ, rightLim f n := by
  have h := periodized_limit hf hv (g := fun n => rightLim f n)
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0) fun n => (tendsto_translate_zero_limits hv n).2
  exact ⟨h.1,rightLim_eq_of_tendsto h.2⟩

/-- Summing the Fourier midpoints is the same as taking the midpoint
of the periodized function at the origin. -/
theorem hasSum_fourierMidpoint {f : ℝ → ℂ} (hf : Integrable f) (hv : BoundedVariationOn f univ) :
    HasSum (fun n : ℤ => fourierMidpoint f n) (fourierMidpoint (integerPeriodization f) 0) := by
  obtain ⟨hl,el⟩ := leftLim_integerPeriodization hf hv
  obtain ⟨hr,er⟩ := rightLim_integerPeriodization hf hv
  rw [fourierMidpoint,el,er]
  exact (hl.hasSum.add hr.hasSum).div_const 2

end AnalyticNumberTheory.AnalyticTools.Summation
