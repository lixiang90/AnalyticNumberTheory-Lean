import AnalyticNumberTheory.AnalyticTools.Summation.ImproperTails
import AnalyticNumberTheory.AnalyticTools.Summation.PoissonLine

/-! # Poisson summation under monotonicity at both ends of the real line -/

noncomputable section
open MeasureTheory Set Filter Function Complex
open scoped Topology FourierTransform
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- For a real BV function the complex Fourier midpoint is the cast of
the arithmetic mean of its real one-sided limits. -/
theorem fourierMidpoint_ofReal {f : ℝ → ℝ} (hv : BoundedVariationOn f univ) (x : ℝ) :
    fourierMidpoint (fun t => (f t:ℂ)) x = (((leftLim f x + rightLim f x)/2 : ℝ):ℂ) := by
  have hl : Tendsto (fun t => (f t:ℂ)) (𝓝[<] x) (𝓝 ((leftLim f x:ℝ):ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (hv.tendsto_leftLim x)
  have hr : Tendsto (fun t => (f t:ℂ)) (𝓝[>] x) (𝓝 ((rightLim f x:ℝ):ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (hv.tendsto_rightLim x)
  rw [fourierMidpoint,leftLim_eq_of_tendsto hl,rightLim_eq_of_tendsto hr]
  simp

/-- Symmetric Poisson summation for a locally BV real function monotone on each
tail. Only separate convergence of the two improper integrals is assumed.
The lattice of midpoint values is absolutely summable. -/
theorem poisson_summation_monotone_tails {f : ℝ → ℝ}
    (hv : ∀ a b, BoundedVariationOn f (Icc a b))
    {a b : ℝ} (hab : a ≤ b)
    (hl : MonotoneOn f (Iic a) ∨ AntitoneOn f (Iic a))
    (hr : MonotoneOn f (Ici b) ∨ AntitoneOn f (Ici b))
    {L R : ℝ} (hL : Tendsto (fun x => ∫ t in x..0, f t) atBot (𝓝 L))
    (hR : Tendsto (fun x => ∫ t in (0:ℝ)..x, f t) atTop (𝓝 R)) :
    Summable (fun n : ℤ => (((leftLim f n + rightLim f n)/2 : ℝ):ℂ)) ∧
    Tendsto (symmetricFourierSamples (fun t => (f t:ℂ))) atTop
      (𝓝 (∑' n : ℤ, (((leftLim f n + rightLim f n)/2 : ℝ):ℂ))) := by
  have hi (u v : ℝ) : IntervalIntegrable f volume u v :=
    (hv (min u v) (max u v)).intervalIntegrable subset_rfl
  have hf := integrable_of_improper_monotone_tails hi hab hl hr hL hR
  have hBV := boundedVariationOn_of_monotone_tails hf hab (hv a b) hl hr
  have hc : BoundedVariationOn (fun t => (f t:ℂ)) univ :=
    Complex.ofRealCLM.lipschitzWith.comp_boundedVariationOn hBV
  have he : (fun n : ℤ => (((leftLim f n + rightLim f n)/2 : ℝ):ℂ)) =
      (fun n : ℤ => fourierMidpoint (fun t => (f t:ℂ)) n) :=
    funext fun n => (fourierMidpoint_ofReal hBV n).symm
  rw [he]
  exact ⟨(hasSum_fourierMidpoint hf.ofReal hc).summable,poisson_summation_bv hf.ofReal hc⟩

end AnalyticNumberTheory.AnalyticTools.Summation
