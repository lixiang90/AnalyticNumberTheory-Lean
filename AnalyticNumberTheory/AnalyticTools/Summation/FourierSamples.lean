import AnalyticNumberTheory.AnalyticTools.Summation.FourierCell

/-! # Symmetric Fourier samples and continuous Fourier inversion -/

noncomputable section
open MeasureTheory Set Filter Function Complex
open scoped FourierTransform Topology
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- Integrating over consecutive cells centered at the integers from A to B
is the same as integrating once from A−1/2 to B+1/2. -/
theorem sum_integral_unitCells {F : ℝ → ℂ} (hi : ∀ a b, IntervalIntegrable F volume a b)
    {A B : ℤ} (hAB : A ≤ B) :
    (∑ k ∈ Finset.Icc A B, ∫ t in (k:ℝ)-1/2..(k:ℝ)+1/2, F t) =
      ∫ t in (A:ℝ)-1/2..(B:ℝ)+1/2, F t := by
  revert hAB
  induction B using Int.inductionOn' (b := A) with
  | zero => intro; simp
  | succ k hk ih =>
    intro _
    have he : Finset.Icc A (k+1) = insert (k+1) (Finset.Icc A k) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [he, Finset.sum_insert (by simp), ih hk, add_comm,
      show ((k+1:ℤ):ℝ)-1/2 = (k:ℝ)+1/2 by push_cast; ring]
    exact intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)
  | pred k hk _ => omega

/-- The ordinary symmetric cutoff of the samples of a Fourier transform.
It makes sense even when those samples are not absolutely summable. -/
def symmetricFourierSamples (f : ℝ → ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N:ℤ)) N, 𝓕 f (k:ℝ)

/-- An exact identity with the continuous symmetric inverse transform
at the half-integer cutoff N+1/2. -/
theorem symmetricFourierSamples_window {f : ℝ → ℂ} (hf : Integrable f) (N : ℕ) :
    symmetricFourierSamples (fun x => poissonWindow x * f x) N =
      truncatedFourierInverse f 0 ((N:ℝ)+1/2) := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  unfold symmetricFourierSamples truncatedFourierInverse
  simp_rw [← integral_fourier_cell hf, add_zero]
  rw [sum_integral_unitCells (fun a b => hc.intervalIntegrable a b) (by omega)]
  push_cast
  rw [neg_add, sub_eq_add_neg]

/-- The symmetrically truncated Fourier samples of the windowed function
converge to the midpoint at zero under a local bounded variation hypothesis. -/
theorem tendsto_symmetricFourierSamples_window {f : ℝ → ℂ} (hf : Integrable f)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) (hv : BoundedVariationOn f (Icc a b)) :
    Tendsto (symmetricFourierSamples (fun x => poissonWindow x * f x)) atTop
      (𝓝 ((leftLim f 0 + rightLim f 0)/2)) := by
  have hN : Tendsto (fun N : ℕ => (N:ℝ)+1/2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact ((complex_fourier_jordan_inversion hf ha hb hv).comp hN).congr
    fun N => (symmetricFourierSamples_window hf N).symm

end AnalyticNumberTheory.AnalyticTools.Summation
