import AnalyticNumberTheory.AnalyticTools.Summation.CenteredFourierSeries

/-! # Poisson summation over a finite union of centered unit intervals -/

noncomputable section
open MeasureTheory Set Filter Function Complex
open scoped FourierTransform Topology

namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- Value recovered by symmetric inversion at a possible jump. -/
def fourierMidpoint (f : ℝ → ℂ) (x : ℝ) : ℂ := (leftLim f x + rightLim f x)/2

/-- The Fourier integral on a finite interval, with the negative sign in the phase. -/
def intervalFourierSample (f : ℝ → ℂ) (a b : ℝ) (k : ℤ) : ℂ :=
  ∫ t in a..b, Complex.exp (((-2*Real.pi*(t*k):ℝ):ℂ)*I) * f t

/-- The frequency cutoff in finite Poisson summation always pairs k with −k. -/
def poissonPartialSum (f : ℝ → ℂ) (a b : ℝ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N:ℤ)) N, intervalFourierSample f a b k

/-- Translate the cell around the integer n to the origin and extend by zero. -/
def centeredCell (f : ℝ → ℂ) (n : ℤ) : ℝ → ℂ :=
  (Icc (-(1/2:ℝ)) (1/2)).indicator (fun t => f (t+n))

/-- Integer shifts leave the complex exponential of an integer frequency unchanged. -/
theorem fourierPhase_int_translate (t : ℝ) (n k : ℤ) :
    Complex.exp (((-2*Real.pi*((t+n)*k):ℝ):ℂ)*I) =
      Complex.exp (((-2*Real.pi*(t*k):ℝ):ℂ)*I) := by
  rw [show ((-2*Real.pi*((t+n)*k):ℝ):ℂ)*I = ((-2*Real.pi*(t*k):ℝ):ℂ)*I +
    ((-(n*k):ℤ):ℂ)*(2*Real.pi*I) by push_cast; ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Integer translations of a cell produce no phase at integer frequencies. -/
theorem fourier_centeredCell (f : ℝ → ℂ) (n k : ℤ) :
    𝓕 (centeredCell f n) (k:ℝ) = intervalFourierSample f ((n:ℝ)-1/2) ((n:ℝ)+1/2) k := by
  let g := fun t : ℝ => Complex.exp (((-2*Real.pi*(t*k):ℝ):ℂ)*I) * f t
  have he : intervalFourierSample f ((n:ℝ)-1/2) ((n:ℝ)+1/2) k =
      ∫ t in (-(1/2:ℝ))..1/2, g (t+n) := by
    rw [intervalIntegral.integral_comp_add_right, add_comm (-(1/2:ℝ)), add_comm (1/2:ℝ)]
    rfl
  rw [he, intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc, Real.fourier_eq']
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only [centeredCell, g]
  by_cases ht : t ∈ Icc (-(1/2:ℝ)) (1/2)
  · rw [indicator_of_mem ht, indicator_of_mem ht, Real.inner_apply, smul_eq_mul,
      fourierPhase_int_translate]
  · rw [indicator_of_notMem ht, indicator_of_notMem ht, smul_zero]

/-- Translating a BV function moves both one-sided limits to the origin. -/
theorem tendsto_translate_zero_limits {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℝ → E} (hv : BoundedVariationOn f univ) (n : ℝ) :
    Tendsto (fun t => f (t+n)) (𝓝[<] 0) (𝓝 (leftLim f n)) ∧
    Tendsto (fun t => f (t+n)) (𝓝[>] 0) (𝓝 (rightLim f n)) := by
  have h : Tendsto (fun t : ℝ => t+n) (𝓝 0) (𝓝 n) := by
    simpa using (show Continuous (fun t : ℝ => t+n) by fun_prop).tendsto (0:ℝ)
  have hl : Tendsto (fun t : ℝ => t+n) (𝓝[<] 0) (𝓝[<] n) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨h.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    exact show t + n < n by linarith
  have hr : Tendsto (fun t : ℝ => t+n) (𝓝[>] 0) (𝓝[>] n) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨h.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact show n < t + n by linarith
  exact ⟨(hv.tendsto_leftLim n).comp hl, (hv.tendsto_rightLim n).comp hr⟩

/-- The Fourier series attached to one cell recovers the midpoint at its center. -/
theorem tendsto_centeredCell {f : ℝ → ℂ} (hv : BoundedVariationOn f univ) (n : ℤ) :
    Tendsto (symmetricFourierSamples (centeredCell f n)) atTop (𝓝 (fourierMidpoint f n)) := by
  have hvar : BoundedVariationOn (fun t => f (t+n)) (Icc (-(1/2:ℝ)) (1/2)) := by
    apply ne_top_of_le_ne_top hv
    exact eVariationOn.comp_le_of_monotoneOn f (fun t : ℝ => t+n)
      (fun _ _ _ _ h => by dsimp; linarith) (fun _ _ => mem_univ _)
  obtain ⟨hL,hR⟩ := tendsto_translate_zero_limits hv n
  have H := tendsto_centered_fourier_series hvar
  rw [leftLim_eq_of_tendsto hL, rightLim_eq_of_tendsto hR] at H
  exact H

/-- Symmetric Poisson summation when the interval is a union of entire unit cells. -/
theorem poisson_unitCells {f : ℝ → ℂ} (hv : BoundedVariationOn f univ)
    {A B : ℤ} (hAB : A ≤ B) :
    Tendsto (poissonPartialSum f ((A:ℝ)-1/2) ((B:ℝ)+1/2)) atTop
      (𝓝 (∑ n ∈ Finset.Icc A B, fourierMidpoint f n)) := by
  have h := tendsto_finsetSum (Finset.Icc A B) (fun n _ => tendsto_centeredCell hv n)
  apply h.congr
  intro N
  simp only [poissonPartialSum, symmetricFourierSamples, fourier_centeredCell, intervalFourierSample]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply sum_integral_unitCells _ hAB
  intro a b
  exact (hv.intervalIntegrable (subset_univ _)).continuousOn_mul (by fun_prop)

end AnalyticNumberTheory.AnalyticTools.Summation
