import AnalyticNumberTheory.AnalyticTools.Summation.PoissonLine
import AnalyticNumberTheory.AnalyticTools.Transforms

/-! # Poisson summation with jump weights on shifted and rescaled lattices -/

noncomputable section
open MeasureTheory Set Filter Function Complex
open scoped Topology FourierTransform
namespace AnalyticNumberTheory.AnalyticTools.Summation

variable {f : ℝ → ℂ} {a : ℝ}

/-- An increasing affine reparametrization preserves bounded variation. -/
theorem boundedVariationOn_affine (hv : BoundedVariationOn f univ) (ha : 0 < a) (b : ℝ) :
    BoundedVariationOn (fun t : ℝ => f (a*t+b)) univ :=
  ne_top_of_le_ne_top hv (eVariationOn.comp_le_of_monotoneOn f (fun t : ℝ => a*t+b)
    (fun _ _ _ _ h => add_le_add_left (mul_le_mul_of_nonneg_left h ha.le) _)
    (fun _ _ => mem_univ _))

/-- The midpoint rule at a jump is stable under translations and positive dilations. -/
theorem fourierMidpoint_affine (hv : BoundedVariationOn f univ) (ha : 0 < a) (b x : ℝ) :
    fourierMidpoint (fun t : ℝ => f (a*t+b)) x = fourierMidpoint f (a*x+b) := by
  have h : Tendsto (fun t : ℝ => a*t+b) (𝓝 x) (𝓝 (a*x+b)) :=
    (show Continuous (fun t : ℝ => a*t+b) by fun_prop).tendsto x
  have hl : Tendsto (fun t : ℝ => a*t+b) (𝓝[<] x) (𝓝[<] (a*x+b)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < x)
    exact show a*t+b < a*x+b by linarith [mul_lt_mul_of_pos_left ht ha]
  have hr : Tendsto (fun t : ℝ => a*t+b) (𝓝[>] x) (𝓝[>] (a*x+b)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : x < t)
    exact show a*x+b < a*t+b by linarith [mul_lt_mul_of_pos_left ht ha]
  have h₁ : Tendsto (fun t : ℝ => f (a*t+b)) (𝓝[<] x) (𝓝 (leftLim f (a*x+b))) :=
    (hv.tendsto_leftLim _).comp hl
  have h₂ : Tendsto (fun t : ℝ => f (a*t+b)) (𝓝[>] x) (𝓝 (rightLim f (a*x+b))) :=
    (hv.tendsto_rightLim _).comp hr
  rw [fourierMidpoint, leftLim_eq_of_tendsto h₁, rightLim_eq_of_tendsto h₂, fourierMidpoint]

/-- Absolute summability of the midpoints on every shifted lattice of positive spacing. -/
theorem summable_fourierMidpoint_affine (hf : Integrable f) (hv : BoundedVariationOn f univ)
    (ha : 0 < a) (b : ℝ) : Summable (fun n : ℤ => fourierMidpoint f (a*n+b)) := by
  have hi : Integrable (fun t : ℝ => f (a*t+b)) :=
    ((measurePreserving_add_right volume b).integrable_comp_of_integrable hf).comp_mul_left' ha.ne'
  simpa only [fourierMidpoint_affine hv ha b] using
    (hasSum_fourierMidpoint hi (boundedVariationOn_affine hv ha b)).summable

/-- Poisson summation for integrable functions of bounded variation on
an affine lattice, including the phase for a nonzero shift. -/
theorem poisson_summation_bv_affine (hf : Integrable f) (hv : BoundedVariationOn f univ)
    (ha : 0 < a) (b : ℝ) :
    Tendsto (fun N : ℕ => ((a⁻¹ : ℝ) : ℂ) * ∑ k ∈ Finset.Icc (-(N:ℤ)) N,
      (Real.fourierChar (b * (k/a)) : ℂ) * 𝓕 f (k/a))
      atTop (𝓝 (∑' n : ℤ, fourierMidpoint f (a*n+b))) := by
  have hi : Integrable (fun t : ℝ => f (a*t+b)) :=
    ((measurePreserving_add_right volume b).integrable_comp_of_integrable hf).comp_mul_left' ha.ne'
  have ht := poisson_summation_bv hi (boundedVariationOn_affine hv ha b)
  simp_rw [fourierMidpoint_affine hv ha b] at ht
  apply ht.congr
  intro N
  rw [symmetricFourierSamples, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fourier_scale (fun t => f (t+b)) ha.ne', abs_of_pos ha, fourier_translate]

/-- Dual spacings with product one give a symmetric square-root normalization
of the Poisson formula. The frequency sums have symmetric cutoffs. -/
theorem poisson_summation_bv_reciprocal (hf : Integrable f) (hv : BoundedVariationOn f univ)
    (ha : 0 < a) {b : ℝ} (hab : a*b = 1) :
    Tendsto (fun N : ℕ => (Real.sqrt b : ℂ) * ∑ k ∈ Finset.Icc (-(N:ℤ)) N, 𝓕 f (b*k))
      atTop (𝓝 ((Real.sqrt a : ℂ) * ∑' n : ℤ, fourierMidpoint f (a*n))) := by
  have hb : b = a⁻¹ := by field_simp; linarith
  have hs : Real.sqrt a * a⁻¹ = Real.sqrt b := by
    rw [hb, Real.sqrt_inv, ← div_eq_mul_inv, div_eq_iff ha.ne',
      inv_mul_eq_div, eq_div_iff (Real.sqrt_pos.2 ha).ne', Real.mul_self_sqrt ha.le]
  have ht := (poisson_summation_bv_affine hf hv ha 0).const_mul (Real.sqrt a : ℂ)
  have h₀ : (Real.fourierChar 0 : ℂ) = 1 := by simp
  simp only [add_zero, zero_mul, h₀, one_mul] at ht
  apply ht.congr
  intro N
  rw [← mul_assoc, ← ofReal_mul, hs]
  simp_rw [div_eq_inv_mul, hb]

/-- At continuity points on the affine lattice one may sum actual values. -/
theorem poisson_summation_bv_affine_of_continuousAt (hf : Integrable f)
    (hv : BoundedVariationOn f univ) (ha : 0 < a) (b : ℝ)
    (hc : ∀ n : ℤ, ContinuousAt f (a*n+b)) :
    Tendsto (fun N : ℕ => ((a⁻¹ : ℝ) : ℂ) * ∑ k ∈ Finset.Icc (-(N:ℤ)) N,
      (Real.fourierChar (b * (k/a)) : ℂ) * 𝓕 f (k/a))
      atTop (𝓝 (∑' n : ℤ, f (a*n+b))) := by
  simpa only [fun n : ℤ => fourierMidpoint_of_continuousAt (hc n)]
    using poisson_summation_bv_affine hf hv ha b

end AnalyticNumberTheory.AnalyticTools.Summation
