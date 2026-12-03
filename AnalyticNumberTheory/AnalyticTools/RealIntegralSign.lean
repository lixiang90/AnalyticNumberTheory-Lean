import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Order.IntermediateValue

/-! # Equality in the integral triangle inequality for real-valued curves -/

noncomputable section

open Set MeasureTheory Complex Real

namespace AnalyticNumberTheory.AnalyticTools

/-- A continuous real function which never vanishes on an interval keeps its
sign, so the integral of its absolute value is the absolute value of its integral. -/
theorem integral_abs_eq_abs_integral_of_nonvanishing {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hne : ∀ t ∈ Icc a b, f t ≠ 0) :
    (∫ t in a..b, |f t|) = |∫ t in a..b, f t| := by
  rcases lt_or_gt_of_ne (hne a ⟨le_rfl,hab⟩) with hneg | hpos
  · have hn (t : ℝ) (ht : t ∈ Icc a b) : f t ≤ 0 := by
      by_contra! hp
      obtain ⟨u,hu,hu0⟩ := intermediate_value_Icc ht.1 (hf.mono (Icc_subset_Icc_right ht.2)) (show 0 ∈ Icc (f a) (f t) from ⟨hneg.le,hp.le⟩)
      exact hne u ⟨hu.1,hu.2.trans ht.2⟩ hu0
    have hsub : (∫ t in a..b, |f t|) = ∫ t in a..b, -f t := intervalIntegral.integral_congr
      fun t ht => abs_of_nonpos (hn t (by simpa only [uIcc_of_le hab] using ht))
    rw [hsub, intervalIntegral.integral_neg, abs_of_nonpos]
    have hnn := intervalIntegral.integral_nonneg (μ := volume) (f := fun t => -f t) hab (fun t ht => neg_nonneg.mpr (hn t ht))
    rwa [intervalIntegral.integral_neg, neg_nonneg] at hnn
  · have hp (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ f t := by
      by_contra! hn
      obtain ⟨u,hu,hu0⟩ := intermediate_value_Icc' ht.1 (hf.mono (Icc_subset_Icc_right ht.2)) (show 0 ∈ Icc (f t) (f a) from ⟨hn.le,hpos.le⟩)
      exact hne u ⟨hu.1,hu.2.trans ht.2⟩ hu0
    have hsub : (∫ t in a..b, |f t|) = ∫ t in a..b, f t := intervalIntegral.integral_congr
      fun t ht => abs_of_nonneg (hp t (by simpa only [uIcc_of_le hab] using ht))
    rw [hsub, abs_of_nonneg (intervalIntegral.integral_nonneg hab hp)]

/-- The same equality for a complex curve known to be real and nonzero on
the interval. The hypotheses concern only its restriction to the interval. -/
theorem integral_norm_eq_norm_integral_of_real_nonvanishing {f : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hreal : ∀ x ∈ Icc a b, (f x).im = 0) (hne : ∀ x ∈ Icc a b, f x ≠ 0) :
    (∫ x in a..b, ‖f x‖) = ‖∫ x in a..b, f x‖ := by
  let g (x : ℝ) := (f x).re
  have hg (x : ℝ) (hx : x ∈ Icc a b) : (g x : ℂ) = f x :=
    Complex.ext rfl (by simpa only [Complex.ofReal_im] using (hreal x hx).symm)
  have hgn (x : ℝ) (hx : x ∈ Icc a b) : g x ≠ 0 := fun h =>
    hne x hx (by rw [← hg x hx, h, Complex.ofReal_zero])
  have h₁ : (∫ x in a..b, ‖f x‖) = ∫ x in a..b, |g x| := intervalIntegral.integral_congr fun x hx => by
    rw [← hg x (uIcc_of_le hab ▸ hx), Complex.norm_real, Real.norm_eq_abs]
  have h₂ : (∫ x in a..b, f x) = ((∫ x in a..b, g x : ℝ) : ℂ) := by
    calc
      _ = ∫ x in a..b, (g x : ℂ) := intervalIntegral.integral_congr fun x hx =>
        (hg x (uIcc_of_le hab ▸ hx)).symm
      _ = _ := by
        rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
        exact integral_complex_ofReal
  rw [h₁, h₂, Complex.norm_real, Real.norm_eq_abs]
  exact integral_abs_eq_abs_integral_of_nonvanishing hab (Complex.continuous_re.comp_continuousOn hf) hgn

end AnalyticNumberTheory.AnalyticTools
