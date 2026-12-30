import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.InteriorCauchyKernel

/-! # Holomorphic reflection of the derivative kernel from a circle -/

noncomputable section
open Metric Complex Set
open scoped ComplexConjugate
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- The holomorphic extension of the conjugate of the angular derivative kernel. -/
def reflectedCauchyKernel (k : ℕ) (c w : ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  (R:ℂ)^2 * (z-c)^k / ((R:ℂ)^2 - conj (w-c)*(z-c))^(k+1)

variable {c w z : ℂ} {R : ℝ} {k : ℕ}

/-- On the circle, reflection gives the conjugate of the kernel. -/
theorem reflectedCauchyKernel_on_sphere (k : ℕ) (hR : 0 < R) (hz : z ∈ sphere c R) :
    reflectedCauchyKernel k c w R z = conj (interiorCauchyKernel k c w z) := by
  have hzc : z-c ≠ 0 := sub_ne_zero.mpr (ne_of_mem_sphere hz hR.ne')
  have h : (R:ℂ)^2 = (z-c)*conj (z-c) := by
    rw [mul_conj, normSq_eq_norm_sq, mem_sphere_iff_norm.mp hz, ofReal_pow]
  have he : (R:ℂ)^2 - conj (w-c)*(z-c) = (z-c)*conj (z-w) := by
    rw [h, map_sub, map_sub, map_sub]
    ring
  rw [reflectedCauchyKernel, interiorCauchyKernel, map_div₀, map_pow, he, mul_pow,
    h, show (z-c)*conj (z-c)*(z-c)^k = (z-c)^(k+1)*conj (z-c) by ring,
    mul_div_mul_left _ _ (pow_ne_zero _ hzc)]

/-- Reflection moves the singularity outside the closed disk. -/
theorem differentiableOn_reflectedCauchyKernel (k : ℕ) (hw : w ∈ ball c R) :
    DifferentiableOn ℂ (reflectedCauchyKernel k c w R) (closedBall c R) := by
  have hn : Differentiable ℂ (fun z : ℂ => (R:ℂ)^2*(z-c)^k) :=
    ((differentiable_id.sub_const c).pow k).const_mul _
  have hd : Differentiable ℂ (fun z : ℂ => ((R:ℂ)^2 - conj (w-c)*(z-c))^(k+1)) :=
    (((differentiable_id.sub_const c).const_mul _).const_sub _).pow _
  exact hn.differentiableOn.div hd.differentiableOn fun _ hz =>
    pow_ne_zero _ (reflectedCauchyDenominator_ne_zero hw hz)

/-- For strictly positive derivative order the reflected kernel vanishes at the center. -/
theorem reflectedCauchyKernel_center (hk : 0 < k) (c w : ℂ) (R : ℝ) :
    reflectedCauchyKernel k c w R c = 0 := by
  simp [reflectedCauchyKernel, zero_pow hk.ne']

/-- Conjugate boundary values make no contribution to any positive derivative,
even away from the center. -/
theorem circleAverage_interiorCauchyKernel_mul_conj {f : ℂ → ℂ} (hk : 0 < k)
    (hw : w ∈ ball c R) (hf : DiffContOnCl ℂ f (ball c R)) :
    Real.circleAverage (fun z => interiorCauchyKernel k c w z * conj (f z)) c R = 0 := by
  have hR := dist_nonneg.trans_lt (mem_ball.mp hw)
  let g := fun z => reflectedCauchyKernel k c w R z * f z
  have hd := differentiableOn_reflectedCauchyKernel k hw
  have hg : DiffContOnCl ℂ g (ball c R) := DiffContOnCl.mk_ball
    ((hd.mono ball_subset_closedBall).mul hf.differentiableOn)
    (hd.continuousOn.mul hf.continuousOn_ball)
  have hm : Real.circleAverage g c R = 0 := by
    have hg' : DiffContOnCl ℂ g (ball c |R|) := by rwa [abs_of_pos hR]
    rw [hg'.circleAverage]
    simp only [g, reflectedCauchyKernel_center hk, zero_mul]
  have he : EqOn (fun z => interiorCauchyKernel k c w z * conj (f z))
      (conjCLE.toContinuousLinearMap ∘ g) (sphere c |R|) := by
    intro z hz
    rw [abs_of_pos hR] at hz
    change _ = conj (reflectedCauchyKernel k c w R z * f z)
    rw [map_mul, reflectedCauchyKernel_on_sphere k hR hz, conj_conj]
  have hi := (continuousOn_sphere_of_diffContOnCl hR hg).circleIntegrable hR.le
  rw [Real.circleAverage_congr_sphere he, conjCLE.toContinuousLinearMap.circleAverage_comp_comm hi,
    hm, map_zero]

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
