import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.ReflectedCauchyKernel
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.CaratheodoryCoefficients

/-! # Interior derivative bounds from the boundary real part -/

noncomputable section
open Metric Complex Set
open scoped ComplexConjugate
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

variable {f : ℂ → ℂ} {c w : ℂ} {R r M : ℝ} {k : ℕ}

/-- Every positive derivative at an interior point is an angular integral of
the real part of the boundary values, shifted by an arbitrary real constant. -/
theorem circleAverage_interiorCauchyKernel_mul_re_sub (hk : 0 < k)
    (hw : w ∈ ball c R) (hf : DiffContOnCl ℂ f (ball c R)) (M : ℝ) :
    Real.circleAverage (fun z => interiorCauchyKernel k c w z *
      ((2*((f z).re-M):ℝ):ℂ)) c R = iteratedDeriv k f w / (k.factorial:ℂ) := by
  have hR := dist_nonneg.trans_lt (mem_ball.mp hw)
  let g := fun z => ((2*M:ℝ):ℂ) - f z
  have hg : DiffContOnCl ℂ g (ball c R) := hf.const_sub _
  have hg' : ContinuousOn (fun z => conj (g z)) (sphere c R) :=
    conjCLE.continuous.comp_continuousOn (continuousOn_sphere_of_diffContOnCl hR hg)
  have hK := continuousOn_interiorCauchyKernel k hw
  have he (z : ℂ) : ((2*((f z).re-M):ℝ):ℂ) = f z - conj (g z) := by
    dsimp only [g]
    rw [map_sub, conj_ofReal, sub_sub_eq_add_sub, add_conj]
    push_cast
    ring
  simp_rw [he, mul_sub]
  rw [Real.circleAverage_fun_sub
    (f₁ := fun z => interiorCauchyKernel k c w z * f z)
    (f₂ := fun z => interiorCauchyKernel k c w z * conj (g z))
    ((hK.mul (continuousOn_sphere_of_diffContOnCl hR hf)).circleIntegrable hR.le)
    ((hK.mul hg').circleIntegrable hR.le), circleAverage_interiorCauchyKernel_mul k hw hf,
    circleAverage_interiorCauchyKernel_mul_conj hk hw hg, sub_zero]

/-- Borel–Carathéodory derivative bound on a smaller disk, assuming only a
real-part bound on the outer circle. The constant is independent of k. -/
theorem norm_iteratedDeriv_le_of_re_le_sphere (hk : 0 < k) (hr : 0 ≤ r) (hrR : r < R)
    (hf : DiffContOnCl ℂ f (ball c R)) (hM : ∀ z ∈ sphere c R, (f z).re ≤ M)
    (hw : w ∈ closedBall c r) :
    ‖iteratedDeriv k f w‖ ≤ 2*(k.factorial:ℝ)*R/(R-r)^(k+1) * (M-(f c).re) := by
  have hR := hr.trans_lt hrR
  have hw' := closedBall_subset_ball hrR hw
  let F := fun z => interiorCauchyKernel k c w z * ((2*((f z).re-M):ℝ):ℂ)
  let C := 2*R/(R-r)^(k+1)
  have hc := continuousOn_sphere_of_diffContOnCl hR hf
  have hre : ContinuousOn (fun z => (f z).re) (sphere c R) :=
    continuous_re.comp_continuousOn hc
  have hF : ContinuousOn F (sphere c R) :=
    (continuousOn_interiorCauchyKernel k hw').mul (continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul (hre.sub continuousOn_const)))
  have h₁ := hF.norm.circleIntegrable hR.le
  have h₂ : CircleIntegrable (fun z => C • (M-(f z).re)) c R :=
    (continuousOn_const.mul (continuousOn_const.sub hre)).circleIntegrable hR.le
  have hb : ∀ z ∈ sphere c |R|, ‖F z‖ ≤ C • (M-(f z).re) := by
    intro z hz
    rw [abs_of_pos hR] at hz
    unfold F C
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_mul, abs_two,
      abs_of_nonpos (sub_nonpos.mpr (hM z hz)), smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (norm_interiorCauchyKernel_le k hr hrR hw hz)
      (mul_nonneg zero_le_two (neg_nonneg.mpr (sub_nonpos.mpr (hM z hz))))).trans_eq ?_
    ring
  have h : ‖Real.circleAverage F c R‖ ≤ C * (M-(f c).re) := by
    refine Real.norm_circleAverage_le_circleAverage_norm.trans
      ((Real.circleAverage_mono h₁ h₂ hb).trans_eq ?_)
    rw [Real.circleAverage_fun_smul, circleAverage_sub_re hR hf M, smul_eq_mul]
  unfold F C at h
  rw [circleAverage_interiorCauchyKernel_mul_re_sub hk hw' hf M,
    norm_div, norm_natCast, div_le_iff₀ (by positivity)] at h
  exact h.trans_eq (by ring)

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
