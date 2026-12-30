import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.CauchyMeanCoefficients

/-! # Sharp Carathéodory coefficient inequality from the real boundary values -/

noncomputable section
open Metric Complex Set
open scoped ComplexConjugate
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

variable {f : ℂ → ℂ} {c : ℂ} {R : ℝ}

/-- Positive Taylor coefficients can be recovered from the real part alone.
Any real constant can be subtracted from the real part. -/
theorem circleAverage_re_sub_div_sub_pow {k : ℕ} (hk : 0 < k) (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (ball c R)) (M : ℝ) :
    Real.circleAverage (fun z => ((2*((f z).re-M) : ℝ) : ℂ)/(z-c)^k) c R =
      iteratedDeriv k f c / (k.factorial:ℂ) := by
  let g := fun z => ((2*M:ℝ):ℂ) - f z
  have hg : DiffContOnCl ℂ g (ball c R) := hf.const_sub _
  have hg' : ContinuousOn (fun z => conj (g z)) (sphere c R) :=
    conjCLE.continuous.comp_continuousOn (continuousOn_sphere_of_diffContOnCl hR hg)
  have he (z : ℂ) : ((2*((f z).re-M):ℝ):ℂ)/(z-c)^k =
      f z/(z-c)^k - conj (g z)/(z-c)^k := by
    rw [← sub_div]
    congr 1
    dsimp only [g]
    rw [map_sub, conj_ofReal, sub_sub_eq_add_sub, add_conj]
    push_cast
    ring
  simp_rw [he]
  rw [Real.circleAverage_fun_sub
    (circleIntegrable_div_sub_pow k hR (continuousOn_sphere_of_diffContOnCl hR hf))
    (circleIntegrable_div_sub_pow k hR hg'), circleAverage_div_sub_pow k hR hf,
    circleAverage_conj_div_sub_pow hk hR hg, sub_zero]

/-- The mean of the real deficit from M is its value at the center. -/
theorem circleAverage_sub_re (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (ball c R)) (M : ℝ) :
    Real.circleAverage (fun z => M - (f z).re) c R = M - (f c).re := by
  have hc := continuousOn_sphere_of_diffContOnCl hR hf
  have hf' : DiffContOnCl ℂ f (ball c |R|) := by rwa [abs_of_pos hR]
  have hre : Real.circleAverage (fun z => (f z).re) c R = (f c).re := by
    change Real.circleAverage (reCLM ∘ f) c R = _
    rw [reCLM.circleAverage_comp_comm (hc.circleIntegrable hR.le), hf'.circleAverage]
    rfl
  have hi : CircleIntegrable (fun z => (f z).re) c R :=
    (continuous_re.comp_continuousOn hc).circleIntegrable hR.le
  rw [Real.circleAverage_fun_sub (continuousOn_const.circleIntegrable hR.le) hi,
    Real.circleAverage_const, hre]

/-- Sharp Carathéodory coefficient bound on a disk. Only the real part on
the boundary is bounded; the factor two is independent of the coefficient index. -/
theorem norm_taylorCoeff_le_of_re_le {k : ℕ} (hk : 0 < k) (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (ball c R)) {M : ℝ} (hM : ∀ z ∈ sphere c R, (f z).re ≤ M) :
    ‖iteratedDeriv k f c / (k.factorial:ℂ)‖ ≤ 2/R^k * (M-(f c).re) := by
  have he : EqOn (fun z => ‖((2*((f z).re-M):ℝ):ℂ)/(z-c)^k‖)
      (fun z => (2/R^k) • (M-(f z).re)) (sphere c |R|) := by
    intro z hz
    rw [abs_of_pos hR] at hz
    have hn : ‖z-c‖ = R := mem_sphere_iff_norm.mp hz
    dsimp only
    rw [norm_div, norm_pow, hn, norm_real, Real.norm_eq_abs, abs_mul, abs_two,
      abs_of_nonpos (sub_nonpos.mpr (hM z hz)), smul_eq_mul]
    ring
  rw [← circleAverage_re_sub_div_sub_pow hk hR hf M]
  refine Real.norm_circleAverage_le_circleAverage_norm.trans_eq ?_
  rw [Real.circleAverage_congr_sphere he, Real.circleAverage_fun_smul,
    circleAverage_sub_re hR hf M, smul_eq_mul]

/-- The sharp estimate for the k-th derivative at the center of a disk.
The hypotheses only require continuity on the boundary. -/
theorem norm_iteratedDeriv_center_le_of_re_le_sphere {k : ℕ} (hk : 0 < k) (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (ball c R)) {M : ℝ} (hM : ∀ z ∈ sphere c R, (f z).re ≤ M) :
    ‖iteratedDeriv k f c‖ ≤ 2*(k.factorial:ℝ)/R^k * (M-(f c).re) := by
  have h := norm_taylorCoeff_le_of_re_le hk hR hf hM
  rw [norm_div, norm_natCast, div_le_iff₀ (by positivity)] at h
  exact h.trans_eq (by ring)

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
