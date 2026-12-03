import AnalyticNumberTheory.DirichletSeries.PolylogKernel
import AnalyticNumberTheory.AnalyticTools.GeometricKernelIntegral
import AnalyticNumberTheory.AnalyticTools.MellinTail

/-! # Holomorphy in the spatial parameter of the polylogarithmic Mellin integral -/

noncomputable section
open Complex Real Set Filter MeasureTheory Asymptotics
open scoped Topology
open AnalyticNumberTheory.AnalyticTools
namespace AnalyticNumberTheory.DirichletSeries

private theorem argument_on_ray {S : Set ℝ} (hS : MeasurableSet S) (h₀ : S⊆Ici 0)
    {z s : ℂ} (hz : z∈polylogSlitPlane)
    (hi : IntegrableOn (fun t : ℝ => (Real.exp (-t):ℂ)*(t:ℂ)^(s-1)) S) :
    DifferentiableAt ℂ (fun w : ℂ => ∫ t in S,polylogMellinKernel w t*(t:ℂ)^(s-1)) z := by
  let W (t : ℝ) := (t:ℂ)^(s-1)
  let U (t : ℝ) := (Real.exp (-t):ℂ)
  have hW : Measurable W := by dsimp [W];fun_prop
  have hU : Measurable U := by dsimp [U];fun_prop
  have hI : IntegrableOn (fun t => ‖W t‖*‖U t‖) S := by
    change Integrable (fun t : ℝ => ‖W t‖*‖U t‖) (volume.restrict S)
    simpa only [W,U,norm_mul,mul_comm] using hi.norm
  obtain ⟨d,hd,h⟩ := exists_polylog_denominator_lower_bound hz
  have hsep : ∀ᵐ t ∂volume.restrict S,‖U t‖≤1 ∧ d≤‖1-z*U t‖ := by
    filter_upwards [ae_restrict_mem hS] with t ht
    have e : Real.exp (-t)∈Icc (0:ℝ) 1 := ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h₀ ht))⟩
    exact ⟨by simpa only [U,Complex.norm_real,Real.norm_of_nonneg e.1] using e.2,h _ e⟩
  have H := (hasDerivAt_integral_geometricQuotient hW hU hI hd zero_le_one hsep).differentiableAt
  simpa only [polylogMellinKernel,W,U,Complex.ofReal_exp,Complex.ofReal_neg,mul_comm ((_:ℝ):ℂ) _,
    mul_comm (_^(_:ℂ)) _] using H

/-- On Re s>0 the absolute Mellin integral is holomorphic in its spatial
parameter throughout the slit plane. -/
theorem differentiableAt_polylogMellin_argument {s z : ℂ} (hs : 0<s.re) (hz : z∈polylogSlitPlane) :
    DifferentiableAt ℂ (fun w : ℂ => mellin (fun t : ℝ => polylogMellinKernel w t) s) z := by
  simpa only [mellin,smul_eq_mul,mul_comm (_^(_:ℂ)) _] using
    argument_on_ray measurableSet_Ioi Ioi_subset_Ici_self hz (Complex.GammaIntegral_convergent hs)

/-- With a positive cutoff the Mellin tail is holomorphic in the spatial
parameter at any weight, including weights of negative real part. -/
theorem differentiableAt_polylogMellinTail_argument {r : ℝ} (hr : 0<r) {z : ℂ} (hz : z∈polylogSlitPlane) (s : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => ∫ t in Ioi r,polylogMellinKernel w t*(t:ℂ)^(s-1)) z := by
  apply argument_on_ray measurableSet_Ioi (fun _ ht => (hr.trans ht).le) hz
  apply integrable_mellinTail (a:=1) zero_lt_one hr
  · fun_prop
  · refine isBigO_iff.mpr ⟨1,Eventually.of_forall fun t => ?_⟩
    simp only [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,neg_one_mul,one_mul,le_refl]

end AnalyticNumberTheory.DirichletSeries
