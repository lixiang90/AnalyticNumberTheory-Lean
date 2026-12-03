import AnalyticNumberTheory.RiemannZeta.HurwitzFrequencyWindow
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Integrating the translated second periodic Bernoulli function in Fourier modes -/

noncomputable section
open Real Complex Filter Set MeasureTheory
open scoped Topology Interval
open AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.RiemannZeta

/-- The common coefficient of the two modes at frequencies ±2π(n+1) in b₂. -/
def bernoulliFourierWeight (n : ℕ) : ℝ := 1/(4*π^2*((n:ℝ)+1)^2)

/-- Both signs of a nonzero frequency have the same positive radial weight. -/
theorem bernoulliFourierWeight_pos (n : ℕ) : 0<bernoulliFourierWeight n := by
  unfold bernoulliFourierWeight;positivity

/-- The quadratic decay of the Fourier weights gives an absolutely summable majorant. -/
theorem summable_bernoulliFourierWeight : Summable bernoulliFourierWeight := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  apply (h.mul_left (1/(4*π^2))).congr
  intro n
  simp [bernoulliFourierWeight,mul_inv_rev,one_div,mul_comm,mul_assoc,mul_left_comm]

/-- Pointwise Fourier expansion of the translated Bernoulli function times a Dirichlet monomial. -/
theorem hasSum_bernoulliFourierMode (a t : ℝ) (s : ℂ) :
    HasSum (fun n => (bernoulliFourierWeight n:ℂ)*hurwitzPair a n (fun ω => hurwitzMode s ω t))
      ((bernoulliKernel 2 (t-a):ℂ)*(t:ℂ)^(-s)) := by
  apply ((hasSum_bernoulliKernel_two_exp (t-a)).mul_right ((t:ℂ)^(-s))).congr_fun
  intro n
  simp only [bernoulliFourierWeight,hurwitzPair,hurwitzShift_mul_mode,hurwitzOmega,neg_mul,Complex.ofReal_neg]
  ring

/-- At a finite upper endpoint the Fourier series can be integrated down to the
power singularity at zero throughout Re s < 1. -/
theorem hasSum_integral_bernoulliFourierMode (a : ℝ) {s : ℂ} (hs : s.re<1) {x : ℝ} (hx : 0≤x) :
    HasSum (fun n => (bernoulliFourierWeight n:ℂ)*hurwitzPair a n (fun ω => ∫ t in 0..x,hurwitzMode s ω t))
      (∫ t in 0..x,(bernoulliKernel 2 (t-a):ℂ)*(t:ℂ)^(-s)) := by
  let F (n : ℕ) (t : ℝ) := (bernoulliFourierWeight n:ℂ)*hurwitzPair a n (fun ω => hurwitzMode s ω t)
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ:=volume) (a:=0) (b:=x) (F:=F)
    (f:=fun t : ℝ => (bernoulliKernel 2 (t-a):ℂ)*(t:ℂ)^(-s))
    (fun n t => (bernoulliFourierWeight n*2)*t^(-s.re))
    (fun n => by dsimp only [F,hurwitzPair,hurwitzMode];fun_prop)
    (by
      intro n;apply ae_of_all;intro t ht;rw [uIoc_of_le hx] at ht
      dsimp only [F,hurwitzPair]
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (bernoulliFourierWeight_pos n).le]
      have hpair := norm_add_le (hurwitzShift a (hurwitzOmega n)*hurwitzMode s (hurwitzOmega n) t)
        (hurwitzShift a (-hurwitzOmega n)*hurwitzMode s (-hurwitzOmega n) t)
      simp only [norm_mul,norm_hurwitzShift,one_mul,norm_hurwitzMode _ _ ht.1] at hpair
      apply (mul_le_mul_of_nonneg_left hpair (bernoulliFourierWeight_pos n).le).trans_eq
      ring)
    (ae_of_all _ fun t _ => (summable_bernoulliFourierWeight.mul_right 2).mul_right _)
    (by
      simp_rw [tsum_mul_right]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -s.re)).const_mul _)
    (ae_of_all _ fun t _ => hasSum_bernoulliFourierMode a t s)
  apply h.congr_fun
  intro n
  change _ = ∫ t in 0..x,(bernoulliFourierWeight n:ℂ)*_
  simp only [hurwitzPair,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_add ((hurwitzMode_integrable_at_zero hs _ hx).const_mul _)
    ((hurwitzMode_integrable_at_zero hs _ hx).const_mul _)]
  simp only [intervalIntegral.integral_const_mul]

end AnalyticNumberTheory.RiemannZeta
