import AnalyticNumberTheory.AnalyticTools.Summation.LogarithmicAbelTransform
import AnalyticNumberTheory.PrimeDistribution.ArithmeticProgressions

/-! # Uniform removal of the prime logarithm in a residue class -/

noncomputable section

open MeasureTheory Set
open AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.PrimeDistribution

/-- A differentiable approximation F to θ on the entire interval [2,x] gives
the π approximation F(2)/log 2 + ∫ F'(t)/log t with error at most E/log 2. -/
theorem abs_piAP_sub_density_integral_le {x E : ℝ} (hx : 2 ≤ x) (q a : ℕ) {F g : ℝ → ℝ}
    (hF : ∀ t ∈ Icc (2 : ℝ) x, HasDerivAt F (g t) t) (hg : ContinuousOn g (Icc 2 x))
    (H : ∀ t ∈ Icc (2 : ℝ) x, |thetaAP t q a-F t| ≤ E) :
    |piAP x q a-(F 2/Real.log 2+∫ t in (2 : ℝ)..x, g t/Real.log t)| ≤ E/Real.log 2 := by
  have hθ : Monotone (fun t : ℝ => thetaAP t q a) := fun _ _ h => thetaAP_mono h
  have hFC : ContinuousOn F (Icc 2 x) := fun t ht => (hF t ht).continuousAt.continuousWithinAt
  rw [← logarithmicAbelTransform_of_hasDerivAt hx hF hg,piAP_eq_thetaAP_div_log_add_integral hx]
  exact abs_logarithmicAbelTransform_sub_le hx (hθ.monotoneOn _).intervalIntegrable
    (hFC.intervalIntegrable_of_Icc hx) H

/-- A linear θ main term gives the usual logarithmic integral for the ordinary
prime count. Its normalization Li(2)=0 costs the explicit lower-endpoint term. -/
theorem abs_piAP_sub_logIntegral_of_uniform_theta {x E : ℝ} (hx : 2 ≤ x) (q a : ℕ)
    (H : ∀ t ∈ Icc (2 : ℝ) x, |thetaAP t q a-t/q.totient| ≤ E) :
    |piAP x q a-logIntegral x/q.totient| ≤ (E+2/(q.totient : ℝ))/Real.log 2 := by
  let m : ℝ := q.totient
  have hd (t : ℝ) (_ht : t ∈ Icc (2 : ℝ) x) : HasDerivAt (fun u : ℝ => u/m) (1/m) t :=
    (hasDerivAt_id' t).div_const m
  have h := abs_piAP_sub_density_integral_le hx q a hd continuousOn_const H
  have hi : (∫ t in (2 : ℝ)..x, (1/m)/Real.log t) = logIntegral x/m := by
    simp only [logIntegral,div_eq_mul_inv,one_mul,mul_one,intervalIntegral.integral_const_mul,mul_comm]
  rw [hi] at h
  have hpos : 0 ≤ 2/m/Real.log 2 := by dsimp [m]; positivity
  calc
    _ = |(piAP x q a-(2/m/Real.log 2+logIntegral x/m)) + 2/m/Real.log 2| := by congr 1; ring
    _ ≤ |piAP x q a-(2/m/Real.log 2+logIntegral x/m)| + |2/m/Real.log 2| := abs_add_le _ _
    _ ≤ _ := by rw [abs_of_nonneg hpos]; exact (add_le_add h le_rfl).trans_eq (by dsimp [m]; ring)

end AnalyticNumberTheory.PrimeDistribution
