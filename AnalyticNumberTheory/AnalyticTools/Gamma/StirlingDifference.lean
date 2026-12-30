import AnalyticNumberTheory.AnalyticTools.Gamma.StirlingRecurrence
import AnalyticNumberTheory.AnalyticTools.Summation.IntegerEulerMaclaurin

/-! # Stirling remainders with a difference of periodic Bernoulli kernels -/

noncomputable section
open Complex MeasureTheory Filter Set
open scoped Topology
open AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.AnalyticTools.Gamma

/-- The constant numerator in a shifted inverse power gives an elementary integral. -/
theorem integral_inv_shift_pow {p : ℕ} (hp : 0 < p) {s : ℂ} (hs : s ∈ slitPlane) :
    (∫ t in Ioi (0:ℝ), (((t:ℂ)+s)^(p+1))⁻¹) = ((p:ℂ)*s^p)⁻¹ := by
  have hi : IntegrableOn (fun t : ℝ => (((t:ℂ)+s)^(p+1))⁻¹) (Ioi 0) := by
    simpa using integrable_stirlingBernoulliIntegrand 0 hp hs
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let A (t : ℝ) := -((n+1:ℕ):ℂ)⁻¹ * (((t:ℂ)+s)^(n+1))⁻¹
  have hd (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
      HasDerivAt A ((((t:ℂ)+s)^(n+1+1))⁻¹) t := by
    have hn := ofReal_add_ne_zero_of_mem_slitPlane hs ht
    have hd : HasDerivAt (fun t : ℝ => (t:ℂ)+s) 1 t := ofRealCLM.hasDerivAt.add_const s
    convert (((hd.pow (n+1)).inv (pow_ne_zero _ hn)).const_mul (-((n+1:ℕ):ℂ)⁻¹)) using 1
    simp only [Pi.pow_apply, Nat.add_sub_cancel, mul_one, pow_succ]
    field_simp [hn]
  have hnorm : Tendsto (fun t : ℝ => ‖(t:ℂ)+s‖) atTop atTop := by
    have hreal : Tendsto (fun t : ℝ => t+s.re) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    exact tendsto_atTop_mono (fun t => by simpa using re_le_norm ((t:ℂ)+s)) hreal
  have ht : Tendsto A atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => (((t:ℂ)+s)^(n+1))⁻¹) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact ((tendsto_pow_atTop (Nat.succ_ne_zero n)).comp hnorm).inv_tendsto_atTop.congr
        (fun t => by simp)
    simpa only [A, mul_zero] using h0.const_mul (-((n+1:ℕ):ℂ)⁻¹)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht]
  simp [A, mul_comm]

/-- The constant part and the oscillating part are combined before integration.
The denominator is of degree p+1. -/
def stirlingDifference (j p : ℕ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (0:ℝ), ((bernoulliKernel j 0 - bernoulliKernel j t : ℝ):ℂ) / ((t:ℂ)+s)^(p+1)

private theorem const_kernel_integrable (j : ℕ) {p : ℕ} (hp : 0 < p) {s : ℂ} (hs : s ∈ slitPlane) :
    IntegrableOn (fun t : ℝ => (bernoulliKernel j 0 : ℂ) / ((t:ℂ)+s)^(p+1)) (Ioi 0) := by
  simpa [div_eq_mul_inv, IntegrableOn] using
    (integrable_stirlingBernoulliIntegrand 0 hp hs).const_mul (bernoulliKernel j 0 : ℂ)

/-- Absolute integrability for each kernel order and each positive exponent index. -/
theorem integrableOn_stirlingDifference (j : ℕ) {p : ℕ} (hp : 0 < p) {s : ℂ} (hs : s ∈ slitPlane) :
    IntegrableOn (fun t : ℝ => ((bernoulliKernel j 0 - bernoulliKernel j t : ℝ):ℂ) /
      ((t:ℂ)+s)^(p+1)) (Ioi 0) := by
  simp only [ofReal_sub, sub_div]
  exact (const_kernel_integrable j hp hs).sub (integrable_stirlingBernoulliIntegrand j hp hs)

/-- Splitting off the value at zero recovers the isolated Bernoulli term. -/
theorem stirlingDifference_eq (j : ℕ) {p : ℕ} (hp : 0 < p) {s : ℂ} (hs : s ∈ slitPlane) :
    stirlingDifference j p s = (bernoulliKernel j 0 : ℂ) / ((p:ℂ)*s^p) -
      stirlingBernoulliIntegral j (p+1) s := by
  simp only [stirlingDifference, ofReal_sub, sub_div]
  rw [integral_sub (const_kernel_integrable j hp hs) (integrable_stirlingBernoulliIntegrand j hp hs)]
  simp only [stirlingBernoulliIntegral, div_eq_mul_inv, integral_const_mul, integral_inv_shift_pow hp hs]

/-- Two integrations by parts express the ordinary even kernel integral as a
difference integral two orders higher. The odd endpoint vanishes. -/
theorem even_stirlingBernoulliIntegral_eq_difference {m p : ℕ} (hm : 1 ≤ m) (hp : 0 < p)
    {s : ℂ} (hs : s ∈ slitPlane) :
    stirlingBernoulliIntegral (2*m) (p+1) s =
      -((p+1:ℕ):ℂ) * (p+2:ℕ) * stirlingDifference (2*(m+1)) (p+2) s := by
  have ho : bernoulliKernel (2*m+1) 0 = 0 := by simpa using bernoulliKernel_odd_intCast hm 0
  rw [stirlingBernoulliIntegral_step (by omega) hp hs, ho,
    stirlingBernoulliIntegral_step (by omega) (Nat.succ_pos p) hs,
    stirlingDifference_eq _ (by omega) hs, Nat.mul_succ]
  have hn : ((p+2:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [ofReal_zero, neg_zero, zero_div, zero_add]
  rw [← div_div]
  field_simp [slitPlane_ne_zero hs, hn]
  ring

end AnalyticNumberTheory.AnalyticTools.Gamma
