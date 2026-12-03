import AnalyticNumberTheory.RiemannZeta.BernoulliFourierMellin
import Mathlib.Analysis.Normed.Group.Tannery
import AnalyticNumberTheory.RiemannZeta.HurwitzModeTruncation
import AnalyticNumberTheory.RiemannZeta.HurwitzBernoulliStrips

/-! # Fourier–Mellin expansion of Hurwitz zeta from the second Bernoulli integral -/

noncomputable section
open Real Complex Set Filter MeasureTheory HurwitzZeta
open scoped Topology
open AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.RiemannZeta

/-- For 0 < Re s < 1 the integral of the translated b₂ function against t⁻ˢ
converges to the paired Fourier–Mellin series. -/
theorem tendsto_bernoulliFourierMellin (a : ℝ) {s : ℂ} (h₀ : 0<s.re) (h₁ : s.re<1) :
    Tendsto (fun x : ℝ => ∫ t in 0..x,(bernoulliKernel 2 (t-a):ℂ)*(t:ℂ)^(-s)) atTop
      (𝓝 (∑' n, (bernoulliFourierWeight n:ℂ)*hurwitzPair a n (hurwitzDualMode s))) := by
  let E (x : ℝ) (n : ℕ) := (bernoulliFourierWeight n:ℂ)*hurwitzPair a n (fun ω => hurwitzTail s ω x)
  let C := 1+‖s‖/s.re
  have hC : 0≤C := by dsimp [C];positivity
  have hbound {x : ℝ} (hx : 1≤x) (n : ℕ) : ‖E x n‖≤bernoulliFourierWeight n*(2*C) := by
    have hw : 1≤hurwitzOmega n :=
      one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three] : 1≤2*π) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    have htail (ω : ℝ) (hω : |ω|=hurwitzOmega n) : ‖hurwitzTail s ω x‖≤C := by
      have hp : 1≤|ω| := hω.ge.trans' hw
      have hn : ω≠0 := by intro e;rw [e,abs_zero] at hp;linarith
      have H := norm_hurwitzTail_le_of_parts h₀ h₁ hn (zero_lt_one.trans_le hx)
      apply (H.trans (div_le_self (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _) hC) hp)).trans
      exact mul_le_of_le_one_left hC (Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr h₀.le))
    dsimp only [E,hurwitzPair]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (bernoulliFourierWeight_pos n).le]
    apply mul_le_mul_of_nonneg_left _ (bernoulliFourierWeight_pos n).le
    apply (norm_add_le ..).trans
    simp only [norm_mul,norm_hurwitzShift,one_mul]
    linarith only [htail _ (abs_of_pos (hurwitzOmega_pos n)),htail _ ((abs_neg _).trans (abs_of_pos (hurwitzOmega_pos n)))]
  have hsum := summable_bernoulliFourierWeight.mul_right (2*C)
  have hlim (n : ℕ) : Tendsto (fun x : ℝ => E x n) atTop (𝓝 0) := by
    have hw := (hurwitzOmega_pos n).ne'
    have h := ((tendsto_hurwitzTail_zero h₀ h₁ hw).const_mul (hurwitzShift a (hurwitzOmega n))).add
      ((tendsto_hurwitzTail_zero h₀ h₁ (neg_ne_zero.mpr hw)).const_mul (hurwitzShift a (-hurwitzOmega n)))
    simpa [E,hurwitzPair] using h.const_mul (bernoulliFourierWeight n:ℂ)
  have hz := tendsto_tsum_of_dominated_convergence hsum hlim
    (by filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx using hbound hx)
  simp only [tsum_zero] at hz
  have H := hz.const_sub (∑' n,(bernoulliFourierWeight n:ℂ)*hurwitzPair a n (hurwitzDualMode s))
  rw [sub_zero] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hfinite := hasSum_integral_bernoulliFourierMode a h₁ (zero_le_one.trans hx)
  have ht := (hsum.of_norm_bounded (hbound hx)).hasSum
  have hfull : HasSum (fun n => (bernoulliFourierWeight n:ℂ)*hurwitzPair a n (hurwitzDualMode s))
      ((∫ t in 0..x,(bernoulliKernel 2 (t-a):ℂ)*(t:ℂ)^(-s))+∑' n,E x n) := by
    apply (hfinite.add ht).congr_fun
    intro n
    dsimp only [E,hurwitzPair,hurwitzTail,Pi.add_apply]
    ring
  rw [hfull.tsum_eq];abel

/-- In the starting strip the functional equation is the explicit sum of the two
gamma multipliers attached to each nonzero Bernoulli frequency. -/
theorem hurwitzZeta_eq_bernoulliFourierMellin {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) {s : ℂ}
    (hl : -2<s.re) (hr : s.re< -1) :
    hurwitzZeta a s= -(s*(s+1))*(∑' n,(bernoulliFourierWeight n:ℂ)*hurwitzPair a n (hurwitzDualMode (s+2))) := by
  apply tendsto_nhds_unique (tendsto_hurwitzZeta_secondBernoulliIntegral ha hl hr)
  exact (tendsto_bernoulliFourierMellin a (s:=s+2) (by simp;linarith) (by simp;linarith)).const_mul _

end AnalyticNumberTheory.RiemannZeta
