import AnalyticNumberTheory.AnalyticTools.LipschitzSummation

/-! # The shifted Lipschitz formula on a vertical lattice -/

noncomputable section
open Complex Real Set
namespace AnalyticNumberTheory.AnalyticTools

/-- The complex-power series on the vertical lattice is absolutely convergent after
any real additive twist when Re s > 1. -/
theorem summable_lipschitz_twisted_row (a : ℝ) (z : ℂ) {s : ℂ} (hs : 1<s.re) :
    Summable (fun n : ℤ => Complex.exp (2*π*I*(n:ℂ)*(a:ℂ))/(z+(n:ℂ)*I)^s) := by
  apply summable_norm_iff.mp
  apply (summable_unit_lattice_cpow z I Complex.norm_I hs).norm.congr
  intro n
  rw [div_eq_mul_inv,←Complex.cpow_neg,norm_mul]
  have ht : ‖Complex.exp (2*π*I*(n:ℂ)*(a:ℂ))‖=1 := by simp [Complex.norm_exp,Complex.mul_re]
  rw [ht,one_mul,mul_comm I]

/-- The exponentially damped positive series in Lipschitz's formula converges absolutely
for every complex s when Re z > 0 and the shift is positive. -/
theorem summable_lipschitz_damped_series (s : ℂ) {z : ℂ} (hz : 0<z.re) {a : ℝ} (ha : 0<a) :
    Summable (fun k : ℕ => ((k:ℂ)+(a:ℂ))^(s-1)*Complex.exp (-(2*(π:ℂ)*z)*((k:ℂ)+(a:ℂ)))) := by
  apply summable_shifted_gamma_density s _ ha
  simpa [Complex.mul_re] using mul_pos (show 0<2*π by positivity) hz

/-- Shifted Lipschitz summation for 0 < a ≤ 1 and Re z > 0. The phases on the vertical
lattice are dual to the offset k+a in the exponentially damped positive series. -/
theorem lipschitz_summation_shifted {a : ℝ} (ha : a∈Ioc (0:ℝ) 1)
    {s z : ℂ} (hs : 1<s.re) (hz : 0<z.re) :
    (∑' n : ℤ,Complex.exp (2*π*I*(n:ℂ)*(a:ℂ))/(z+(n:ℂ)*I)^s) =
      (2*(π:ℂ))^s/Complex.Gamma s *
        ∑' k : ℕ,((k:ℂ)+(a:ℂ))^(s-1)*Complex.exp (-(2*(π:ℂ)*z)*((k:ℂ)+(a:ℂ))) := by
  let c : ℂ := 2*π
  let row (n : ℤ) := Complex.exp (2*π*I*(n:ℂ)*(a:ℂ))/(z+(n:ℂ)*I)^s
  have hpos : (0:ℝ)<2*π := by positivity
  have hc : c≠0 := by dsimp only [c];exact_mod_cast hpos.ne'
  have hc_arg : c.arg=0 := by
    change (2*(π:ℂ)).arg=0
    rw [←Complex.ofReal_ofNat (n:=2),←Complex.ofReal_mul,Complex.arg_ofReal_of_nonneg hpos.le]
  have hIz : 0<(I*z).im := by simpa [Complex.mul_im] using hz
  have H := lipschitz_summation_laplace_shifted hs hIz ha
  have hsplit (n : ℤ) : (-2*π*I*(I*z+(n:ℂ)))^(-s)*Complex.exp (-(2*π*I)*(n:ℂ)*(a:ℂ)) =
      c^(-s)*row (-n) := by
    have h₁ : -2*π*I*(I*z+(n:ℂ))=c*(z+((-n:ℤ):ℂ)*I) := by
      dsimp only [c];push_cast;ring_nf;simp [Complex.I_sq]
    have h₂ : (c*(z+((-n:ℤ):ℂ)*I))^(-s)=c^(-s)*(z+((-n:ℤ):ℂ)*I)^(-s) := by
      apply Complex.mul_cpow;rw [hc_arg,zero_add]
      exact ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩
    dsimp only [row]
    rw [h₁,h₂,div_eq_mul_inv,←Complex.cpow_neg]
    push_cast;ring_nf
  have harg (t : ℂ) : 2*π*I*(I*z)*t= -(2*(π:ℂ)*z)*t := by ring_nf;simp [Complex.I_sq]
  simp_rw [harg,hsplit] at H
  rw [tsum_mul_left,tsum_comp_neg,Complex.cpow_neg] at H
  rw [H]
  change (∑' n : ℤ,row n)=c^s/Complex.Gamma s*((c^s)⁻¹*(∑' n : ℤ,row n)*Complex.Gamma s)
  field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hc),Complex.Gamma_ne_zero_of_re_pos (zero_lt_one.trans hs)]

end AnalyticNumberTheory.AnalyticTools
