import AnalyticNumberTheory.RiemannZeta.HurwitzAbelCutoff
import AnalyticNumberTheory.RiemannZeta.LipschitzBoundaryValues
import AnalyticNumberTheory.RiemannZeta.HurwitzFourierUniqueness

/-! # The Hurwitz functional equation from Lipschitz summation -/

noncomputable section
open Set Real Complex Filter HurwitzZeta
open scoped Topology
open AnalyticNumberTheory.AnalyticTools
namespace AnalyticNumberTheory.RiemannZeta

/-- Comparison of the finite parts of the Lipschitz formula on 1 < Re s < 2.
The lattice side loses its zero mode and the damped side loses its gamma integral. -/
theorem hurwitzZeta_div_gamma_lipschitz_strip {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) {s : ℂ}
    (hl : 1<s.re) (hr : s.re<2) :
    hurwitzZeta a (1-s)/Complex.Gamma s=hurwitzFourierFactor a s := by
  let c : ℝ := 2*π
  have hc : 0<c := by dsimp [c];positivity
  have hpow : (c:ℂ)^s≠0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hc.ne'))
  have hΓ := Complex.Gamma_ne_zero_of_re_pos (zero_lt_one.trans hl)
  have hscale : Tendsto (fun x : ℝ => c*x) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa only [mul_zero,id_eq] using (Filter.TendstoNhdsWithinIoi.const_mul hc
      (tendsto_id (α:=ℝ) (x:=𝓝[>] 0)))
  have hlim := ((tendsto_dampedHurwitz_sub_gamma ha (zero_lt_one.trans hl) hr).comp hscale).const_mul
    ((c:ℂ)^s/Complex.Gamma s)
  have hrow := tendsto_lipschitz_row_sub_singular a hl
  have he : (Complex.exp (-(π:ℂ)*I*s/2)*expZeta a s+Complex.exp ((π:ℂ)*I*s/2)*expZeta (-(a:UnitAddCircle)) s)=
      (c:ℂ)^s/Complex.Gamma s*hurwitzZeta a (1-s) := by
    apply tendsto_nhds_unique hrow
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0<x)
    rw [lipschitz_summation_shifted ha hl (by simpa using hx : 0<(x:ℂ).re)]
    change (c:ℂ)^s/Complex.Gamma s*((∑' n : ℕ,_) - ((c*x:ℝ):ℂ)^(-s)*Complex.Gamma s)=_
    have hprod : ((c*x:ℝ):ℂ)^(-s)=(c:ℂ)^(-s)*(x:ℂ)^(-s) := by
      rw [Complex.ofReal_mul c x,Complex.mul_cpow_ofReal_nonneg hc.le hx.le]
    rw [hprod,Complex.cpow_neg (c:ℂ)]
    have hcancel : (c:ℂ)^s/Complex.Gamma s*((c:ℂ)^s)⁻¹=1/Complex.Gamma s := by field_simp
    rw [mul_sub,←mul_assoc _ _ (Complex.Gamma s),←mul_assoc _ _ ((x:ℂ)^(-s)),hcancel]
    rw [mul_right_comm _ _ (Complex.Gamma s),one_div,inv_mul_cancel₀ hΓ,one_mul]
    simp only [c,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [hurwitzFourierFactor,he,show 2*(π:ℂ)=(c:ℂ) by simp [c],Complex.cpow_neg]
  field_simp

/-- Analytic continuation of the Poisson–Lipschitz proof of the normalized
Hurwitz functional equation. This also gives the values at negative integers. -/
theorem hurwitzZeta_div_gamma_of_lipschitz {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) {s : ℂ}
    (h₀ : s≠0) (h₁ : s≠1 ∨ (a:UnitAddCircle)≠0) :
    hurwitzZeta a (1-s)/Complex.Gamma s=hurwitzFourierFactor a s := by
  let w : ℂ := 3/2
  have ho : IsOpen {z : ℂ | 1<z.re ∧ z.re<2} :=
    (isOpen_lt (continuous_const (y:=(1:ℝ))) Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re (continuous_const (y:=(2:ℝ))))
  apply hurwitzZeta_div_gamma_of_fourier_germ (w:=w) (by norm_num [w]) (Or.inl (by norm_num [w])) _ h₀ h₁
  exact eventually_of_mem (ho.mem_nhds (show 1<w.re ∧ w.re<2 by norm_num [w]))
    fun z hz => hurwitzZeta_div_gamma_lipschitz_strip ha hz.1 hz.2

/-- Hurwitz's functional equation obtained by Poisson summation of the shifted
gamma density, removal of the zero mode, and analytic continuation. -/
theorem hurwitzZeta_one_sub_of_lipschitz {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) {s : ℂ}
    (hv : ∀ n : ℕ,s≠ -(n:ℂ)) (h₁ : s≠1 ∨ (a:UnitAddCircle)≠0) :
    hurwitzZeta a (1-s)=(2*(π:ℂ))^(-s)*Complex.Gamma s*
      (Complex.exp (-(π:ℂ)*I*s/2)*expZeta a s+Complex.exp ((π:ℂ)*I*s/2)*expZeta (-(a:UnitAddCircle)) s) := by
  have H := (div_eq_iff (Complex.Gamma_ne_zero hv)).mp
    (hurwitzZeta_div_gamma_of_lipschitz ha (by simpa using hv 0) h₁)
  rw [H,hurwitzFourierFactor];ring

/-- The specialization a=1 of the Lipschitz proof gives the asymmetric Riemann
zeta functional equation with its cosine factor. -/
theorem riemannZeta_one_sub_of_lipschitz {s : ℂ} (hv : ∀ n : ℕ,s≠ -(n:ℂ)) (h₁ : s≠1) :
    riemannZeta (1-s)=2*(2*(π:ℂ))^(-s)*Complex.Gamma s*Complex.cos ((π:ℂ)*s/2)*riemannZeta s := by
  have H := hurwitzZeta_one_sub_of_lipschitz (a:=1) ⟨zero_lt_one,le_rfl⟩ hv (Or.inl h₁)
  rw [AddCircle.coe_period,neg_zero,hurwitzZeta_zero,expZeta_zero] at H
  rw [H,Complex.cos,show ((π:ℂ)*s/2)*I=π*I*s/2 by ring,
    show -((π:ℂ)*s/2)*I= -(π:ℂ)*I*s/2 by ring]
  ring

end AnalyticNumberTheory.RiemannZeta
