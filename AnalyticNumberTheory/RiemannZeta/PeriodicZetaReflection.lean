import AnalyticNumberTheory.RiemannZeta.HurwitzBernoulliFunctionalEquation

/-! # Inverting the pair of Hurwitz functional equations -/

noncomputable section
open Set Real Complex Filter HurwitzZeta
open scoped Topology
namespace AnalyticNumberTheory.RiemannZeta

/-- The Fourier phases with the opposite signs pair the two shifted Hurwitz
functions in the reflected periodic zeta equation. -/
def periodicZetaReflectionFactor (a : UnitAddCircle) (s : ℂ) : ℂ :=
  (2*(π:ℂ))^(-s)*(Complex.exp ((π:ℂ)*I*s/2)*hurwitzZeta a s+
    Complex.exp (-(π:ℂ)*I*s/2)*hurwitzZeta (-a) s)

private theorem forward_on_strip (a : UnitAddCircle) {s : ℂ} (h₀ : 0<s.re) (h₁ : s.re<1) :
    hurwitzZeta a s=(2*(π:ℂ))^(-(1-s))*Complex.Gamma (1-s)*
      (Complex.exp (-(π:ℂ)*I*(1-s)/2)*expZeta a (1-s)+
       Complex.exp ((π:ℂ)*I*(1-s)/2)*expZeta (-a) (1-s)) := by
  let b := AddCircle.equivIoc (1:ℝ) 0 a
  have hb : (b:ℝ)∈Ioc (0:ℝ) 1 := by simpa using b.property
  have hn (n : ℕ) : 1-s≠ -(n:ℂ) := by
    intro e;have h := congrArg Complex.re e;simp only [sub_re,one_re,neg_re,natCast_re] at h
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hn' : 1-s≠1 := by intro e;have h:=congrArg Complex.re e;simp at h;linarith
  have H := hurwitzZeta_one_sub_of_bernoulli hb hn (Or.inl hn')
  simpa only [b,AddCircle.coe_equivIoc,show 1-(1-s)=s by ring] using H

private theorem gamma_scale_cancel {s : ℂ} (h₀ : 0<s.re) (h₁ : s.re<1) :
    ((2*(π:ℂ))^(-s)*Complex.Gamma s)*((2*(π:ℂ))^(-(1-s))*Complex.Gamma (1-s))*
      (2*Complex.sin (π*s))=1 := by
  have hπ : (2*(π:ℂ))≠0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hi := Complex.Gamma_mul_Gamma_one_sub s
  have hs : Complex.sin (π*s)≠0 := by
    intro e;rw [e,div_zero] at hi
    exact (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos h₀)
      (Complex.Gamma_ne_zero_of_re_pos (by simpa using sub_pos.mpr h₁))) hi
  have hpow : (2*(π:ℂ))^(-s)*(2*(π:ℂ))^(-(1-s))=(2*(π:ℂ))⁻¹ := by
    rw [←Complex.cpow_add _ _ hπ,show -s+ -(1-s)= -1 by ring,Complex.cpow_neg_one]
  calc
    _ = ((2*(π:ℂ))^(-s)*(2*(π:ℂ))^(-(1-s)))*(Complex.Gamma s*Complex.Gamma (1-s)*Complex.sin (π*s))*2 := by ring
    _ = _ := by rw [hpow,(eq_div_iff hs).mp hi];field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Inverting the two Hurwitz equations on the critical strip gives the
reflection formula for periodic zeta. Euler reflection cancels the determinant. -/
theorem expZeta_one_sub_of_hurwitz_on_strip (a : UnitAddCircle) {s : ℂ} (h₀ : 0<s.re) (h₁ : s.re<1) :
    expZeta a (1-s)=Complex.Gamma s*periodicZetaReflectionFactor a s := by
  let P := Complex.exp ((π:ℂ)*I*s/2)
  let M := Complex.exp (-(π:ℂ)*I*s/2)
  have hp : Complex.exp ((π:ℂ)*I*(1-s)/2)=I*M := by
    rw [show (π:ℂ)*I*(1-s)/2=π/2*I+(-(π:ℂ)*I*s/2) by ring,Complex.exp_add,Complex.exp_pi_div_two_mul_I]
  have hm : Complex.exp (-(π:ℂ)*I*(1-s)/2)= -I*P := by
    rw [show -(π:ℂ)*I*(1-s)/2= -π/2*I+(π:ℂ)*I*s/2 by ring,Complex.exp_add,Complex.exp_neg_pi_div_two_mul_I]
  have hsin : 2*Complex.sin (π*s)=I*(M^2-P^2) := by
    have sq (z : ℂ) : Complex.exp z^2=Complex.exp (z+z) := by rw [pow_two,Complex.exp_add]
    dsimp only [P,M]
    rw [Complex.sin,sq,sq,show -(π:ℂ)*I*s/2+(-(π:ℂ)*I*s/2)= -(π*s)*I by ring,
      show (π:ℂ)*I*s/2+π*I*s/2=π*s*I by ring]
    ring
  have H := forward_on_strip a h₀ h₁
  have H' := forward_on_strip (-a) h₀ h₁
  rw [hp,hm] at H
  rw [hp,hm,neg_neg] at H'
  rw [periodicZetaReflectionFactor,H,H']
  change _=Complex.Gamma s*((2*(π:ℂ))^(-s)*(P*_+M*_))
  calc
    _ = (((2*(π:ℂ))^(-s)*Complex.Gamma s)*((2*(π:ℂ))^(-(1-s))*Complex.Gamma (1-s))*
        (2*Complex.sin (π*s)))*expZeta a (1-s) := by rw [gamma_scale_cancel h₀ h₁,one_mul]
    _ = _ := by rw [hsin];ring

end AnalyticNumberTheory.RiemannZeta
