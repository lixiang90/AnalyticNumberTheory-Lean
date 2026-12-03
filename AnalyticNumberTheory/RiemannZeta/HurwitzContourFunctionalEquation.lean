import AnalyticNumberTheory.RiemannZeta.HurwitzResidueFourier
import AnalyticNumberTheory.RiemannZeta.HurwitzHankelValues

/-! # Hurwitz's functional equation from the residues of the Hankel integral -/

noncomputable section
open Set Real Complex Filter HurwitzZeta
open scoped Topology
namespace AnalyticNumberTheory.RiemannZeta

/-- The Fourier side of the Hurwitz functional equation with its Gamma factor removed. -/
def hurwitzFourierFactor (a : UnitAddCircle) (s : ℂ) : ℂ :=
  (2*(π:ℂ))^(-s)*(Complex.exp (-(π:ℂ)*I*s/2)*expZeta a s+
    Complex.exp ((π:ℂ)*I*s/2)*expZeta (-a) s)

/-- Summing the residues and rotating back by the continuous half-turn gives the
normalized Hurwitz contour as two absolutely convergent Fourier series. -/
theorem normalizedHurwitzHankel_fourier_of_one_lt_re {a X : ℝ} (ha : a∈Ioc (0:ℝ) 1)
    (hX : HurwitzHankelRadius a X) {s : ℂ} (hs : 1<s.re) :
    normalizedHurwitzHankel a X (1-s)=hurwitzFourierFactor a s := by
  obtain ⟨x,hx,hsmall⟩ := exists_small_hurwitzHankelRadius a
  have he := congrFun (hurwitzHankel_radius_independent ha hX hx) (1-s)
  rw [normalizedHurwitzHankel,he,hurwitzHankel_eq_expZeta_rows ha hsmall hs]
  have hden : (2*π*I*Complex.exp ((π:ℂ)*(1-s)*I))≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Complex.exp_ne_zero _)
  apply (div_eq_iff hden).mpr
  have hshift : Complex.exp ((π:ℂ)*(1-s)*I)= -Complex.exp (-(π:ℂ)*I*s) := by
    rw [show (π:ℂ)*(1-s)*I=π*I+(-(π:ℂ)*I*s) by ring,Complex.exp_add,Complex.exp_pi_mul_I,neg_one_mul]
  have phase (φ : ℝ) (t : ℂ) (h : -s*((φ:ℂ)*I)= -(π:ℂ)*I*s+t) :
      Complex.exp (-s*((φ:ℂ)*I))=Complex.exp (-(π:ℂ)*I*s)*Complex.exp t := by rw [h,Complex.exp_add]
  rw [hurwitzRowFactor,hurwitzRowFactor,phase (π/2) ((π:ℂ)*I*s/2) (by push_cast;ring),
    phase (3*π/2) (-(π:ℂ)*I*s/2) (by push_cast;ring),hurwitzFourierFactor,hshift]
  ring

private theorem differentiableAt_hurwitzFourierFactor (a : UnitAddCircle) {s : ℂ}
    (hs : s≠1 ∨ a≠0) : DifferentiableAt ℂ (hurwitzFourierFactor a) s := by
  have h₁ := differentiableAt_expZeta a s hs
  have h₂ := differentiableAt_expZeta (-a) s (hs.imp_right neg_ne_zero.mpr)
  have hb : (2*(π:ℂ))≠0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (2*(π:ℂ))^(-z)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl hb)
  have hneg : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (-(π:ℂ)*I*z/2)) s := by fun_prop
  have hpos : DifferentiableAt ℂ (fun z : ℂ => Complex.exp ((π:ℂ)*I*z/2)) s := by fun_prop
  exact hpow.mul ((hneg.mul h₁).add (hpos.mul h₂))

/-- Continuing the two residue series gives their exact normalized contour formula.
If the shift is nonzero modulo one, the identity also holds at s=1. -/
theorem normalizedHurwitzHankel_fourier {a X : ℝ} (ha : a∈Ioc (0:ℝ) 1)
    (hX : HurwitzHankelRadius a X) {s : ℂ} (hs : s≠1 ∨ (a:UnitAddCircle)≠0) :
    normalizedHurwitzHankel a X (1-s)=hurwitzFourierFactor a s := by
  let S := {z : ℂ | z≠1 ∨ (a:UnitAddCircle)≠0}
  have hdom : IsOpen S ∧ IsPreconnected S := by
    by_cases haz : (a:UnitAddCircle)=0
    · have he : S=({1}ᶜ : Set ℂ) := by ext z;simp [S,haz]
      rw [he]
      exact ⟨isOpen_compl_singleton,(isConnected_compl_singleton_of_one_lt_rank
        (by norm_num [Complex.rank_real_complex] : 1<Module.rank ℝ ℂ) 1).isPreconnected⟩
    · have he : S=univ := by ext z;simp [S,haz]
      rw [he];exact ⟨isOpen_univ,isPreconnected_univ⟩
  have hL : AnalyticOnNhd ℂ (fun z : ℂ => normalizedHurwitzHankel a X (1-z)) S :=
    ((differentiable_normalizedHurwitzHankel ha.1 hX).comp
      (show Differentiable ℂ (fun z : ℂ => 1-z) by fun_prop)).differentiableOn.analyticOnNhd hdom.1
  have hR : AnalyticOnNhd ℂ (hurwitzFourierFactor a) S :=
    (show DifferentiableOn ℂ (hurwitzFourierFactor a) S from
      fun z hz => (differentiableAt_hurwitzFourierFactor a hz).differentiableWithinAt).analyticOnNhd hdom.1
  have hopen : IsOpen {z : ℂ | 1<z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hnear : (fun z : ℂ => normalizedHurwitzHankel a X (1-z)) =ᶠ[𝓝 (2:ℂ)] hurwitzFourierFactor a :=
    eventually_of_mem (hopen.mem_nhds (show 1<(2:ℂ).re by norm_num))
      fun _ hz => normalizedHurwitzHankel_fourier_of_one_lt_re ha hX hz
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR hdom.2 (show (2:ℂ)∈S from Or.inl (by norm_num)) hnear hs

/-- Hurwitz's functional equation obtained by expanding the Hankel contour, without
using the Hurwitz functional equation to evaluate either row of residues. -/
theorem hurwitzZeta_one_sub_of_hankel {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) {s : ℂ}
    (hs : ∀ n : ℕ, s≠-(n:ℂ)) (h₁ : s≠1 ∨ (a:UnitAddCircle)≠0) :
    hurwitzZeta a (1-s)=(2*(π:ℂ))^(-s)*Complex.Gamma s*
      (Complex.exp (-(π:ℂ)*I*s/2)*expZeta a s+
        Complex.exp ((π:ℂ)*I*s/2)*expZeta (-(a:UnitAddCircle)) s) := by
  obtain ⟨x,hx⟩ := exists_hurwitzHankelRadius a
  have hs₀ : s≠0 := by simpa using hs 0
  have hne : 1-s≠1 := by intro h;apply hs₀;linear_combination -h
  have H := normalizedHurwitzHankel_eq ha hx hne
  rw [normalizedHurwitzHankel_fourier ha hx h₁,show 1-(1-s)=s by ring] at H
  have he := (div_eq_iff (Complex.Gamma_ne_zero hs)).mp H.symm
  rw [he,hurwitzFourierFactor];ring

/-- At shift one the two opposite Fourier phases combine into the cosine in
Riemann's asymmetric functional equation. -/
theorem riemannZeta_one_sub_of_hankel {s : ℂ} (hs : ∀ n : ℕ, s≠-(n:ℂ)) (h₁ : s≠1) :
    riemannZeta (1-s)=2*(2*(π:ℂ))^(-s)*Complex.Gamma s*Complex.cos ((π:ℂ)*s/2)*riemannZeta s := by
  have H := hurwitzZeta_one_sub_of_hankel (a:=1) ⟨zero_lt_one,le_rfl⟩ hs (Or.inl h₁)
  rw [AddCircle.coe_period,neg_zero,hurwitzZeta_zero,expZeta_zero] at H
  rw [H,Complex.cos,show ((π:ℂ)*s/2)*I=π*I*s/2 by ring,
    show -((π:ℂ)*s/2)*I= -(π:ℂ)*I*s/2 by ring]
  ring

end AnalyticNumberTheory.RiemannZeta
