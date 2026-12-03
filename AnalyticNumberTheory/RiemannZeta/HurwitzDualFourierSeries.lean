import AnalyticNumberTheory.RiemannZeta.HurwitzFrequencyWindow
import AnalyticNumberTheory.RiemannZeta.PeriodicZetaFourier

/-! # Phases and absolute sums of the two Fourier–Mellin gamma multipliers -/

noncomputable section
open Real Complex Set Filter HurwitzZeta
namespace AnalyticNumberTheory.RiemannZeta

/-- At opposite real frequencies the principal powers have opposite phases. -/
theorem hurwitzDualMode_opposite_phases (v : ℂ) {ω : ℝ} (hw : 0<ω) :
    hurwitzDualMode (1-v) ω=(ω:ℂ)^(-v)*Complex.exp ((π:ℂ)*I*v/2)*Complex.Gamma v ∧
    hurwitzDualMode (1-v) (-ω)=(ω:ℂ)^(-v)*Complex.exp (-(π:ℂ)*I*v/2)*Complex.Gamma v := by
  have hc (z : ℂ) : ((ω:ℂ)*z)^(-v)=(ω:ℂ)^(-v)*z^(-v) := by
    apply Complex.mul_cpow
    rw [Complex.arg_ofReal_of_nonneg hw.le,zero_add]
    exact ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩
  have hf : hurwitzFrequency ω=(ω:ℂ)*(-I) := by rw [hurwitzFrequency];ring
  have hm : hurwitzFrequency (-ω)=(ω:ℂ)*I := by simp [hurwitzFrequency]
  simp only [hurwitzDualMode,hf,hm,hc,show 1-v-1= -v by ring,show 1-(1-v)=v by ring]
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero),
    Complex.cpow_def_of_ne_zero Complex.I_ne_zero,Complex.log_neg_I,Complex.log_I]
  rw [show -((π:ℂ)/2)*I*(-v)=π*I*v/2 by ring,show ((π:ℂ)/2)*I*(-v)= -(π:ℂ)*I*v/2 by ring]
  exact ⟨rfl,rfl⟩

private theorem omega_radial (v : ℂ) (n : ℕ) :
    (hurwitzOmega n:ℂ)^(-v)=(2*(π:ℂ))^(-v)/((n:ℂ)+1)^v := by
  have H := Complex.mul_cpow_ofReal_nonneg (by positivity : 0≤2*π) (by positivity : 0≤(n:ℝ)+1) (-v)
  unfold hurwitzOmega
  rw [Complex.ofReal_mul,H]
  push_cast
  rw [Complex.cpow_neg ((n:ℂ)+1),div_eq_mul_inv]

/-- The pair of opposite modes is precisely the pair of terms of the periodic
Dirichlet series at the shifts a and -a. -/
theorem hurwitzPair_dualMode_one_sub (a : ℝ) (v : ℂ) (n : ℕ) :
    hurwitzPair a n (hurwitzDualMode (1-v))=(2*(π:ℂ))^(-v)*Complex.Gamma v*
      (Complex.exp (-(π:ℂ)*I*v/2)*hurwitzTwistedTerm a v n+
       Complex.exp ((π:ℂ)*I*v/2)*hurwitzTwistedTerm (-a) v n) := by
  obtain ⟨hp,hm⟩ := hurwitzDualMode_opposite_phases v (hurwitzOmega_pos n)
  rw [hurwitzPair,hp,hm,omega_radial]
  simp only [hurwitzShift,hurwitzOmega,hurwitzTwistedTerm]
  push_cast
  have h₁ : -(2*(π:ℂ)*((n:ℂ)+1))*(a:ℂ)*I=2*π*I*(-(a:ℂ))*((n:ℂ)+1) := by ring
  have h₂ : - -(2*(π:ℂ)*((n:ℂ)+1))*(a:ℂ)*I=2*π*I*(a:ℂ)*((n:ℂ)+1) := by ring
  rw [h₁,h₂]
  ring

/-- Absolute summation of the paired Fourier–Mellin transforms for Re v > 1. -/
theorem hasSum_hurwitzPair_dualMode (a : ℝ) {v : ℂ} (hv : 1<v.re) :
    HasSum (fun n => hurwitzPair a n (hurwitzDualMode (1-v))) (Complex.Gamma v*hurwitzFourierFactor a v) := by
  have H := (((hasSum_hurwitzTwistedTerm a hv).mul_left (Complex.exp (-(π:ℂ)*I*v/2))).add
    ((hasSum_hurwitzTwistedTerm (-a) hv).mul_left (Complex.exp ((π:ℂ)*I*v/2)))).mul_left
      ((2*(π:ℂ))^(-v)*Complex.Gamma v)
  have he : ((2*(π:ℂ))^(-v)*Complex.Gamma v)*(Complex.exp (-(π:ℂ)*I*v/2)*expZeta a v+
      Complex.exp ((π:ℂ)*I*v/2)*expZeta (-(a:ℝ)) v)=Complex.Gamma v*hurwitzFourierFactor a v := by
    simp only [hurwitzFourierFactor];ring
  simp only [AddCircle.coe_neg] at H
  rw [he] at H
  exact H.congr_fun (hurwitzPair_dualMode_one_sub a v)

end AnalyticNumberTheory.RiemannZeta
