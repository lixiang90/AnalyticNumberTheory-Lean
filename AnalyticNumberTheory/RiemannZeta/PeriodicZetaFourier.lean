import Mathlib.NumberTheory.LSeries.HurwitzZeta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The two periodic Dirichlet series in the Hurwitz functional equation -/

noncomputable section
open Set Real Complex Finset Filter HurwitzZeta
open scoped Topology
namespace AnalyticNumberTheory.RiemannZeta

/-- The positive-frequency Fourier coefficient, indexed from the first integer n+1. -/
def hurwitzTwistedTerm (a : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  Complex.exp (2*π*I*(a:ℂ)*((n:ℂ)+1))/((n:ℂ)+1)^s

/-- The positive-index exponential Dirichlet series converges absolutely in Re s > 1
and sums to the periodic zeta function. -/
theorem hasSum_hurwitzTwistedTerm (a : ℝ) {s : ℂ} (hs : 1<s.re) :
    HasSum (hurwitzTwistedTerm a s) (expZeta a s) := by
  have H := hasSum_expZeta_of_one_lt_re a hs
  rw [←hasSum_nat_add_iff' 1] at H
  have hs₀ : s≠0 := by intro he;subst s;norm_num at hs
  unfold hurwitzTwistedTerm
  simpa only [sum_range_one,Nat.cast_zero,Complex.zero_cpow hs₀,div_zero,
    sub_zero,Nat.cast_add,Nat.cast_one] using H

/-- The Fourier side of the Hurwitz functional equation with its Gamma factor removed. -/
def hurwitzFourierFactor (a : UnitAddCircle) (s : ℂ) : ℂ :=
  (2*(π:ℂ))^(-s)*(Complex.exp (-(π:ℂ)*I*s/2)*expZeta a s+
    Complex.exp ((π:ℂ)*I*s/2)*expZeta (-a) s)

/-- The normalized Fourier combination is holomorphic away from the possible pole of the periodic zeta series. -/
theorem differentiableAt_hurwitzFourierFactor (a : UnitAddCircle) {s : ℂ}
    (hs : s≠1 ∨ a≠0) : DifferentiableAt ℂ (hurwitzFourierFactor a) s := by
  have h₁ := differentiableAt_expZeta a s hs
  have h₂ := differentiableAt_expZeta (-a) s (hs.imp_right neg_ne_zero.mpr)
  have hb : (2*(π:ℂ))≠0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (2*(π:ℂ))^(-z)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl hb)
  have hneg : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (-(π:ℂ)*I*z/2)) s := by fun_prop
  have hpos : DifferentiableAt ℂ (fun z : ℂ => Complex.exp ((π:ℂ)*I*z/2)) s := by fun_prop
  exact hpow.mul ((hneg.mul h₁).add (hpos.mul h₂))

end AnalyticNumberTheory.RiemannZeta
