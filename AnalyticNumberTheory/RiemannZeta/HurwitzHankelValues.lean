import AnalyticNumberTheory.RiemannZeta.HurwitzHankelContinuation
import AnalyticNumberTheory.RiemannZeta.HurwitzBernoulliValues

/-! # Normalization and integral values of Hurwitz's Hankel continuation -/

noncomputable section
open Complex Real Set HurwitzZeta
namespace AnalyticNumberTheory.RiemannZeta

/-- The entire contour after rotation of the cut to the negative real
axis and division by 2πi. -/
def normalizedHurwitzHankel (a X : ℝ) (s : ℂ) : ℂ :=
  hurwitzHankel a X s/(2*π*I*Complex.exp ((π:ℂ)*s*I))

private theorem hankel_normalization_ne (s : ℂ) : (2*π*I*Complex.exp ((π:ℂ)*s*I) : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero) (Complex.exp_ne_zero _)

/-- The normalized Hankel function is entire, including all integers. -/
theorem differentiable_normalizedHurwitzHankel {a X : ℝ} (ha : 0<a) (hX : HurwitzHankelRadius a X) :
    Differentiable ℂ (normalizedHurwitzHankel a X) :=
  (differentiable_hurwitzHankel ha hX).div (by fun_prop) hankel_normalization_ne

/-- Off the pole of zeta the normalized contour equals ζ(s,a)/Γ(1-s). -/
theorem normalizedHurwitzHankel_eq {a X : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hX : HurwitzHankelRadius a X)
    {s : ℂ} (hs : s≠1) :
    normalizedHurwitzHankel a X s=hurwitzZeta a s/Complex.Gamma (1-s) := by
  rw [normalizedHurwitzHankel,hurwitzHankel_eq_reflected ha hX hs]
  let c : ℂ := 2*π*I*Complex.exp ((π:ℂ)*s*I)
  change (c*hurwitzZeta a s/Complex.Gamma (1-s))/c=_
  rw [mul_div_assoc,mul_div_cancel_left₀ _ (hankel_normalization_ne s)]

/-- On the whole half-plane Re s < 1, Hurwitz zeta is Γ(1-s) times its
entire normalized Hankel integral. -/
theorem hurwitzZeta_eq_hankel_of_re_lt_one {a X : ℝ} (ha : a ∈ Ioc (0:ℝ) 1)
    (hX : HurwitzHankelRadius a X) {s : ℂ} (hs : s.re<1) :
    hurwitzZeta a s = Complex.Gamma (1-s)*normalizedHurwitzHankel a X s := by
  have hg : Complex.Gamma (1-s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using sub_pos.mpr hs)
  rw [normalizedHurwitzHankel_eq ha hX (by intro he;subst s;simp at hs)]
  field_simp

/-- The normalized contour is −1 at weight one, the sign corresponding
to the residue of Γ(1-s) there. -/
theorem normalizedHurwitzHankel_one {a X : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hX : HurwitzHankelRadius a X) :
    normalizedHurwitzHankel a X 1 = -1 := by
  rw [normalizedHurwitzHankel,hurwitzHankel_one ha hX,mul_one,Complex.exp_pi_mul_I,mul_neg_one]
  have h : (2*π*I : ℂ)≠0 := mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  field_simp

/-- At every positive integer n+2 the normalized integral vanishes. -/
theorem normalizedHurwitzHankel_nat_add_two {a X : ℝ} (ha : a ∈ Ioc (0:ℝ) 1)
    (hX : HurwitzHankelRadius a X) (n : ℕ) : normalizedHurwitzHankel a X (n+2)=0 := by
  have hn : (n:ℂ)+2 ≠ 1 := by intro h;have e := congrArg Complex.re h;simp at e;have := Nat.cast_nonneg (α:=ℝ) n;linarith
  rw [normalizedHurwitzHankel_eq ha hX hn,show 1-((n:ℂ)+2) = -((n+1 : ℕ):ℂ) by push_cast;ring,
    Complex.Gamma_neg_nat_eq_zero,div_zero]

/-- At a nonpositive integer -n the contour gives the Bernoulli value
of Hurwitz zeta divided by n factorial. -/
theorem normalizedHurwitzHankel_neg_nat {a X : ℝ} (ha : a ∈ Ioc (0:ℝ) 1)
    (hX : HurwitzHankelRadius a X) (n : ℕ) :
    normalizedHurwitzHankel a X (-(n:ℂ)) =
      (-1/((n:ℂ)+1)*((Polynomial.bernoulli (n+1)).map (algebraMap ℚ ℂ)).eval (a:ℂ))/(n.factorial:ℂ) := by
  have hn : -(n:ℂ)≠1 := by intro h;have e := congrArg Complex.re h;simp at e;have := Nat.cast_nonneg (α:=ℝ) n;linarith
  rw [normalizedHurwitzHankel_eq ha hX hn,hurwitzZeta_neg_nat_of_pos ha n,sub_neg_eq_add,add_comm (1:ℂ),
    Complex.Gamma_nat_eq_factorial]

end AnalyticNumberTheory.RiemannZeta
