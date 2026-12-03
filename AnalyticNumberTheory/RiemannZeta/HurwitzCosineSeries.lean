import AnalyticNumberTheory.RiemannZeta.HurwitzContourFunctionalEquation

/-! # The trigonometric Fourier expansion of the Hurwitz zeta function -/

noncomputable section
open Set Real Complex HurwitzZeta
namespace AnalyticNumberTheory.RiemannZeta

/-- The cosine form of the absolutely convergent Hurwitz Fourier series,
including the endpoint shift one and complex weights. -/
theorem hasSum_hurwitzZeta_cosine_of_hankel {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) {s : ℂ} (hs : 1<s.re) :
    HasSum (fun n : ℕ => 2*(2*(π:ℂ))^(-s)*Complex.Gamma s*
      Complex.cos (2*π*a*((n:ℂ)+1)-(π:ℂ)*s/2)/((n:ℂ)+1)^s) (hurwitzZeta a (1-s)) := by
  let c : ℂ := (2*(π:ℂ))^(-s)*Complex.Gamma s
  have H := (((hasSum_hurwitzTwistedTerm a hs).mul_left (Complex.exp (-(π:ℂ)*I*s/2))).add
    ((hasSum_hurwitzTwistedTerm (-a) hs).mul_left (Complex.exp ((π:ℂ)*I*s/2)))).mul_left c
  have hreg (n : ℕ) : s≠-(n:ℂ) := by
    intro h
    have h' := congrArg Complex.re h
    simp only [Complex.neg_re,Complex.natCast_re] at h'
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h₁ : s≠1 := by intro h;rw [h] at hs;norm_num at hs
  rw [hurwitzZeta_one_sub_of_hankel ha hreg (Or.inl h₁)]
  refine H.congr_fun fun n => ?_
  dsimp only [c,Pi.mul_apply,Pi.add_apply,hurwitzTwistedTerm]
  rw [Complex.cos,Complex.ofReal_neg]
  have hpos : (2*π*(a:ℂ)*((n:ℂ)+1)-π*s/2)*I= -(π:ℂ)*I*s/2+2*π*I*a*((n:ℂ)+1) := by ring
  have hneg : -(2*π*(a:ℂ)*((n:ℂ)+1)-π*s/2)*I= (π:ℂ)*I*s/2+2*π*I*(-(a:ℂ))*((n:ℂ)+1) := by ring
  rw [hpos,hneg,Complex.exp_add,Complex.exp_add]
  ring

end AnalyticNumberTheory.RiemannZeta
