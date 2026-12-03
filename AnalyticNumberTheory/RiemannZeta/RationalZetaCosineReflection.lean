import AnalyticNumberTheory.RiemannZeta.RationalZetaFourier
import AnalyticNumberTheory.RiemannZeta.PeriodicZetaContinuation

/-! # The finite cosine reflection formulas at rational shifts -/

noncomputable section
open Complex Real Finset ZMod HurwitzZeta
namespace AnalyticNumberTheory.RiemannZeta

variable {q : ℕ} [NeZero q]

/-- The real-angle finite cosine kernel applied to a vector of residue values,
with complex spectral parameter s and additive frequency r modulo q. -/
def rationalZetaCosineSum (r : ZMod q) (s : ℂ) (v : ZMod q→ℂ) : ℂ :=
  ∑ j : ZMod q,Complex.cos ((π:ℂ)*s/2-2*π*(r.val:ℂ)*(j.val:ℂ)/q)*v j

private theorem character_mul (r j : ZMod q) : ZMod.stdAddChar (r*j)=
    Complex.exp (2*π*(r.val:ℂ)*(j.val:ℂ)/q*I) := by
  have H := ZMod.stdAddChar_coe (N:=q) ((r.val:ℤ)*j.val)
  simp only [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val] at H
  rw [H];congr 1;ring

private theorem phases (r : ZMod q) (s : ℂ) (v : ZMod q→ℂ) :
    Complex.exp (-(π:ℂ)*I*s/2)*(∑ j : ZMod q,ZMod.stdAddChar (r*j)*v j)+
      Complex.exp ((π:ℂ)*I*s/2)*(∑ j : ZMod q,ZMod.stdAddChar (-(r*j))*v j)=
      2*rationalZetaCosineSum r s v := by
  rw [rationalZetaCosineSum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [AddChar.map_neg_eq_inv,character_mul,←Complex.exp_neg,←mul_assoc,←mul_assoc,
    ←Complex.exp_add,←Complex.exp_add,Complex.cos]
  rw [show -(π:ℂ)*I*s/2+2*π*(r.val:ℂ)*(j.val:ℂ)/q*I= -(π*s/2-2*π*(r.val:ℂ)*(j.val:ℂ)/q)*I by ring,
    show (π:ℂ)*I*s/2+ -(2*π*(r.val:ℂ)*(j.val:ℂ)/q*I)=(π*s/2-2*π*(r.val:ℂ)*(j.val:ℂ)/q)*I by ring]
  ring

/-- Reflection of the rational Hurwitz vector into itself by the finite cosine
kernel. All residues are allowed, including zero and nonunits. -/
theorem hurwitzZeta_rational_cosine_reflection (r : ZMod q) {s : ℂ}
    (hs : ∀ n : ℕ,s≠ -(n:ℂ)) (h₁ : s≠1) :
    hurwitzZeta (ZMod.toAddCircle r) (1-s)=2*Complex.Gamma s*(2*(π:ℂ))^(-s)*(q:ℂ)^(-s)*
      rationalZetaCosineSum r s (fun j => hurwitzZeta (ZMod.toAddCircle j) s) := by
  rw [hurwitzZeta_one_sub _ hs (Or.inr h₁),←map_neg,expZeta_rational_fourier r (Or.inr h₁),
    expZeta_rational_fourier (-r) (Or.inr h₁)]
  simp only [neg_mul r]
  linear_combination (2*(π:ℂ))^(-s)*Complex.Gamma s*(q:ℂ)^(-s)*
    phases r s (fun j => hurwitzZeta (ZMod.toAddCircle j) s)

/-- Reflection of the rational periodic zeta vector by the same cosine matrix.
The inverse Fourier normalization gives q^(s-1). -/
theorem expZeta_rational_cosine_reflection (r : ZMod q) {s : ℂ}
    (hs : ∀ n : ℕ,s≠ -(n:ℂ)) (h₁ : s≠1) :
    expZeta (ZMod.toAddCircle r) (1-s)=2*Complex.Gamma s*(2*(π:ℂ))^(-s)*(q:ℂ)^(s-1)*
      rationalZetaCosineSum r s (fun j => expZeta (ZMod.toAddCircle j) s) := by
  rw [expZeta_one_sub_of_hurwitz _ hs h₁,←map_neg,hurwitzZeta_rational_fourier r h₁,
    hurwitzZeta_rational_fourier (-r) h₁]
  simp only [neg_mul r,neg_neg]
  linear_combination (2*(π:ℂ))^(-s)*Complex.Gamma s*(q:ℂ)^(s-1)*
    phases r s (fun j => expZeta (ZMod.toAddCircle j) s)

end AnalyticNumberTheory.RiemannZeta
