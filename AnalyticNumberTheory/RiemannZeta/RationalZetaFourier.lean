import Mathlib.NumberTheory.LSeries.ZMod

/-! # Inverse finite Fourier transforms for rational-shift zeta values -/

noncomputable section
open Complex Finset HurwitzZeta ZMod
open scoped ZMod
namespace AnalyticNumberTheory.RiemannZeta

variable {q : ℕ} [NeZero q]

/-- At a rational additive frequency, periodic zeta is a finite transform of
the Hurwitz values at all residues of the same modulus. -/
theorem expZeta_rational_fourier (r : ZMod q) {s : ℂ} (hs : r≠0 ∨ s≠1) :
    expZeta (ZMod.toAddCircle r) s=(q:ℂ)^(-s)*
      ∑ j : ZMod q,ZMod.stdAddChar (r*j)*hurwitzZeta (ZMod.toAddCircle j) s :=
  (ZMod.LFunction_stdAddChar_eq_expZeta r s hs).symm

/-- Finite Fourier inversion recovers a rational-shift Hurwitz value from
the q periodic zeta values, with the power q^(s-1). -/
theorem hurwitzZeta_rational_fourier (r : ZMod q) {s : ℂ} (hs : s≠1) :
    hurwitzZeta (ZMod.toAddCircle r) s=(q:ℂ)^(s-1)*
      ∑ j : ZMod q,ZMod.stdAddChar (-(r*j))*expZeta (ZMod.toAddCircle j) s := by
  let Z (j : ZMod q) := hurwitzZeta (ZMod.toAddCircle j) s
  let F (j : ZMod q) := expZeta (ZMod.toAddCircle j) s
  have hF : F=fun j => (q:ℂ)^(-s)*(𝓕 Z) (-j) := by
    funext j
    dsimp only [F]
    rw [expZeta_rational_fourier j (Or.inr hs),ZMod.dft_apply]
    simp only [mul_neg,neg_neg,smul_eq_mul,Z,mul_comm j]
  have h := congrFun (congrArg (fun Φ : ZMod q→ℂ => 𝓕 Φ) hF) r
  rw [ZMod.dft_const_mul,ZMod.dft_comp_neg,ZMod.dft_dft] at h
  simp only [neg_neg,smul_eq_mul,ZMod.dft_apply] at h
  have hq : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hx : (q:ℂ)^s≠0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq)
  change Z r=(q:ℂ)^(s-1)*∑ j : ZMod q,ZMod.stdAddChar (-(r*j))*F j
  simp_rw [mul_comm r]
  rw [h,Complex.cpow_sub s 1 hq,Complex.cpow_one,Complex.cpow_neg]
  field_simp

end AnalyticNumberTheory.RiemannZeta
