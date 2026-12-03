import AnalyticNumberTheory.RiemannZeta.ZeroCounting
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries

/-! # The positive real axis values and the even central expansion of Riemann's xi -/

noncomputable section

open Complex Set
open scoped ComplexConjugate

namespace AnalyticNumberTheory.RiemannZeta

/-- Every complex derivative of xi respects complex conjugation. -/
theorem iteratedDeriv_xi_conj (n : ℕ) (s : ℂ) :
    iteratedDeriv n xi (conj s) = conj (iteratedDeriv n xi s) := by
  induction n generalizing s with
  | zero => simpa using xi_conj s
  | succ n ih =>
    have he : conj ∘ iteratedDeriv n xi ∘ conj = iteratedDeriv n xi := by
      funext z
      simp only [Function.comp_apply, ih, Complex.conj_conj]
    have hd := congrFun (deriv_conj_conj (f := iteratedDeriv n xi)) (conj s)
    rw [he] at hd
    simpa only [Function.comp_apply, Complex.conj_conj, iteratedDeriv_succ] using hd

/-- The real-axis values of xi and all its derivatives have zero imaginary part. -/
theorem iteratedDeriv_xi_ofReal_im (n : ℕ) (x : ℝ) :
    (iteratedDeriv n xi (x : ℂ)).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  simpa only [Complex.conj_ofReal] using (iteratedDeriv_xi_conj n (x : ℂ)).symm

/-- Xi is strictly positive on the entire real axis. Its value at zero
fixes the sign since the continuous real restriction has no zero. -/
theorem xi_ofReal_re_pos (x : ℝ) : 0 < (xi (x : ℂ)).re := by
  let f (y : ℝ) := (xi (y : ℂ)).re
  have hc : Continuous f := Complex.continuous_re.comp (differentiable_xi.continuous.comp Complex.continuous_ofReal)
  by_contra! hx
  obtain ⟨y, hy⟩ := intermediate_value_univ₂ (a := x) (b := 0) (f := f) hc
    (continuous_const (y := (0 : ℝ))) hx (by norm_num [f])
  apply xi_ne_zero_ofReal y
  exact Complex.ext hy (by simpa only [iteratedDeriv_zero, Complex.zero_im] using iteratedDeriv_xi_ofReal_im 0 y)

/-- Reflection of the nth derivative of xi about the center. -/
theorem iteratedDeriv_xi_reflection (n : ℕ) (s : ℂ) :
    iteratedDeriv n xi s = (-1 : ℂ) ^ n * iteratedDeriv n xi (1 - s) := by
  have h := congrFun (iteratedDeriv_comp_const_sub n xi 1) s
  rw [show (fun z : ℂ => xi (1 - z)) = xi from funext xi_one_sub] at h
  exact h

/-- All odd Taylor derivatives vanish at 1/2. -/
theorem iteratedDeriv_xi_half_odd {n : ℕ} (hn : Odd n) :
    iteratedDeriv n xi (1 / 2) = 0 := by
  have h := iteratedDeriv_xi_reflection n (1 / 2)
  rw [hn.neg_one_pow, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, neg_one_mul] at h
  linear_combination (1 / 2 : ℂ) * h

/-- On the whole complex plane, the Taylor series of xi about one half
contains only even powers and has real Taylor coefficients. -/
theorem hasSum_xi_central_even (z : ℂ) :
    HasSum (fun n : ℕ => ((iteratedDeriv (2 * n) xi (1 / 2)).re : ℂ) /
      ((2 * n).factorial : ℂ) * z ^ (2 * n)) (xi (1 / 2 + z)) := by
  let F (n : ℕ) := iteratedDeriv n xi (1 / 2) / (n.factorial : ℂ) * z ^ n
  have h : HasSum F (xi (1 / 2 + z)) := by
    apply (Complex.hasSum_taylorSeries_of_entire differentiable_xi (1 / 2) (1 / 2 + z)).congr_fun
    intro n
    simp only [F, add_sub_cancel_left, smul_eq_mul, div_eq_mul_inv]
    ring
  have hj : Function.Injective (fun n : ℕ => 2 * n) := fun a b h => by change 2 * a = 2 * b at h; omega
  have he := (hj.hasSum_iff (f := F) (fun n hn => by
    have ho : Odd n := by
      rcases Nat.even_or_odd n with h | h
      · obtain ⟨k, hk⟩ := h
        exact False.elim (hn ⟨k, by change 2 * k = n; omega⟩)
      · exact h
    simp only [F, iteratedDeriv_xi_half_odd ho, zero_div, zero_mul])).mpr h
  apply he.congr_fun
  intro n
  have him := iteratedDeriv_xi_ofReal_im (2 * n) (1 / 2)
  push_cast at him
  have hre : ((iteratedDeriv (2 * n) xi (1 / 2)).re : ℂ) = iteratedDeriv (2 * n) xi (1 / 2) :=
    Complex.ext rfl (by simpa only [Complex.ofReal_im] using him.symm)
  simp only [Function.comp_apply, F, hre]

end AnalyticNumberTheory.RiemannZeta
