import AnalyticNumberTheory.RiemannZeta.HurwitzPoleApproximants
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Logarithmic cutoffs and derivatives at the Hurwitz pole -/

noncomputable section
open Complex Real Set Finset Filter
open scoped Topology
namespace AnalyticNumberTheory.RiemannZeta

/-- The logarithmic sum with the integral main term removed, including n=N. -/
def stieltjesCutoff (a : ℝ) (m N : ℕ) : ℝ :=
  (∑ n∈Finset.Icc 0 N,Real.log ((n:ℝ)+a)^m/((n:ℝ)+a))-
    Real.log ((N:ℝ)+a)^(m+1)/((m:ℝ)+1)

private theorem iteratedDeriv_linear_mul (f : ℂ→ℂ) (hf : Differentiable ℂ f) (c : ℂ) (m : ℕ) :
    iteratedDeriv (m+1) (fun z => (z-c)*f z) c=((m:ℂ)+1)*iteratedDeriv m f c := by
  have hL (j : ℕ) : iteratedDeriv j (fun z : ℂ => z-c) c = if j=1 then 1 else 0 := by
    by_cases h : j=0
    · simp [h]
    · rw [show (fun z : ℂ => z-c)=(fun z => -c+z) by funext z;ring,
        iteratedDeriv_const_add (Nat.pos_of_ne_zero h),iteratedDeriv_fun_id]
      simp [h]
  rw [iteratedDeriv_fun_mul (by fun_prop) (hf.analyticAt _).contDiffAt]
  simp_rw [hL]
  rw [sum_eq_single 1]
  · simp
  · intro j _ hj;simp [hj]
  · simp

private theorem iteratedDeriv_const_cpow_sub (x b : ℂ) (hx : x≠0) (m : ℕ) (s : ℂ) :
    iteratedDeriv m (fun w : ℂ => x^(b-w)) s=(-Complex.log x)^m*x^(b-s) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    have hd : HasDerivAt (fun w : ℂ => x^(b-w)) (-Complex.log x*x^(b-s)) s := by
      simp_rw [Complex.cpow_def_of_ne_zero hx]
      convert (((hasDerivAt_id' s).const_sub b).const_mul (Complex.log x)).cexp using 1
      ring
    rw [iteratedDeriv_succ,show iteratedDeriv m (fun w : ℂ => x^(b-w))=(fun w => (-Complex.log x)^m*x^(b-w)) from funext ih,
      (hd.const_mul ((-Complex.log x)^m)).deriv,pow_succ];ring

/-- The derivative of order m+1 of the entire finite approximant at one is
(m+1)(-1)^m times the real logarithmic cutoff. -/
theorem iteratedDeriv_hurwitzPoleApproximant_one {a : ℝ} (ha : 0<a) (m N : ℕ) :
    iteratedDeriv (m+1) (hurwitzPoleApproximant a N) 1=
      ((m:ℂ)+1)*(-1:ℂ)^m*(stieltjesCutoff a m N:ℝ) := by
  let F (w : ℂ) := ∑ n∈Finset.Icc 0 N,(((n:ℝ)+a:ℝ):ℂ)^(0-w)
  let X := (((N:ℝ)+a:ℝ):ℂ)
  have hp (n : ℕ) : 0<(n:ℝ)+a := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) ha
  have hn (n : ℕ) : (((n:ℝ)+a:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (hp n).ne'
  have hterm (n : ℕ) (b : ℂ) : Differentiable ℂ (fun w : ℂ => (((n:ℝ)+a:ℝ):ℂ)^(b-w)) :=
    fun w => ((differentiableAt_const b).sub differentiableAt_id).const_cpow (Or.inl (hn n))
  have hF : Differentiable ℂ F := fun w => DifferentiableAt.fun_sum fun n _ => hterm n 0 w
  have hx : Differentiable ℂ (fun w : ℂ => X^(1-w)) := hterm N 1
  have ht : hurwitzPoleApproximant a N=(fun w : ℂ => (w-1)*F w)+(fun w : ℂ => X^(1-w)) := by
    funext w;simp [hurwitzPoleApproximant,F,X]
  rw [ht,iteratedDeriv_add (by exact (((differentiable_id.sub_const (1:ℂ)).mul hF).analyticAt _).contDiffAt)
    (hx.analyticAt _).contDiffAt,iteratedDeriv_linear_mul F hF,iteratedDeriv_const_cpow_sub _ 1 (hn N)]
  have hlog (n : ℕ) : Complex.log (((n:ℝ)+a:ℝ):ℂ)=(Real.log ((n:ℝ)+a):ℂ) := (Complex.ofReal_log (hp n).le).symm
  unfold F
  rw [iteratedDeriv_fun_sum (fun n _ => ((hterm n 0).analyticAt _).contDiffAt)]
  simp_rw [iteratedDeriv_const_cpow_sub _ 0 (hn _),hlog]
  simp only [X,hlog,zero_sub,Complex.cpow_neg_one,sub_self,Complex.cpow_zero,mul_one]
  simp only [stieltjesCutoff,Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
  have hm : (m:ℂ)+1≠0 := by exact_mod_cast (Nat.succ_ne_zero m)
  have hsum : (∑ n∈Finset.Icc 0 N,(-(Real.log ((n:ℝ)+a):ℂ))^m*((n:ℂ)+(a:ℂ))⁻¹)=
      (-1:ℂ)^m*∑ n∈Finset.Icc 0 N,(Real.log ((n:ℝ)+a):ℂ)^m/((n:ℂ)+(a:ℂ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [neg_pow];ring
  push_cast
  rw [hsum,neg_pow]
  field_simp [hm]
  ring

/-- At the pole the derivative of the pole-cancelled function is a nonzero
multiple of the corresponding derivative of the additive regular part. -/
theorem iteratedDeriv_hurwitzPoleCancelled_one (a : UnitAddCircle) (m : ℕ) :
    iteratedDeriv (m+1) (hurwitzPoleCancelled a) 1=((m:ℂ)+1)*iteratedDeriv m (hurwitzZetaRegularPart a) 1 := by
  unfold hurwitzPoleCancelled
  rw [iteratedDeriv_const_add (Nat.succ_pos m),iteratedDeriv_linear_mul _ (differentiable_hurwitzZetaRegularPart a)]

end AnalyticNumberTheory.RiemannZeta
