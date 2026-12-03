import AnalyticNumberTheory.RiemannZeta.PeriodicZetaPolylog
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-! # Differentiating periodic zeta along the frequency circle -/

noncomputable section

open Complex Real Filter HurwitzZeta
open scoped Topology
open AnalyticNumberTheory.ExponentialSums

namespace AnalyticNumberTheory.RiemannZeta

/-- The cotangent value of periodic zeta at zero for every nonintegral real
representative of the frequency. -/
theorem expZeta_zero_eq_cotangent {a : ℝ} (ha : (a : UnitAddCircle) ≠ 0) :
    expZeta a 0 = (-1 + I * (Real.cot (π * a) : ℂ)) / 2 := by
  have hphase : Complex.exp (2 * (π : ℂ) * I * a) = e a := by
    unfold e
    congr 1
    ring
  have hne : e a ≠ 1 := (e_ne_one_iff a).mpr fun k hk =>
    ha ((AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simpa using hk.symm⟩)
  rw [expZeta_zero_eq_geometric ha, Complex.ofReal_cot, Complex.ofReal_mul,
    Complex.cot_pi_eq_exp_ratio, hphase]
  field_simp [sub_ne_zero.mpr hne.symm, Complex.I_ne_zero]
  <;> ring

/-- The nth real frequency derivative lowers the complex weight by n and
accumulates the factor (2πi)^n. -/
theorem iteratedDeriv_expZeta_frequency (n : ℕ) (s : ℂ) {a : ℝ}
    (ha : (a : UnitAddCircle) ≠ 0) :
    iteratedDeriv n (fun x : ℝ => expZeta (x : UnitAddCircle) s) a =
      (2 * (π : ℂ) * I) ^ n * expZeta a (s - n) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have hc : Continuous (fun x : ℝ => (x : UnitAddCircle)) := by fun_prop
    have heq := (hc.continuousAt.eventually_ne ha).mono fun x hx => ih (a := x) hx
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq heq]
    have hd := (hasDerivAt_expZeta_frequency ha (s - n)).const_mul ((2 * (π : ℂ) * I) ^ n)
    rw [hd.deriv, Nat.cast_succ, show s - ((n : ℂ) + 1) = s - n - 1 by ring, pow_succ]
    ring

/-- Negative integral weights are the higher frequency derivatives of
(i/2) cot(πa), divided by the corresponding power of 2πi. -/
theorem expZeta_neg_nat_eq_iteratedDeriv_cotangent {a : ℝ}
    (ha : (a : UnitAddCircle) ≠ 0) {n : ℕ} (hn : 0 < n) :
    expZeta a (-(n : ℂ)) =
      iteratedDeriv n (fun x : ℝ => (I / 2) * (Real.cot (π * x) : ℂ)) a /
        (2 * (π : ℂ) * I) ^ n := by
  have hc : Continuous (fun x : ℝ => (x : UnitAddCircle)) := by fun_prop
  have heq : (fun x : ℝ => expZeta (x : UnitAddCircle) 0) =ᶠ[𝓝 a]
      fun x => (-1 / 2 : ℂ) + I / 2 * (Real.cot (π * x) : ℂ) := by
    filter_upwards [hc.continuousAt.eventually_ne ha] with x hx
    rw [expZeta_zero_eq_cotangent hx]
    ring
  have hd := heq.iteratedDeriv_eq n
  rw [iteratedDeriv_expZeta_frequency n 0 ha, zero_sub, iteratedDeriv_const_add hn] at hd
  apply (eq_div_iff (pow_ne_zero n (mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero))).mpr
  simpa only [mul_comm] using hd

end AnalyticNumberTheory.RiemannZeta
