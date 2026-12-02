import AnalyticNumberTheory.DirichletSeries.Uniqueness
import Mathlib.NumberTheory.LSeries.ZMod

/-! # Recovering periodic coefficient arrays from their L-functions

Every residue, including zero, has a positive representative. Uniqueness
for ordinary Dirichlet series therefore detects every coefficient of a
periodic array from samples far to the right.
-/

open Finset Filter AnalyticNumberTheory.DirichletSeries

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

/-- Scalar multiplication of a periodic array scales its continued L-function at every point. -/
theorem periodicLFunction_const_mul (c : ℂ) (F : ZMod q → ℂ) (s : ℂ) :
    ZMod.LFunction (fun a => c*F a) s = c*ZMod.LFunction F s := by
  simp only [ZMod.LFunction, mul_assoc, ← mul_sum]
  ring

/-- Periodic coefficient arrays agree if their L-functions agree along a sequence with real parts tending to infinity. -/
theorem periodic_coefficients_eq_of_LFunction_eq {F G : ZMod q → ℂ} {s : ℕ → ℂ}
    (hs : Tendsto (fun n => (s n).re) atTop atTop)
    (h : ∀ᶠ n in atTop, ZMod.LFunction F (s n) = ZMod.LFunction G (s n)) : F=G := by
  have hc (A : ZMod q → ℂ) : LSeries.abscissaOfAbsConv (fun n : ℕ => A n) < ⊤ :=
    (ZMod.LSeriesSummable_of_one_lt_re A (s := 2) (by norm_num)).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have he : ∀ᶠ n in atTop, LSeries (fun k : ℕ => F k) (s n) = LSeries (fun k : ℕ => G k) (s n) := by
    filter_upwards [h, hs.eventually_gt_atTop 1] with n hn hσ
    simpa only [ZMod.LFunction_eq_LSeries _ hσ] using hn
  have hh := eq_of_LSeries_eq_on_seq (hc F) (hc G) hs he
  funext a
  have hp : 0 < a.val+q := Nat.add_pos_right _ (NeZero.pos q)
  simpa using hh (a.val+q) hp.ne'

end AnalyticNumberTheory.DirichletLFunctions
