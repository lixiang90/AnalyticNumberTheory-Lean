import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Zeros of a single Euler factor

For base p > 1 and coefficient a, the zeros of 1 − a p⁻ˢ
form an explicit vertical arithmetic progression. Their derivatives
are all log p, independently of a.
-/

noncomputable section

open Complex

namespace AnalyticNumberTheory.DirichletSeries

/-- A local factor removed from an Euler product upon raising the level. -/
def localEulerFactor (p : ℕ) (a s : ℂ) : ℂ := 1-a*(p : ℂ)^(-s)

/-- Vanishing of a local factor is equivalent to the power equation p^s = a. -/
theorem localEulerFactor_eq_zero_iff {p : ℕ} (hp : 0 < p) (a s : ℂ) :
    localEulerFactor p a s = 0 ↔ (p : ℂ)^s = a := by
  have hn : (p : ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hp.ne'))
  rw [localEulerFactor, sub_eq_zero, cpow_neg, ← div_eq_mul_inv, eq_div_iff hn, one_mul]

/-- For nonzero a the zeros are (log a + 2πik)/log p for all integral k. -/
theorem localEulerFactor_eq_zero_iff_lattice {p : ℕ} (hp : 1 < p) {a : ℂ} (ha : a ≠ 0) (s : ℂ) :
    localEulerFactor p a s = 0 ↔ ∃ k : ℤ,
      s = (Complex.log a + k*(2*Real.pi*I))/(Real.log p : ℂ) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hl : (Real.log p : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hp)).ne'
  rw [localEulerFactor_eq_zero_iff (by omega), cpow_def_of_ne_zero hp0]
  conv_lhs => rhs; rw [← exp_log ha]
  rw [exp_eq_exp_iff_exists_int]
  apply exists_congr
  intro k
  rw [eq_div_iff hl, ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p)]
  exact ⟨fun h => by simpa [mul_comm] using h, fun h => by simpa [mul_comm] using h⟩

/-- The real part of each zero equals log |a| / log p. -/
theorem localEulerFactor_zero_re {p : ℕ} (hp : 1 < p) {a s : ℂ} (hz : localEulerFactor p a s = 0) :
    s.re = Real.log ‖a‖ / Real.log p := by
  have hp0 : 0 < p := by omega
  have hpow := (localEulerFactor_eq_zero_iff hp0 a s).mp hz
  have ha : a ≠ 0 := hpow ▸ (cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hp0.ne')))
  obtain ⟨k, rfl⟩ := (localEulerFactor_eq_zero_iff_lattice hp ha s).mp hz
  rw [Complex.div_ofReal_re, Complex.add_re, Complex.log_re]
  simp [Complex.mul_re, Complex.mul_im]

/-- At each zero the derivative of the removed Euler factor is log p. -/
theorem hasDerivAt_localEulerFactor_at_zero {p : ℕ} (hp : 1 < p) {a s : ℂ}
    (hz : localEulerFactor p a s = 0) :
    HasDerivAt (localEulerFactor p a) (Real.log p : ℂ) s := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : a*(p : ℂ)^(-s) = 1 := (sub_eq_zero.mp hz).symm
  have hd := (hasDerivAt_id s).neg.const_cpow (.inl hp0)
  apply ((hasDerivAt_const s (1 : ℂ)).sub (hd.const_mul a)).congr_deriv
  simp only [Pi.neg_apply, id_eq, zero_sub, neg_one_mul, mul_neg, mul_one, neg_neg]
  rw [← Complex.ofReal_natCast p, ← Complex.ofReal_log (Nat.cast_nonneg p)] at *
  linear_combination (Real.log p : ℂ) * he

/-- Every local factor with nonzero base is entire. -/
theorem analyticAt_localEulerFactor {p : ℕ} (hp : 0 < p) (a s : ℂ) :
    AnalyticAt ℂ (localEulerFactor p a) s := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  apply Differentiable.analyticAt
  exact (differentiable_const 1).sub ((differentiable_id.neg.const_cpow (.inl hp0)).const_mul a)

/-- A local Euler factor has analytic order one at its zeros and zero everywhere else. -/
theorem analyticOrderAt_localEulerFactor {p : ℕ} (hp : 1 < p) (a s : ℂ) :
    analyticOrderAt (localEulerFactor p a) s = if localEulerFactor p a s = 0 then 1 else 0 := by
  have hA := analyticAt_localEulerFactor (p := p) (by omega) a s
  split_ifs with h
  · apply hA.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h
    rw [(hasDerivAt_localEulerFactor_at_zero hp h).deriv]
    exact ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hp)).ne'
  · exact hA.analyticOrderAt_eq_zero.mpr h

end AnalyticNumberTheory.DirichletSeries
