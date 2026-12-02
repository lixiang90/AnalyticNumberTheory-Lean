import AnalyticNumberTheory.AnalyticTools.ShiftedIntegratedPoles

/-! # The pole kernel of a first linear mean -/

noncomputable section

open Complex

namespace AnalyticNumberTheory.AnalyticTools

/-- A pole at ω contributes this term to the first linear mean normalized at x = 1. -/
def linearPoleWeight (ω : ℂ) (x : ℝ) : ℂ :=
  ((x : ℂ) ^ (ω + 1) - 1) / (ω * (ω + 1))

/-- A shift by −1 evaluates an integrated pole in terms of the ordinary coordinate x. -/
theorem exponentialShiftOfPrimitive_neg_one_integratedPole {ω : ℂ} (hω : ω ≠ 0)
    (hω' : ω ≠ -1) {x : ℝ} (hx : 1 ≤ x) :
    exponentialShiftOfPrimitive (-1) (Real.log x) (integratedPole ω) = -linearPoleWeight ω x := by
  have hx₀ := zero_lt_one.trans_le hx
  have hωy : ω ≠ ((-1 : ℝ) : ℂ) := by simpa using hω'
  rw [exponentialShiftOfPrimitive_integratedPole_of_ne_zero hω hωy (Real.log_nonneg hx) (by norm_num),
    linearPoleWeight, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx₀.ne'),
    ← Complex.ofReal_log hx₀.le, mul_comm (Real.log x : ℂ)]
  simp
  ring

/-- Absolute convergence of the linearly averaged pole series and its value as a shift
of the original logarithmic mean. The ordinates may be repeated. -/
theorem hasSum_linearPoleWeight {a : ℕ → ℂ} {b x : ℝ} (hb₀ : 0 ≤ b)
    (hb : ∀ n, (a n).re ≤ b) (hS : Summable fun n => (‖a n‖^2)⁻¹)
    (ha : ∀ n, a n ≠ 0) (ha' : ∀ n, a n ≠ -1) (hx : 1 ≤ x) :
    HasSum (fun n => linearPoleWeight (a n) x)
      (-exponentialShiftOfPrimitive (-1) (Real.log x) (fun u => ∑' n, integratedPole (a n) u)) := by
  apply (hasSum_exponentialShiftOfPrimitive_integratedPole_realShift hb₀ hb hS (Real.log_nonneg hx) (-1)).neg.congr_fun
  intro n
  simp [exponentialShiftOfPrimitive_neg_one_integratedPole (ha n) (ha' n) hx]

end AnalyticNumberTheory.AnalyticTools
