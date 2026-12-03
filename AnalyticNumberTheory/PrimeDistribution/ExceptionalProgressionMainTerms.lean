import AnalyticNumberTheory.PrimeDistribution.CharacterAverageErrors
import AnalyticNumberTheory.PrimeDistribution.ProgressionExceptionalZero

/-! # The signed prime-progression main term of an exceptional real zero -/

noncomputable section

open Complex
open scoped Classical
open AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.PrimeDistribution

/-- The exceptional power χ(a)y^β/β before dividing by the Euler totient.
The value is zero in the absence of an exceptional character. -/
def progressionExceptionalPower {q : ℕ} [NeZero q] (Z : Option (ProgressionExceptionalZero q))
    (a : ℕ) (y : ℝ) : ℝ :=
  match Z with
  | none => 0
  | some z => (z.character a).re * (y^z.beta/z.beta)

/-- The main term (y−χ(a)y^β/β)/φ(q) of ψ and θ, with the ordinary term
y/φ(q) in the absence of an exceptional zero. -/
def progressionPowerMain {q : ℕ} [NeZero q] (Z : Option (ProgressionExceptionalZero q))
    (a : ℕ) (y : ℝ) : ℝ :=
  (y-progressionExceptionalPower Z a y)/(q.totient : ℝ)

/-- At each fixed endpoint the main term has absolute value at most 3y/φ(q),
including y=1 and y=2 where Abel summation introduces lower-endpoint terms. -/
theorem abs_progressionPowerMain_le {q : ℕ} [NeZero q] (Z : Option (ProgressionExceptionalZero q))
    (a : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    |progressionPowerMain Z a y| ≤ 3*y/(q.totient : ℝ) := by
  have hy₀ := zero_lt_one.trans_le hy
  have hpow : |progressionExceptionalPower Z a y| ≤ 2*y := by
    cases Z with
    | none => simp [progressionExceptionalPower]; positivity
    | some z =>
      have hb : 0 < z.beta := by linarith [z.half_le]
      have hs : |(z.character a).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans (z.character.norm_le_one (a : ZMod q))
      have hβ : y^z.beta ≤ y := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hy z.lt_one.le
      have hv : y^z.beta/z.beta ≤ 2*y := (div_le_iff₀ hb).mpr (by
        nlinarith only [hβ,mul_le_mul_of_nonneg_right z.half_le hy₀.le])
      rw [progressionExceptionalPower,abs_mul,abs_of_nonneg (div_nonneg (Real.rpow_nonneg hy₀.le _) hb.le)]
      exact (mul_le_of_le_one_left (by positivity) hs).trans hv
  rw [progressionPowerMain,abs_div,show |(q.totient : ℝ)|=(q.totient : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := abs_sub y (progressionExceptionalPower Z a y)
  rw [abs_of_pos hy₀] at h
  linarith only [h,hpow]

/-- Averaging the exceptional character correction produces the signed
difference of exceptional powers between the two endpoints. -/
theorem characterClassAverage_exceptionalCorrection {q : ℕ} [NeZero q]
    (Z : Option (ProgressionExceptionalZero q)) (a : ℕ) (y : ℝ) :
    characterClassAverage q a (fun χ => exceptionalCharacterCorrection Z χ y) =
      (((progressionExceptionalPower Z a y - progressionExceptionalPower Z a 1)/(q.totient : ℝ) : ℝ) : ℂ) := by
  classical
  cases Z with
  | none => simp [exceptionalCharacterCorrection,characterClassAverage,progressionExceptionalPower]
  | some z =>
    have hc : star (z.character a) = ((z.character a).re : ℂ) := by
      apply Complex.ext <;> simp [z.realCharacter (a : ZMod q)]
    rw [show (fun χ => exceptionalCharacterCorrection (some z) χ y) =
      (fun χ => if χ=z.character then (((y^z.beta-1)/z.beta : ℝ) : ℂ) else 0) from rfl,
      characterClassAverage_single,hc]
    simp only [progressionExceptionalPower,Real.one_rpow]
    push_cast
    ring

/-- The principal linear model minus the exceptional correction has character
average equal to the change in the progression main term from one to y. -/
theorem characterClassAverage_page_model {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    (Z : Option (ProgressionExceptionalZero q)) (y : ℝ) :
    characterClassAverage q a (fun χ => (if χ=1 then ((y-1 : ℝ) : ℂ) else 0) -
      exceptionalCharacterCorrection Z χ y) =
      ((progressionPowerMain Z a y-progressionPowerMain Z a 1 : ℝ) : ℂ) := by
  classical
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  rw [characterClassAverage_sub,characterClassAverage_single,characterClassAverage_exceptionalCorrection,
    MulChar.one_apply hu,star_one,one_mul]
  unfold progressionPowerMain
  push_cast
  ring

end AnalyticNumberTheory.PrimeDistribution
