import AnalyticNumberTheory.DivisorProblems.QuadraticReciprocalTotients
import AnalyticNumberTheory.AnalyticTools.Summation.QuadraticHarmonicProfile
import AnalyticNumberTheory.SieveMethods.SelbergDenominatorRemainder

/-! # Recovering the secondary inverse-totient terms by dilation -/

noncomputable section
open Real Finset
open AnalyticNumberTheory.AnalyticTools.Summation AnalyticNumberTheory.SieveMethods

namespace AnalyticNumberTheory.DivisorProblems

/-- The unnormalized squarefree divisor weights have the unrestricted
Selberg denominator as their summatory function. -/
theorem sum_reciprocalTotientWeight_eq_selbergDenominator (y : ℝ) :
    (∑ d ∈ Icc 1 ⌊y⌋₊, reciprocalTotientWeight d) = selbergDenominator y := by
  simp only [reciprocalTotientWeight_apply, selbergDenominator, sum_filter]

/-- The error in the centered quadratic average, multiplied by x, is precisely
the dilation sum of the harmonic profile against the unnormalized weights. -/
theorem hasSum_dilated_quadraticTotientProfile {x : ℝ} (hx : 0 < x) :
    HasSum (fun d : ℕ => reciprocalTotientWeight d * quadraticHarmonicProfile (x/d))
      (x*(quadraticReciprocalTotientSum x - reciprocalTotientMass*log x -
        (reciprocalTotientConstant - 3*reciprocalTotientMass/2))) := by
  let g := reciprocalTotientCoefficient
  let c := eulerMascheroniConstant - 3/2
  have h₁ : Summable (fun d : ℕ => g d * quadraticHarmonicSum (x/d)) := by
    apply (hasSum_sum_of_ne_finset_zero (s := Icc 1 ⌊x⌋₊) (L := .unconditional ℕ) ?_).summable
    intro d hd
    by_cases h : d = 0
    · simp [g, h, reciprocalTotientCoefficient]
    have hl : ⌊x⌋₊ < d := by simp only [mem_Icc, not_and_or, not_le] at hd; omega
    simp [quadraticHarmonicSum, Nat.floor_div_natCast, Nat.div_eq_of_lt hl]
  have h₂ : Summable fun d : ℕ => g d * log x := summable_reciprocalTotientCoefficient.mul_right _
  have h₃ : Summable fun d : ℕ => g d*(c-log d) := by
    simp_rw [mul_sub]
    exact (summable_reciprocalTotientCoefficient.mul_right c).sub summable_reciprocalTotientCoefficient_mul_log
  have hconst : (∑' d : ℕ, g d*(c-log d)) = reciprocalTotientConstant-3*reciprocalTotientMass/2 := by
    simp_rw [mul_sub]
    rw [(summable_reciprocalTotientCoefficient.mul_right c).tsum_sub summable_reciprocalTotientCoefficient_mul_log,
      tsum_mul_right, reciprocalTotientConstant_eq_mass_sub_moment]
    change reciprocalTotientMass * (eulerMascheroniConstant-3/2) - _ = _
    ring
  let E (d : ℕ) := g d * quadraticHarmonicSum (x/d) - g d*log x - g d*(c-log d)
  have he (d : ℕ) : x * E d = reciprocalTotientWeight d * quadraticHarmonicProfile (x/d) := by
    by_cases hd : d = 0
    · simp [hd, E, g, reciprocalTotientCoefficient]
    have hp : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    dsimp only [E, g, c, quadraticHarmonicProfile, reciprocalTotientCoefficient]
    rw [Real.log_div hx.ne' hp.ne']
    field_simp
    <;> ring
  have hE : Summable E := (h₁.sub h₂).sub h₃
  have hs := (hE.mul_left x).congr he
  have hsum : (∑' d : ℕ, reciprocalTotientWeight d * quadraticHarmonicProfile (x/d)) =
      x*(quadraticReciprocalTotientSum x - reciprocalTotientMass*log x -
        (reciprocalTotientConstant - 3*reciprocalTotientMass/2)) := by
    simp_rw [← he]
    rw [tsum_mul_left, quadraticReciprocalTotientSum_eq_convolution hx]
    dsimp only [E]
    rw [(h₁.sub h₂).tsum_sub h₃, h₁.tsum_sub h₂, tsum_mul_right, hconst]
    rfl
  rw [← hsum]
  exact hs.hasSum

end AnalyticNumberTheory.DivisorProblems
