import AnalyticNumberTheory.DivisorProblems.LinearTotientScaleEstimate
import AnalyticNumberTheory.DivisorProblems.QuadraticTotientAsymptotic

/-! # The complete linear inverse-totient expansion -/

noncomputable section
open Real
open AnalyticNumberTheory.AnalyticTools.Summation AnalyticNumberTheory.SieveMethods
namespace AnalyticNumberTheory.DivisorProblems

/-- The weighted difference of the harmonic profiles has limiting mass one,
with a uniform quarter-power error for real x ≥ 1. -/
theorem abs_totient_profile_correction_sub_one :
    ∃ C > 0, ∀ {x : ℝ}, 1 ≤ x →
      |(∑' d : ℕ, reciprocalTotientWeight d*harmonicProfileDifference (x/d))-1| ≤ C*x^(-(1/4) : ℝ) := by
  obtain ⟨K,hK,HK⟩ := abs_selbergDenominator_sub_log_constant_of_lt_half
    (by norm_num : (0 : ℝ) < 2/5) (by norm_num)
  let B := 4*reciprocalTotientMass + 5 + 2*|selbergDenominatorConstant|
  have hA := zero_lt_one.trans_le one_le_reciprocalTotientMass
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨13*B+10*K, by positivity, ?_⟩
  intro x hx
  have hx₀ := zero_lt_one.trans_le hx
  let Y := x^(1/3 : ℝ)
  let X := x^(-(1/4) : ℝ)
  have hp : 0 < Y := Real.rpow_pos_of_pos hx₀ _
  have hY : 1 ≤ Y := Real.one_le_rpow hx (by norm_num)
  have hyx : Y ≤ x := (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/3 : ℝ) ≤ 1)).trans_eq (Real.rpow_one x)
  have H := totient_profile_two_cutoff (by norm_num : (0 : ℝ) < 2/5) hK.le HK hY hyx
  have hl := Real.log_nonneg hx
  have hnum : 4*reciprocalTotientMass*(1+log x) + (2*(2*log x+|selbergDenominatorConstant|)+1) ≤ B*(1+log x) := by
    dsimp only [B]
    nlinarith only [hl, mul_nonneg (abs_nonneg selbergDenominatorConstant) hl]
  have hlog : (1+log x)/Y ≤ 13*X := by
    have ha := Real.log_le_rpow_div hx₀.le (by norm_num : (0 : ℝ) < 1/12)
    have hb := Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1/12)
    have hc : 1+log x ≤ 13*x^(1/12 : ℝ) := by linarith only [ha,hb]
    apply (div_le_div_of_nonneg_right hc hp.le).trans_eq
    dsimp only [Y, X]
    rw [mul_div_assoc, ← Real.rpow_sub hx₀, show (1/12 : ℝ)-1/3 = -(1/4) by norm_num]
  have hpow : x^(-(2/5) : ℝ)*Y^(2/5 : ℝ) ≤ X := by
    dsimp only [Y, X]
    rw [← Real.rpow_mul hx₀.le, ← Real.rpow_add hx₀]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  apply H.trans
  calc
    _ = (4*reciprocalTotientMass*(1+log x) + (2*(2*log x+|selbergDenominatorConstant|)+1))/Y +
        (10*K)*(x^(-(2/5) : ℝ)*Y^(2/5 : ℝ)) := by ring
    _ ≤ B*(1+log x)/Y + (10*K)*X :=
      add_le_add (div_le_div_of_nonneg_right hnum hp.le) (mul_le_mul_of_nonneg_left hpow (by positivity))
    _ ≤ _ := by
      rw [mul_div_assoc]
      have h := mul_le_mul_of_nonneg_left hlog hB.le
      change _ ≤ (13*B+10*K)*X
      linarith only [h]

/-- The secondary constant of the linear mean, expressed in terms of the
quadratic constant and the unit mass of the profile correction. -/
def linearTotientSecondaryConstant : ℝ := (quadraticTotientSecondaryConstant+1)/2

/-- The linearly weighted inverse-totient sum has constant B−A, secondary
logarithmic coefficient 1/2, and a uniform O(x⁻⁵ᐟ⁴) remainder at real x ≥ 1. -/
theorem abs_linearReciprocalTotientSum_expansion :
    ∃ C > 0, ∀ {x : ℝ}, 1 ≤ x →
      |linearReciprocalTotientSum x - reciprocalTotientMass*log x -
        (reciprocalTotientConstant-reciprocalTotientMass) -
        (log x/2 + linearTotientSecondaryConstant)/x| ≤ C*x^(-(5/4) : ℝ) := by
  obtain ⟨J,hJ,HJ⟩ := abs_totient_profile_correction_sub_one
  obtain ⟨K,hK,HK⟩ := abs_quadraticReciprocalTotientSum_expansion
  refine ⟨(J+K)/2, by positivity, ?_⟩
  intro x hx
  have hp := zero_lt_one.trans_le hx
  let U := ∑' d : ℕ, reciprocalTotientWeight d*harmonicProfileDifference (x/d)
  let E := quadraticReciprocalTotientSum x - reciprocalTotientMass*log x -
    (reciprocalTotientConstant-3*reciprocalTotientMass/2) - (log x+quadraticTotientSecondaryConstant)/x
  have hE : |E| ≤ K*x^(-(5/4) : ℝ) := HK hp
  have hU : |(U-1)/x| ≤ J*x^(-(5/4) : ℝ) := by
    rw [abs_div, abs_of_pos hp]
    apply (div_le_div_of_nonneg_right (HJ hx) hp.le).trans_eq
    rw [show (-(5/4) : ℝ) = -(1/4)-1 by norm_num, Real.rpow_sub hp, Real.rpow_one, mul_div_assoc]
  have he : linearReciprocalTotientSum x - reciprocalTotientMass*log x -
      (reciprocalTotientConstant-reciprocalTotientMass) - (log x/2+linearTotientSecondaryConstant)/x =
      ((U-1)/x + E)/2 := by
    dsimp only [U, E, linearTotientSecondaryConstant]
    rw [(hasSum_totient_harmonicProfileDifference hp).tsum_eq]
    field_simp
    ring
  rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := (abs_add_le _ _).trans (add_le_add hU hE)
  exact (div_le_div_of_nonneg_right h (by norm_num)).trans_eq (by ring)

end AnalyticNumberTheory.DivisorProblems
