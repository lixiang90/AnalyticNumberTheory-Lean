import AnalyticNumberTheory.DirichletLFunctions.TrivialZeroDerivatives
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The nonzero trivial zeros in the twisted Chebyshev formula -/

noncomputable section

open Complex
open scoped Classical
open AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.PrimeDistribution

/-- The absolute value of the n-th strictly negative trivial zero, starting with 2 in the
even case and 1 in the odd case. The parity-forced zero at the origin is counted separately. -/
def characterTrivialZeroIndex {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℕ :=
  2*(n+1) - parityExp χ

/-- The strictly negative trivial zeros all have analytic order one for a primitive character. -/
theorem analyticOrderAt_neg_characterTrivialZeroIndex {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hq : 2 ≤ q) (n : ℕ) :
    analyticOrderAt χ.LFunction (-(characterTrivialZeroIndex χ n : ℂ)) = 1 := by
  rcases χ.even_or_odd with he|ho
  · simpa [characterTrivialZeroIndex, parityExp_of_even he] using analyticOrderAt_LFunction_trivial_zero hp hq (n+1)
  · have h : 2*(n+1)-1 = 2*n+1 := by omega
    simpa [characterTrivialZeroIndex, parityExp_of_odd ho, h] using analyticOrderAt_LFunction_trivial_zero hp hq n

/-- The nonzero trivial-zero correction for a twisted Chebyshev sum at x>1.
Both parities give positive logarithmic series. -/
def characterTrivialZeroTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℝ :=
  if χ.Even then -Real.log (1-x⁻¹^2)/2 else (Real.log (1+x⁻¹)-Real.log (1-x⁻¹))/2

/-- Even characters contribute the positive series over the negative even integers. -/
theorem characterTrivialZeroTerm_of_even {q : ℕ} {χ : DirichletCharacter ℂ q} (he : χ.Even) (x : ℝ) :
    characterTrivialZeroTerm χ x = -Real.log (1-(x^2)⁻¹)/2 := by
  simp [characterTrivialZeroTerm,he,inv_pow]

/-- For an odd character the correction is one half of the logarithm of (x+1)/(x−1). -/
theorem characterTrivialZeroTerm_of_odd {q : ℕ} {χ : DirichletCharacter ℂ q} (ho : χ.Odd)
    {x : ℝ} (hx : 1 < x) : characterTrivialZeroTerm χ x = Real.log ((x+1)/(x-1))/2 := by
  have hx₀ := zero_lt_one.trans hx
  have hi : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  rw [characterTrivialZeroTerm,ite_eq_right ho.not_even,
    ←Real.log_div (by positivity : 1+x⁻¹ ≠ 0) (by linarith : 1-x⁻¹ ≠ 0)]
  congr 2
  field_simp

/-- The elementary correction has positive sign for both parities. -/
theorem characterTrivialZeroTerm_pos {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1 < x) :
    0 < characterTrivialZeroTerm χ x := by
  rcases χ.even_or_odd with he|ho
  · rw [characterTrivialZeroTerm_of_even he]
    have hs : 1 < x^2 := one_lt_pow₀ hx (by norm_num)
    have hl : Real.log (1-(x^2)⁻¹) < 0 :=
      Real.log_neg (sub_pos.mpr (inv_lt_one_of_one_lt₀ hs)) (sub_lt_self _ (by positivity))
    linarith
  · rw [characterTrivialZeroTerm_of_odd ho hx]
    exact div_pos (Real.log_pos ((one_lt_div (sub_pos.mpr hx)).mpr (by linarith))) (by norm_num)

/-- Summing the residues at all strictly negative trivial zeros gives the parity-dependent
elementary logarithm, with the sign determined by the residue at each negative integer. -/
theorem hasSum_characterTrivialZeroTerm {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1 < x) :
    HasSum (fun n => x⁻¹^(characterTrivialZeroIndex χ n)/(characterTrivialZeroIndex χ n : ℝ))
      (characterTrivialZeroTerm χ x) := by
  have hx₀ := zero_lt_one.trans hx
  have hr : |x⁻¹|<1 := by rw [abs_of_pos (inv_pos.mpr hx₀)]; exact inv_lt_one_of_one_lt₀ hx
  rcases χ.even_or_odd with he|ho
  · have hr' : |x⁻¹^2| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hr (by norm_num)
    have H := (Real.hasSum_pow_div_log_of_abs_lt_one hr').div_const 2
    rw [characterTrivialZeroTerm, ite_eq_left he]
    apply H.congr_fun
    intro n
    rw [characterTrivialZeroIndex, parityExp_of_even he, Nat.sub_zero, pow_mul]
    push_cast
    simp only [div_div, mul_comm (2 : ℝ) ((n : ℝ)+1)]
  · have H := (Real.hasSum_log_sub_log_of_abs_lt_one hr).div_const 2
    rw [characterTrivialZeroTerm, ite_eq_right ho.not_even]
    apply H.congr_fun
    intro n
    rw [characterTrivialZeroIndex, parityExp_of_odd ho, show 2*(n+1)-1=2*n+1 by omega]
    push_cast
    ring

/-- The same sum written directly with complex powers as the residues of the negative
logarithmic derivative times the Perron kernel. -/
theorem hasSum_neg_cpow_characterTrivialZero_div {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 1 < x) :
    HasSum (fun n => -((x : ℂ)^(-(characterTrivialZeroIndex χ n : ℂ)) / (-(characterTrivialZeroIndex χ n : ℂ))))
      (characterTrivialZeroTerm χ x : ℂ) := by
  apply ((Complex.ofRealCLM.hasSum (hasSum_characterTrivialZeroTerm χ hx))).congr_fun
  intro n
  simp [Complex.cpow_neg, Complex.cpow_natCast, inv_pow, div_neg]

end AnalyticNumberTheory.PrimeDistribution
