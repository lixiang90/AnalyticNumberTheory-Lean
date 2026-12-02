import AnalyticNumberTheory.DirichletLFunctions.CharacterSums
import AnalyticNumberTheory.AnalyticTools.Summation.MidpointHarmonic

/-! # A Pólya–Vinogradov bound with coefficient one at odd modulus

Pairing the two halves of the cosecant kernel gives a harmonic sum ending
at (q−1)/2. The midpoint logarithmic estimate makes the bound strict.
-/

noncomputable section

open Finset
open AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.DirichletLFunctions

/-- The cosecant kernel sum is strictly smaller than q log q for odd q ≥ 3. -/
theorem sum_inv_sin_pi_div_lt_of_odd {q : ℕ} (hq : 2 ≤ q) (ho : Odd q) :
    (∑ a ∈ Ico 1 q, (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹) < (q : ℝ)*Real.log q := by
  have hodd := Nat.odd_iff.mp ho
  have he : 2*((q/2 : ℕ) : ℝ)+1 = q := by exact_mod_cast (show 2*(q/2)+1=q by omega)
  have h := sum_Icc_inv_lt_log_two_mul_add_one (m := q/2) (by omega)
  rw [he] at h
  exact (sum_inv_sin_pi_div_le_harmonic hq).trans_lt (mul_lt_mul_of_pos_left h (by exact_mod_cast (by omega : 0 < q)))

/-- Every interval sum of a primitive character at odd modulus has norm strictly below √q log q. -/
theorem polya_vinogradov_primitive_odd {q : ℕ} (hq : 2 ≤ q) (ho : Odd q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (M N : ℕ) :
    ‖∑ n ∈ Ioc M (M+N), χ n‖ < Real.sqrt q * Real.log q := by
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h := (norm_char_sum_mul_sqrt_le_cosecants hq hχ M N).trans_lt (sum_inv_sin_pi_div_lt_of_odd hq ho)
  apply (mul_lt_mul_iff_left₀ (Real.sqrt_pos.mpr hq₀)).mp
  calc
    _ < (q : ℝ)*Real.log q := h
    _ = (Real.sqrt q * Real.log q) * Real.sqrt q := by
      rw [mul_right_comm, Real.mul_self_sqrt hq₀.le]

end AnalyticNumberTheory.DirichletLFunctions
