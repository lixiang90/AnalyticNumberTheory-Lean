import AnalyticNumberTheory.DirichletLFunctions.CoprimeDivisorCharacter
import AnalyticNumberTheory.DirichletLFunctions.PrincipalSummatoryDensity
import AnalyticNumberTheory.DirichletLFunctions.RootCharacterEstimates
import AnalyticNumberTheory.DivisorProblems.ConvolutionMeanRemainder

/-! # Mean of character divisor sums on reduced residues

The average over all positive integers of the divisor character sum
restricted to integers coprime to q is φ(q)L(1,χ)/q. Combining the
hyperbola estimate with Pólya–Vinogradov gives an explicit remainder.
-/

noncomputable section

open Filter Finset AnalyticNumberTheory.DivisorProblems
open scoped Topology

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The coprimality-restricted divisor sum of a nonprincipal character has an explicit square-root remainder. -/
theorem norm_coprimeCharacterDivisorSum_sub_main_le (hne : χ ≠ 1) {x : ℝ} (hx : 1 ≤ x) :
    ‖coprimeCharacterDivisorSum χ x-((q.totient : ℂ)/q)*(x : ℂ)*χ.LFunction 1‖ ≤
      (1+2*Real.sqrt q+12*Real.sqrt q*Real.log q)*Real.sqrt x := by
  let B := 4*Real.sqrt q*Real.log q
  have hq : 2 ≤ q := le_trans (by norm_num) (three_le_level_of_ne_one hne)
  have hB : 0 ≤ B := mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega)))
  have hK (t : ℝ) (ht : 1 ≤ t) :
      ‖(∑ n ∈ Icc 1 ⌊t⌋₊, χ n/(n : ℂ))-χ.LFunction 1‖ ≤ B/t := by
    rw [norm_sub_rev]
    exact (norm_LFunction_one_sub_harmonic_le hq hne t).trans
      (div_le_div_of_nonneg_left hB (by linarith) (Nat.lt_succ_floor t).le)
  rw [coprimeCharacterDivisorSum_eq_convolution]
  apply (norm_partialSum_convolution_sub_linear_le (fun n : ℕ => χ n) (fun n : ℕ => (1 : DirichletCharacter ℂ q) n)
    (fun n => χ.norm_le_one n) (fun n => (1 : DirichletCharacter ℂ q).norm_le_one n)
    (fun t _ => polya_vinogradov_Icc_one hq hne ⌊t⌋₊) (fun _ ht => norm_partialSum_principal_sub_density_le ht)
    hK hx).trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hd := mul_le_of_le_one_left hB (norm_principal_density_le_one (q := q))
  dsimp only [B] at hd ⊢
  linarith

/-- The Cesàro mean of the character divisor sum restricted to reduced residues is φ(q)L(1,χ)/q. -/
theorem tendsto_coprimeCharacterDivisorSum_div (hne : χ ≠ 1) :
    Tendsto (fun x : ℝ => coprimeCharacterDivisorSum χ x/(x : ℂ)) atTop
      (𝓝 (((q.totient : ℂ)/q)*χ.LFunction 1)) := by
  let C := 1+2*Real.sqrt q+12*Real.sqrt q*Real.log q
  let D : ℂ := (q.totient : ℂ)/q
  have hlim : Tendsto (fun x : ℝ => C * (Real.sqrt x)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx' : 0 < x := by linarith
  have hc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx'.ne'
  have he : coprimeCharacterDivisorSum χ x/(x : ℂ) - D*χ.LFunction 1 =
      (coprimeCharacterDivisorSum χ x-D*(x : ℂ)*χ.LFunction 1)/(x : ℂ) := by field_simp
  change ‖coprimeCharacterDivisorSum χ x/(x : ℂ)-D*χ.LFunction 1‖ ≤ _
  rw [he, norm_div, Complex.norm_real, Real.norm_of_nonneg hx'.le]
  calc
    _ ≤ C*Real.sqrt x/x := div_le_div_of_nonneg_right (norm_coprimeCharacterDivisorSum_sub_main_le hne hx) hx'.le
    _ = C*Real.sqrt x/(Real.sqrt x*Real.sqrt x) :=
      congrArg (fun t : ℝ => C*Real.sqrt x/t) (Real.mul_self_sqrt hx'.le).symm
    _ = _ := by field_simp [(Real.sqrt_pos.mpr hx').ne']

end AnalyticNumberTheory.DirichletLFunctions
