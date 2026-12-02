import AnalyticNumberTheory.AnalyticTools.ResiduePrefixEnergy
import AnalyticNumberTheory.DirichletLFunctions.CenteredCharacterEnergy
import AnalyticNumberTheory.DirichletLFunctions.TriangularInterpolation
import Mathlib.Data.Nat.Periodic

/-! # Square-root cancellation after subtracting the triangular drift

The centered triangular sum is a short prefix of the centered array of
incomplete character sums. Its energy bound gives a uniform error of
at most q√q/2, with no condition on the parity of the primitive character.
-/

noncomputable section

open Finset AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- After subtracting the linear drift, the integral triangular sum is bounded by q√(N mod q)/2. -/
theorem norm_triangularCharacterSum_sub_mean_le (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (N : ℕ) :
    ‖triangularCharacterSum χ N-(N : ℂ)*characterPrefixMean χ‖ ≤
      ((q : ℝ)/2)*Real.sqrt (N%q : ℕ) := by
  let F (a : ZMod q) := cyclicPrefix (fun b => χ b) (a+1)-characterPrefixMean χ
  have hs (M : ℕ) : triangularCharacterSum χ M-(M : ℂ)*characterPrefixMean χ = ∑ n ∈ range M, F n := by
    rw [triangularCharacterSum_eq_sum_cyclicPrefix hne]
    simp only [F, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  have hp := (triangularCharacterSum_sub_mean_periodic hne).map_mod_nat N
  change triangularCharacterSum χ (N%q)-((N%q : ℕ) : ℂ)*characterPrefixMean χ = _ at hp
  rw [← hp, hs]
  apply (norm_sum_residue_prefix_le_sqrt_energy F (Nat.mod_lt N (NeZero.pos q)).le).trans
  have hroot : Real.sqrt (∑ a, ‖F a‖^2) ≤ (q : ℝ)/2 := by
    refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
    exact (sum_sq_norm_centeredCharacterPrefix_le hχ hne).trans_eq (by ring)
  rw [mul_comm ((q : ℝ)/2)]
  exact mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _)

/-- The centered real triangular sum of any primitive nonprincipal character is uniformly bounded by q√q/2. -/
theorem norm_triangularCharacterSumReal_sub_mean_le (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {x : ℝ} (hx : 0 ≤ x) :
    ‖triangularCharacterSumReal χ x-(x : ℂ)*characterPrefixMean χ‖ ≤ (q : ℝ)/2*Real.sqrt q := by
  let C := (q : ℝ)/2*Real.sqrt q
  let N := ⌊x⌋₊
  let t := x-(N : ℝ)
  let A := characterPrefixMean χ
  have ht : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hx)
  have ht' : 0 ≤ 1-t := by dsimp only [t, N]; linarith [Nat.lt_floor_add_one x]
  have hb (m : ℕ) : ‖triangularCharacterSum χ m-(m : ℂ)*A‖ ≤ C := by
    apply (norm_triangularCharacterSum_sub_mean_le hχ hne m).trans
    dsimp only [C]
    gcongr
    exact_mod_cast (Nat.mod_lt m (NeZero.pos q)).le
  have hi : triangularCharacterSumReal χ x-(x : ℂ)*A =
      ((1-t : ℝ) : ℂ)*(triangularCharacterSum χ N-(N : ℂ)*A) +
      (t : ℂ)*(triangularCharacterSum χ (N+1)-((N+1 : ℕ) : ℂ)*A) := by
    rw [triangularCharacterSumReal_eq_interpolation]
    dsimp only [t, N]
    push_cast
    ring
  change ‖triangularCharacterSumReal χ x-(x : ℂ)*A‖ ≤ C
  rw [hi]
  apply (norm_add_le ..).trans
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht', Real.norm_of_nonneg ht]
  calc
    _ ≤ (1-t)*C+t*C := add_le_add (mul_le_mul_of_nonneg_left (hb N) ht') (mul_le_mul_of_nonneg_left (hb (N+1)) ht)
    _ = _ := by ring

/-- For an odd primitive character the linear term is x τ(χ)L(1,χ⁻¹)/(πi), with a uniform remainder. -/
theorem norm_triangularCharacterSumReal_sub_odd_main_le (hχ : χ.IsPrimitive) (ho : χ.Odd)
    {x : ℝ} (hx : 0 ≤ x) :
    ‖triangularCharacterSumReal χ x-(x : ℂ)*(gaussSum χ 1*(χ⁻¹).LFunction 1/((Real.pi : ℂ)*Complex.I))‖ ≤
      (q : ℝ)/2*Real.sqrt q := by
  have hne : χ ≠ 1 := by
    rintro rfl
    exact DirichletCharacter.not_even_and_odd _ ⟨DirichletCharacter.even_one, ho⟩
  rw [← characterPrefixMean_eq_gauss_mul_LFunction_of_odd hχ ho]
  exact norm_triangularCharacterSumReal_sub_mean_le hχ hne hx

end AnalyticNumberTheory.DirichletLFunctions
