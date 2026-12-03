import AnalyticNumberTheory.AnalyticTools.LinearPoleSecondDifference
import AnalyticNumberTheory.DirichletSeries.LinearMeanDifferences
import AnalyticNumberTheory.PrimeDistribution.LinearExplicitFormula
import AnalyticNumberTheory.RiemannZeta.TrivialZeroBounds

/-! # Recovering a single von Mangoldt coefficient from the zeros of zeta -/

noncomputable section

open Complex Real Finset Filter
open scoped ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.DirichletSeries AnalyticNumberTheory.RiemannZeta
namespace AnalyticNumberTheory.PrimeDistribution

/-- Both series of pole second differences converge absolutely at every
real base point x≥1. The nontrivial zeros are repeated with their analytic multiplicities. -/
theorem summable_norm_linearPoleSecondDifference_zeta (Z : ZetaZeroEnumeration) {x : ℝ} (hx : 1 ≤ x) :
    (Summable fun n => ‖linearPoleSecondDifference (Z.zero n) x‖) ∧
      Summable fun n => ‖linearPoleSecondDifference (trivialZetaZero n) x‖ := by
  have h₀ := summable_norm_linearPoleWeight_zeta Z hx
  have h₁ := summable_norm_linearPoleWeight_zeta Z (show 1 ≤ x + 1 by linarith)
  have h₂ := summable_norm_linearPoleWeight_zeta Z (show 1 ≤ x + 2 by linarith)
  exact ⟨(hasSum_linearPoleSecondDifference h₀.1.of_norm h₁.1.of_norm h₂.1.of_norm).summable.norm,
    (hasSum_linearPoleSecondDifference h₀.2.of_norm h₁.2.of_norm h₂.2.of_norm).summable.norm⟩

/-- The pole at one contributes exactly one to the second difference of
the integrated explicit formula. Subtracting the absolutely convergent
contributions of both zero families gives Λ(m+1) itself. -/
theorem vonMangoldt_eq_zero_second_differences (Z : ZetaZeroEnumeration) {m : ℕ} (hm : 1 ≤ m) :
    (Λ (m + 1) : ℂ) = 1 - (∑' n, linearPoleSecondDifference (Z.zero n) m) -
      ∑' n, linearPoleSecondDifference (trivialZetaZero n) m := by
  have hx : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hx₁ : 1 ≤ (m : ℝ) + 1 := by linarith
  have hx₂ : 1 ≤ (m : ℝ) + 2 := by linarith
  have h₀ := summable_norm_linearPoleWeight_zeta Z hx
  have h₁ := summable_norm_linearPoleWeight_zeta Z hx₁
  have h₂ := summable_norm_linearPoleWeight_zeta Z hx₂
  have hN := (hasSum_linearPoleSecondDifference h₀.1.of_norm h₁.1.of_norm h₂.1.of_norm).tsum_eq
  have hT := (hasSum_linearPoleSecondDifference h₀.2.of_norm h₁.2.of_norm h₂.2.of_norm).tsum_eq
  rw [← linearWeightedSum_second_difference (fun n => (Λ n : ℂ)) m,
    linearWeightedSum_vonMangoldt_explicit_formula Z hx₂, linearWeightedSum_vonMangoldt_explicit_formula Z hx₁,
    linearWeightedSum_vonMangoldt_explicit_formula Z hx, hN, hT]
  push_cast
  ring

/-- Beyond x=1 the full trivial-zero contribution is bounded by
1/(x³−x), by summing the individual estimates x^(−2n−3). -/
theorem norm_tsum_trivial_zero_second_differences {x : ℝ} (hx : 1 < x) :
    ‖∑' n, linearPoleSecondDifference (trivialZetaZero n) x‖ ≤ 1 / (x ^ 3 - x) := by
  have hx₀ := zero_lt_one.trans hx
  let q := (x ^ 2)⁻¹
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq : q < 1 := by
    dsimp [q]
    exact (inv_lt_one₀ (by positivity)).mpr (one_lt_pow₀ hx (by norm_num))
  have hsum := (hasSum_geometric_of_lt_one hq₀ hq).mul_left ((x ^ 3)⁻¹)
  have hterm (n : ℕ) : ‖linearPoleSecondDifference (trivialZetaZero n) x‖ ≤ (x ^ 3)⁻¹ * q ^ n := by
    have hσ : (trivialZetaZero n).re ≤ -2 := by rw [re_trivialZetaZero]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hn : trivialZetaZero n ≠ -1 := by intro he; rw [he] at hσ; norm_num at hσ
    apply (norm_linearPoleSecondDifference_le (trivialZetaZero_ne_zero n) hn (by linarith) hx₀).trans_eq
    rw [re_trivialZetaZero, show -2 * ((n : ℝ) + 1) - 1 = -(3 : ℝ) + -(2 : ℝ) * n by ring,
      Real.rpow_add hx₀, Real.rpow_mul hx₀.le, Real.rpow_natCast, Real.rpow_neg hx₀.le, Real.rpow_neg hx₀.le]
    norm_num [q]
  apply (tsum_of_norm_bounded hsum hterm).trans_eq
  have hd : x ^ 3 - x ≠ 0 := by
    rw [show x ^ 3 - x = x * (x - 1) * (x + 1) by ring]
    exact (mul_pos (mul_pos hx₀ (sub_pos.mpr hx)) (by linarith)).ne'
  have hf : 1 - (x ^ 2)⁻¹ ≠ 0 := sub_ne_zero.mpr hq.ne'
  dsimp [q]
  field_simp [hx₀.ne', hf, hd]
  <;> ring

/-- Omitting all trivial zeros in the individual coefficient formula
costs at most 1/(m³−m) at each integer m≥2. -/
theorem norm_zero_second_differences_sub_vonMangoldt (Z : ZetaZeroEnumeration) {m : ℕ} (hm : 2 ≤ m) :
    ‖(∑' n, linearPoleSecondDifference (Z.zero n) m) - (1 - (Λ (m + 1) : ℂ))‖ ≤
      1 / ((m : ℝ) ^ 3 - m) := by
  have h := vonMangoldt_eq_zero_second_differences Z (m := m) (by omega)
  rw [show (∑' n, linearPoleSecondDifference (Z.zero n) m) - (1 - (Λ (m + 1) : ℂ)) =
      -(∑' n, linearPoleSecondDifference (trivialZetaZero n) m) by linear_combination h]
  rw [norm_neg]
  exact norm_tsum_trivial_zero_second_differences (by exact_mod_cast (show 1 < m by omega))

end AnalyticNumberTheory.PrimeDistribution
