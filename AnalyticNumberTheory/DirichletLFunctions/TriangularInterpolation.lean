import AnalyticNumberTheory.DirichletLFunctions.TriangularCharacterSums

/-! # Real endpoints for triangular character weights

The triangular sum at a real endpoint is the linear interpolation of
its two adjacent integer values. Bounds that are constant or linear
in the endpoint therefore interpolate as well.
-/

noncomputable section

open Finset AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ}

/-- The triangular weight x−n on all positive integers up to a real endpoint x. -/
def triangularCharacterSumReal (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, ((x : ℂ)-(n : ℂ))*χ n

/-- Increasing an integral triangular endpoint by one adds its ordinary inclusive character sum. -/
theorem triangularCharacterSum_succ (χ : DirichletCharacter ℂ q) (N : ℕ) :
    triangularCharacterSum χ (N+1) = triangularCharacterSum χ N + ∑ n ∈ Icc 1 N, χ n := by
  simp only [triangularCharacterSum, sum_linearWeight_eq_sum_prefix, sum_range_succ]

/-- The real-endpoint triangular function takes the original value at a natural number. -/
@[simp]
theorem triangularCharacterSumReal_natCast (χ : DirichletCharacter ℂ q) (N : ℕ) :
    triangularCharacterSumReal χ N = triangularCharacterSum χ N := by
  simp only [triangularCharacterSumReal, Nat.floor_natCast, Complex.ofReal_natCast, triangularCharacterSum]

/-- With N=⌊x⌋ and t=x−N, the real triangular sum is (1−t)W(N)+tW(N+1). -/
theorem triangularCharacterSumReal_eq_interpolation (χ : DirichletCharacter ℂ q) (x : ℝ) :
    triangularCharacterSumReal χ x =
      ((1-(x-(⌊x⌋₊ : ℝ)) : ℝ) : ℂ)*triangularCharacterSum χ ⌊x⌋₊ +
      ((x-(⌊x⌋₊ : ℝ) : ℝ) : ℂ)*triangularCharacterSum χ (⌊x⌋₊+1) := by
  rw [triangularCharacterSum_succ]
  simp only [triangularCharacterSumReal, triangularCharacterSum, mul_add, mul_sum]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  push_cast
  ring

/-- An integer bound C min(B,N) interpolates to C min(B,x) at every nonnegative real endpoint. -/
theorem norm_triangularCharacterSumReal_le_of_nat (χ : DirichletCharacter ℂ q) {B C : ℝ} (hC : 0 ≤ C)
    (h : ∀ N : ℕ, ‖triangularCharacterSum χ N‖ ≤ C*min B (N : ℝ)) {x : ℝ} (hx : 0 ≤ x) :
    ‖triangularCharacterSumReal χ x‖ ≤ C*min B x := by
  let N := ⌊x⌋₊
  let t := x-(N : ℝ)
  have ht : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hx)
  have ht' : 0 ≤ 1-t := by dsimp only [t, N]; linarith [Nat.lt_floor_add_one x]
  have hh : ‖triangularCharacterSumReal χ x‖ ≤
      (1-t)*(C*min B (N : ℝ)) + t*(C*min B ((N+1 : ℕ) : ℝ)) := by
    rw [triangularCharacterSumReal_eq_interpolation]
    apply (norm_add_le ..).trans
    change ‖((1-t : ℝ) : ℂ)*_‖ + ‖(t : ℂ)*_‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht', Real.norm_of_nonneg ht]
    exact add_le_add (mul_le_mul_of_nonneg_left (h N) ht') (mul_le_mul_of_nonneg_left (h (N+1)) ht)
  apply hh.trans
  rw [mul_min_of_nonneg B x hC]
  apply le_min
  · calc
      _ ≤ (1-t)*(C*B)+t*(C*B) := by gcongr <;> exact min_le_left ..
      _ = _ := by ring
  · calc
      _ ≤ (1-t)*(C*(N : ℝ))+t*(C*((N+1 : ℕ) : ℝ)) := by gcongr <;> exact min_le_right ..
      _ = _ := by dsimp only [t]; push_cast; ring

end AnalyticNumberTheory.DirichletLFunctions
