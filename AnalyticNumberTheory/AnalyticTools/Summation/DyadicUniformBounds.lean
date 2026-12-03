import AnalyticNumberTheory.AnalyticTools.Summation.DyadicTails
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Summing uniform estimates over clipped dyadic intervals -/

open Finset Real
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- A common bound on intervals Q < n ≤ R ≤ 2Q sums with at most
2 (1+log X) such bounds. Neither outer endpoint need be a power of two. -/
theorem sum_Ioc_le_of_uniform_dyadic (f : ℕ → ℝ) {d X : ℕ} (hd : 1 ≤ d) (hdX : d ≤ X)
    {A : ℝ} (hA : 0 ≤ A) (H : ∀ {Q R : ℕ}, d ≤ Q → Q ≤ X → R ≤ 2*Q → (∑ n ∈ Ioc Q R, f n) ≤ A) :
    (∑ n ∈ Ioc d X, f n) ≤ 2*(1+Real.log X)*A := by
  let k := Nat.log 2 X+1
  have hk : X ≤ 2^k := (Nat.lt_pow_succ_log_self (by decide : 1<2) X).le
  have hj (j : ℕ) (hj : j ∈ range k) : 2^j ≤ X := by
    have h := mem_range.mp hj
    exact (Nat.pow_le_pow_right (by decide : 0<2) (show j ≤ Nat.log 2 X by dsimp [k] at h;omega)).trans
      (Nat.pow_log_le_self 2 (by omega))
  rw [sum_Ioc_eq_dyadic_tails _ hd hk]
  apply (sum_le_sum (g:=fun _ : ℕ => A) (fun j hj' => ?_)).trans
  · simp only [sum_const,card_range,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hA
    have h := Real.natLog_le_logb X 2
    rw [Real.logb,Nat.cast_ofNat] at h
    have hb := (le_div_iff₀ (Real.log_pos one_lt_two)).mp h
    have h₂ : (1 : ℝ)/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    dsimp only [k];push_cast
    nlinarith only [hb,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 X))]
  · apply H (le_max_left ..) (max_le hdX (hj j hj'))
    exact (min_le_right _ _).trans (by rw [pow_succ,mul_comm];exact Nat.mul_le_mul_left _ (le_max_right ..))

end AnalyticNumberTheory.AnalyticTools.Summation
