import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.CaratheodoryExtremal
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow

/-! # Equality for the interior Borel–Carathéodory derivative estimates -/

noncomputable section
open Metric Complex Set
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- The smaller-disk modulus estimate works for every real upper bound M,
including negative M, by keeping the center value until the last step. -/
theorem borel_caratheodory_modulus {f : ℂ → ℂ} {c z : ℂ} {R r M : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hf : DifferentiableOn ℂ f (ball c R))
    (hM : ∀ w ∈ ball c R, (f w).re ≤ M) (hz : z ∈ closedBall c r) :
    ‖f z‖ ≤ 2*r/(R-r)*M + (R+r)/(R-r)*‖f c‖ := by
  have h₁ := borel_caratheodory_sub_on_closedBall hr hrR hf hM hz
  have h₂ : M - (f c).re ≤ M + ‖f c‖ := by
    linarith [(abs_le.mp (abs_re_le_norm (f c))).1]
  have ht := sub_pos.mpr hrR
  calc
    _ ≤ ‖f z-f c‖ + ‖f c‖ := by simpa using norm_add_le (f z-f c) (f c)
    _ ≤ 2*r/(R-r)*(M+‖f c‖) + ‖f c‖ :=
      add_le_add_left (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))) _
    _ = _ := by field_simp; ring

/-- An extremal with a single pole at one, valid for every derivative order. -/
def caratheodoryDiskExample (z : ℂ) : ℂ := 2 + 2 * (1/(z-1))

/-- Normalization and the real-part constraint for the disk extremal. -/
theorem caratheodoryDiskExample_spec :
    DifferentiableOn ℂ caratheodoryDiskExample (ball (0:ℂ) 1) ∧
      caratheodoryDiskExample 0 = 0 ∧ ∀ z ∈ ball (0:ℂ) 1, (caratheodoryDiskExample z).re < 1 := by
  have hn (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : z-1 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h] at hz
    simp at hz
  refine ⟨?_, by norm_num [caratheodoryDiskExample], ?_⟩
  · exact (((differentiable_const (1:ℂ)).differentiableOn.div
      (differentiable_id.sub_const _).differentiableOn hn).const_mul _).const_add _
  · intro z hz
    have he : caratheodoryDiskExample z = caratheodoryExtremal 1 (-z) := by
      rw [caratheodoryDiskExample, caratheodoryExtremal, pow_one,
        show 1 + -z = -(z-1) by ring, div_neg]
      field_simp [hn z hz]
      ring
    rw [he]
    exact caratheodoryExtremal_re_lt_one (by decide) (by simpa using hz)

/-- Equality in the all-order bound at every real radius of the unit disk. -/
theorem norm_iteratedDeriv_caratheodoryDiskExample {k : ℕ} (hk : 0 < k) {r : ℝ}
    (hr1 : r < 1) :
    ‖iteratedDeriv k caratheodoryDiskExample (r:ℂ)‖ = 2*(k.factorial:ℝ)/(1-r)^(k+1) := by
  have hd := iteratedDerivWithin_one_div (𝕜 := ℂ) k isOpen_univ (mem_univ ((r:ℂ)-1))
  rw [iteratedDerivWithin_univ] at hd
  unfold caratheodoryDiskExample
  rw [iteratedDeriv_const_add hk, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_sub_const (f := fun z : ℂ => 1/z)]
  dsimp only
  rw [hd]
  dsimp only
  have hn : ‖(r:ℂ)-1‖ = 1-r := by
    rw [norm_sub_rev, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hr1)]
  rw [show (-1-(k:ℤ)) = -((k+1:ℕ):ℤ) by omega, zpow_neg, zpow_natCast]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, norm_natCast, norm_inv, hn]
  norm_num
  ring

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
