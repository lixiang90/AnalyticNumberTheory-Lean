import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.RectangleInterpolation
import AnalyticNumberTheory.RiemannZeta.AbsoluteFirstMoment
import AnalyticNumberTheory.RiemannZeta.WeylStripInterpolation

/-! # Zeta first moments by moving a finite vertical contour -/

noncomputable section

open Complex Real Set MeasureTheory
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.RiemannZeta

/-- A first moment over arbitrary endpoints in the upper half-plane, uniform
for 1/2≤σ≤2. Weyl interpolation controls the two horizontal segments and the
absolute Dirichlet series on the right supplies the main term b-a. -/
theorem norm_firstMoment_sub_length_weyl {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ a b : ℝ}, σ ∈ Icc (1 / 2 : ℝ) 2 → 2 ≤ a → a ≤ b →
      ‖(∫ t : ℝ in a..b, riemannZeta ((σ : ℂ) + (t : ℂ) * I)) - ((b - a : ℝ) : ℂ)‖ ≤
        C * (b + 2) ^ (max (1 - σ) 0 / 3 + ε) := by
  obtain ⟨W, hW, hw⟩ := riemannZeta_weyl_right_half_plane hε
  let D := (2 / Real.log 2) * ∑' n : ℕ, ((n : ℝ) + 2) ^ (-(2 : ℝ))
  have hD : 0 ≤ D := mul_nonneg (div_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
    (tsum_nonneg fun _ => Real.rpow_nonneg (by positivity) _)
  refine ⟨4 * W + D, by positivity, fun {σ a b} hσ ha hab => ?_⟩
  let p (x : ℝ) := max (1 - x) 0 / 3 + ε
  let P := (b + 2) ^ p σ
  have hexp (x : ℝ) : 0 ≤ p x := by dsimp only [p]; positivity
  have hP : 1 ≤ P := Real.one_le_rpow (by linarith) (hexp σ)
  have hhol : DifferentiableOn ℂ riemannZeta (Icc σ 2 ×ℂ Icc a b) := by
    intro z hz
    apply (differentiableAt_riemannZeta ?_).differentiableWithinAt
    rintro rfl
    have h := hz.2.1
    norm_num at h
    linarith
  have hedges (x : ℝ) (hx : x ∈ Icc σ 2) (y : ℝ) (hy : y ∈ ({a, b} : Set ℝ)) :
      ‖riemannZeta ((x : ℂ) + (y : ℂ) * I)‖ ≤ W * P := by
    have hy' : y ∈ Icc a b := by
      rcases hy with rfl | hy
      · exact ⟨le_rfl, hab⟩
      · obtain rfl := Set.mem_singleton_iff.mp hy
        exact ⟨hab, le_rfl⟩
    have ht : 2 ≤ y := ha.trans hy'.1
    have h := hw (σ := x) (t := y) (hσ.1.trans hx.1) (by rwa [abs_of_nonneg (by linarith : 0 ≤ y)])
    rw [abs_of_nonneg (by linarith : 0 ≤ y)] at h
    apply h.trans (mul_le_mul_of_nonneg_left _ hW.le)
    calc
      (y + 2) ^ p x ≤ (y + 2) ^ p σ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by
        dsimp only [p]
        gcongr
        exact hx.1)
      _ ≤ P := Real.rpow_le_rpow (by linarith) (by linarith only [hy'.2]) (hexp σ)
  let V (x : ℝ) := ∫ t : ℝ in a..b, riemannZeta ((x : ℂ) + (t : ℂ) * I)
  have hshift : ‖V σ - V 2‖ ≤ 2 * (W * P) * (2 - σ) :=
    norm_vertical_integral_sub_le_horizontal hσ.2 hab hhol hedges
  have habs : ‖V 2 - ((b - a : ℝ) : ℂ)‖ ≤ D :=
    norm_integral_riemannZeta_sub_length_of_one_lt (σ := 2) (by norm_num) a b
  have hwidth : 2 - σ ≤ 2 := by linarith [hσ.1]
  change ‖V σ - ((b - a : ℝ) : ℂ)‖ ≤ (4 * W + D) * P
  calc
    _ ≤ ‖V σ - V 2‖ + ‖V 2 - ((b - a : ℝ) : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ 2 * (W * P) * 2 + D * P := add_le_add
      (hshift.trans (mul_le_mul_of_nonneg_left hwidth (by positivity)))
      (habs.trans (le_mul_of_one_le_right hD hP))
    _ = _ := by ring

/-- On [T,2T] the complex first moment on the critical line equals T with
error Oε(T^(1/6+ε)). -/
theorem criticalFirstMoment_dyadic_weyl {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T →
      ‖(∫ t : ℝ in T..(2 * T), riemannZeta (1 / 2 + (t : ℂ) * I)) - (T : ℂ)‖ ≤
        C * T ^ (1 / 6 + ε) := by
  obtain ⟨K, hK, H⟩ := norm_firstMoment_sub_length_weyl hε
  refine ⟨K * 3 ^ (1 / 6 + ε), by positivity, fun {T} hT => ?_⟩
  have h := H (σ := 1 / 2) (a := T) (b := 2 * T) (by constructor <;> norm_num) hT (by linarith)
  norm_num [show 2 * T - T = T by ring] at h
  apply h.trans
  have hp := Real.rpow_le_rpow (by linarith : 0 ≤ 2 * T + 2) (by linarith : 2 * T + 2 ≤ 3 * T)
    (by linarith : 0 ≤ 1 / 6 + ε)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by linarith : 0 ≤ T)] at hp
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hp hK.le

/-- In particular the dyadic first moment is T+O(T^(1/4)), with a single
constant for all T≥2. -/
theorem criticalFirstMoment_dyadic_quarter :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T →
      ‖(∫ t : ℝ in T..(2 * T), riemannZeta (1 / 2 + (t : ℂ) * I)) - (T : ℂ)‖ ≤
        C * T ^ (1 / 4 : ℝ) := by
  simpa only [show (1 / 6 : ℝ) + 1 / 12 = 1 / 4 by norm_num] using
    criticalFirstMoment_dyadic_weyl (ε := 1 / 12) (by norm_num)

end AnalyticNumberTheory.RiemannZeta
