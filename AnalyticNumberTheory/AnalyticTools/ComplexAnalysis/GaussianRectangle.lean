import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.RectangleInterpolation

/-! # Gaussian localization of the maximum principle on a rectangle -/

noncomputable section

open Complex Real Set
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- On the middle horizontal line of a rectangle, the entire multiplier
exp((s−s₀)²) absorbs an exp(H²) loss on the horizontal edges at distance H.
The remaining factor depends only on the width of the rectangle. -/
theorem norm_le_on_gaussian_rectangle {f : ℂ → ℂ} {a b x y H M : ℝ}
    (hab : a < b) (hx : x ∈ Icc a b) (hH : 0 < H) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (Icc a b ×ℂ Icc (y - H) (y + H)))
    (hV : ∀ z : ℂ, (z.re = a ∨ z.re = b) → z.im ∈ Icc (y - H) (y + H) → ‖f z‖ ≤ M)
    (hE : ∀ z : ℂ, z.re ∈ Icc a b → (z.im = y - H ∨ z.im = y + H) → ‖f z‖ ≤ M * Real.exp (H ^ 2)) :
    ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ M * Real.exp ((b - a) ^ 2) := by
  let z₀ := (x : ℂ) + (y : ℂ) * I
  let g (z : ℂ) := f z * Complex.exp ((z - z₀) ^ 2)
  have hd : DifferentiableOn ℂ g (Icc a b ×ℂ Icc (y - H) (y + H)) :=
    hf.mul ((Complex.differentiable_exp.comp ((differentiable_id.sub_const z₀).pow 2)).differentiableOn)
  have hnorm (z : ℂ) : ‖g z‖ = ‖f z‖ * Real.exp ((z.re - x) ^ 2 - (z.im - y) ^ 2) := by
    simp [g, Complex.norm_exp, z₀, pow_two, Complex.mul_re, Complex.mul_im]
  have hre {z : ℂ} (hz : z.re ∈ Icc a b) : (z.re - x) ^ 2 ≤ (b - a) ^ 2 := by
    have h : |z.re - x| ≤ b - a := abs_le.mpr ⟨by linarith [hz.1, hx.2], by linarith [hz.2, hx.1]⟩
    simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  let K := M * Real.exp ((b - a) ^ 2)
  have hK : 0 ≤ K := mul_nonneg hM (Real.exp_pos _).le
  have hV' (z : ℂ) (hr : z.re = a ∨ z.re = b) (hi : z.im ∈ Icc (y - H) (y + H)) : ‖g z‖ ≤ K := by
    have hz : z.re ∈ Icc a b := by rcases hr with he | he <;> rw [he] <;> exact ⟨by linarith, by linarith⟩
    rw [hnorm]
    exact mul_le_mul (hV z hr hi) (Real.exp_le_exp.mpr (by linarith [hre hz, sq_nonneg (z.im - y)])) (Real.exp_pos _).le hM
  have hE' (z : ℂ) (hr : z.re ∈ Icc a b) (hi : z.im = y - H ∨ z.im = y + H) : ‖g z‖ ≤ K * H ^ (0 : ℕ) := by
    have him : (z.im - y) ^ 2 = H ^ 2 := by rcases hi with h | h <;> rw [h] <;> ring
    rw [hnorm, him, pow_zero, mul_one]
    apply (mul_le_mul_of_nonneg_right (hE z hr hi) (Real.exp_pos _).le).trans
    rw [mul_assoc, ← Real.exp_add, show H ^ 2 + ((z.re - x) ^ 2 - H ^ 2) = (z.re - x) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hre hr)) hM
  have h := norm_le_on_horizontal_segment (f := g) (d := H) (y := y) 0 hab hH
    (by linarith) (by linarith) hK hd hV' hE' hx
  simpa [g, z₀, K] using h

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
