import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.PhragmenLindelof

/-! # The horizontal edge in uniform half-strip estimates -/

noncomputable section
open Complex
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- A family bounded by one on both vertical edges of the half-strip
with real part in [-2,2] and imaginary part at least one. -/
def halfStripExample (n : ℕ) (s : ℂ) : ℂ := (2/s)^n

/-- Each member is holomorphic on the open half-strip and continuous on its closure. -/
theorem halfStripExample_regular (n : ℕ) :
    DiffContOnCl ℂ (halfStripExample n) (upperHalfStripOpen (-2) 2 1) := by
  have hne (z : ℂ) (hz : z ∈ upperHalfStripClosed (-2) 2 1) : z ≠ 0 := by
    have h : 1 ≤ z.im := hz.2.2
    rintro rfl
    norm_num at h
  constructor
  · exact ((differentiableOn_const (2:ℂ)).div differentiableOn_id
      (fun z hz => hne z (upperHalfStripOpen_subset_closed _ _ _ hz))).pow n
  · rw [closure_upperHalfStripOpen (by norm_num : (-2:ℝ) < 2)]
    exact (continuousOn_const.div continuousOn_id hne).pow n

/-- The bound along both vertical sides is independent of the height and index. -/
theorem halfStripExample_side (n : ℕ) {s : ℂ} (hs : 2 ≤ |s.re|) :
    ‖halfStripExample n s‖ ≤ 1 := by
  have h := hs.trans (abs_re_le_norm s)
  rw [halfStripExample, norm_pow, norm_div, norm_ofNat]
  exact pow_le_one₀ (by positivity) ((div_le_one (by linarith : 0 < ‖s‖)).mpr h)

/-- The scaled subexponential condition holds uniformly with conductor 2^n and
constant 1/ε for every ε > 0, even at height one. -/
theorem halfStripExample_growth {ε : ℝ} (hε : 0 < ε) (n : ℕ) {s : ℂ} (hs : 1 ≤ s.im) :
    ‖halfStripExample n s‖ ≤ (1/ε) * Real.exp (ε * 2^n * s.im) := by
  have hn := hs.trans ((le_abs_self _).trans (abs_im_le_norm s))
  rw [halfStripExample, norm_pow, norm_div, norm_ofNat]
  refine (pow_le_pow_left₀ (by positivity) (div_le_self (by norm_num) hn) n).trans ?_
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hε, mul_comm]
  refine (le_mul_of_one_le_right (by positivity) hs).trans ?_
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

/-- The norms at the midpoint of the horizontal edge are unbounded. -/
theorem halfStripExample_bottom (n : ℕ) : ‖halfStripExample n I‖ = 2^n := by
  simp [halfStripExample]

/-- Uniform vertical side bounds and scaled subexponential growth do not give
a uniform bound on the half-strip without control of the horizontal edge. -/
theorem halfStripExample_not_bounded :
    ¬ ∃ M : ℝ, ∀ n : ℕ, ∀ s ∈ upperHalfStripClosed (-2) 2 1, ‖halfStripExample n s‖ ≤ M := by
  rintro ⟨M,hM⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt M (by norm_num : (1:ℝ) < 2)
  have h := hM n I (by norm_num [upperHalfStripClosed])
  rw [halfStripExample_bottom] at h
  exact hn.not_ge h

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
