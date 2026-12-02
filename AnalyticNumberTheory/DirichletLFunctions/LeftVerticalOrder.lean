import AnalyticNumberTheory.DirichletLFunctions.ReflectionStripAsymptotic
import AnalyticNumberTheory.DirichletLFunctions.ZeroFreeRegion
import AnalyticNumberTheory.DirichletSeries.VerticalPowerComparison

/-! # Exact growth on lines to the left of the critical strip

The dual L-function and its reciprocal are bounded on the reflected
line of absolute convergence. Thus the power in the gamma ratio gives
both an upper and a positive lower bound.
-/

noncomputable section

open Complex Set
open AnalyticNumberTheory.DirichletSeries

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {σ : ℝ}

/-- On every line σ < 0, a primitive L-function is bounded above and below by positive multiples of |t|^(1/2−σ). -/
theorem primitiveLFunction_left_power_bounds (hp : χ.IsPrimitive) (hσ : σ < 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, 2 ≤ |t| →
      c*|t|^(1/2-σ) ≤ ‖χ.LFunction ((σ : ℂ)+t*I)‖ ∧
        ‖χ.LFunction ((σ : ℂ)+t*I)‖ ≤ C*|t|^(1/2-σ) := by
  obtain ⟨K,hK,H⟩ := primitiveLFunction_reflection_norm_bounds σ σ
  let A := ((q : ℝ)/(2*Real.pi))^(1/2-σ)
  let B := 1+1/(-σ)
  have hA : 0 < A := Real.rpow_pos_of_pos (div_pos (Nat.cast_pos.mpr (NeZero.pos q))
    (mul_pos two_pos Real.pi_pos)) _
  have hB : 0 < B := add_pos zero_lt_one (one_div_pos.mpr (neg_pos.mpr hσ))
  refine ⟨K⁻¹*A/B, K*A*B, by positivity, by positivity, ?_⟩
  intro t ht
  let s := (σ : ℂ)+t*I
  have hr : s.re = σ := by simp [s]
  have hi : s.im = t := by simp [s]
  have hw : 1 < (1-s).re := by simp [hr]; linarith
  obtain ⟨lo,up⟩ := H hp (s := s) (by simp [hr]) (by simpa [hi] using ht)
  have hpwr : ((q : ℝ)*|s.im|/(2*Real.pi))^(1/2-s.re) = A*|t|^(1/2-σ) := by
    rw [hi, hr, show (q : ℝ)*|t|/(2*Real.pi) = ((q : ℝ)/(2*Real.pi))*|t| by ring,
      Real.mul_rpow (by positivity) (abs_nonneg t)]
  rw [hpwr] at lo up
  have hb : ‖(star χ).LFunction (1-s)‖ ≤ B := by
    simpa [B, hr] using norm_LFunction_le_one_add_inv (star χ) hw
  have hb' : ‖((star χ).LFunction (1-s))⁻¹‖ ≤ B := by
    simpa [B, hr] using norm_inv_LFunction_le_one_add_inv (star χ) hw
  have hpos : 0 < ‖(star χ).LFunction (1-s)‖ := norm_pos_iff.mpr
    ((star χ).LFunction_ne_zero_of_one_le_re (.inr (by intro he; simp [he] at hw)) hw.le)
  have hl : 1/B ≤ ‖(star χ).LFunction (1-s)‖ := by
    rw [norm_inv] at hb'
    apply (div_le_iff₀ hB).mpr
    have hm := mul_le_mul_of_nonneg_left hb' hpos.le
    rwa [mul_inv_cancel₀ hpos.ne'] at hm
  have ht0 : 0 ≤ |t|^(1/2-σ) := Real.rpow_nonneg (abs_nonneg _) _
  constructor
  · apply le_trans _ lo
    have he := mul_le_mul_of_nonneg_left hl (show 0 ≤ K⁻¹*(A*|t|^(1/2-σ)) by positivity)
    convert he using 1 <;> ring
  · apply up.trans
    have he := mul_le_mul_of_nonneg_left hb (show 0 ≤ K*(A*|t|^(1/2-σ)) by positivity)
    convert he using 1 <;> ring

/-- On σ < 0 the admissible height exponents are exactly those at least 1/2−σ. -/
theorem primitiveLFunction_hasVerticalOrder_left_iff (hp : χ.IsPrimitive) (hσ : σ < 0) (ν : ℝ) :
    HasVerticalOrder χ.LFunction σ ν ↔ 1/2-σ ≤ ν := by
  obtain ⟨c,C,hc,_,H⟩ := primitiveLFunction_left_power_bounds hp hσ
  exact hasVerticalOrder_iff_of_power_bounds hc H ν

/-- The exact vertical order of a primitive character to the left of the imaginary axis is 1/2−σ. -/
theorem primitiveLFunction_verticalOrder_left (hp : χ.IsPrimitive) (hσ : σ < 0) :
    verticalOrder χ.LFunction σ = 1/2-σ := by
  obtain ⟨c,C,hc,_,H⟩ := primitiveLFunction_left_power_bounds hp hσ
  exact verticalOrder_eq_of_power_bounds hc (by linarith) H

end AnalyticNumberTheory.DirichletLFunctions
