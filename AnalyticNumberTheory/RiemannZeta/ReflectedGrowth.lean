import AnalyticNumberTheory.RiemannZeta.RiemannDualGamma
import AnalyticNumberTheory.RiemannZeta.WeylStripInterpolation

/-! # Two-sided reflected growth of zeta at large heights -/

noncomputable section

open Complex Real Set
namespace AnalyticNumberTheory.RiemannZeta

/-- On any fixed vertical strip the norm of the functional-equation
multiplier is comparable to |t|^(1/2-σ), uniformly for |t| ≥ 1. -/
theorem norm_riemannDualGamma_two_sided_on_strip (l u : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {s : ℂ}, s.re ∈ Icc l u → 1 ≤ |s.im| →
      c * |s.im| ^ (1 / 2 - s.re) ≤ ‖riemannDualGamma s‖ ∧
      ‖riemannDualGamma s‖ ≤ C * |s.im| ^ (1 / 2 - s.re) := by
  obtain ⟨C, hC, H⟩ := norm_riemannDualGamma_on_strip l u
  obtain ⟨D, hD, J⟩ := norm_riemannDualGamma_on_strip (1 - u) (1 - l)
  refine ⟨D⁻¹, C, inv_pos.mpr hD, hC, fun {s} hs ht => ⟨?_, H s hs ht⟩⟩
  have ht₀ : 0 < |s.im| := by linarith
  have hv : (1 - s).re ∈ Icc (1 - u) (1 - l) := by
    change 1 - u ≤ 1 - s.re ∧ 1 - s.re ≤ 1 - l
    constructor <;> linarith [hs.1, hs.2]
  have h := J (1 - s) hv (by simpa using ht)
  have hrec := congrArg norm (riemannDualGamma_reciprocal (abs_pos.mp ht₀))
  rw [norm_mul, norm_one] at hrec
  let P := |s.im| ^ (1 / 2 - s.re)
  have hP : 0 < P := Real.rpow_pos_of_pos ht₀ _
  have hcomp : ‖riemannDualGamma (1 - s)‖ ≤ D / P := by
    rw [show 1 / 2 - (1 - s).re = -(1 / 2 - s.re) by simp; ring,
      show |(1 - s).im| = |s.im| by simp, Real.rpow_neg ht₀.le] at h
    simpa only [P, div_eq_mul_inv] using h
  rw [inv_mul_eq_div, div_le_iff₀ hD]
  calc
    P = ‖riemannDualGamma s‖ * (‖riemannDualGamma (1 - s)‖ * P) := by rw [← mul_assoc, hrec, one_mul]
    _ ≤ ‖riemannDualGamma s‖ * D :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hP).mp hcomp) (norm_nonneg _)

/-- On every line σ < 0, |ζ(σ+it)| has exact order |t|^(1/2-σ)
for |t| ≥ 1, with positive constants depending only on σ. -/
theorem norm_riemannZeta_left_vertical_line {σ : ℝ} (hσ : σ < 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {t : ℝ}, 1 ≤ |t| →
      c * |t| ^ (1 / 2 - σ) ≤ ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ∧
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * |t| ^ (1 / 2 - σ) := by
  obtain ⟨c, C, hc, hC, H⟩ := norm_riemannDualGamma_two_sided_on_strip σ σ
  let v := 1 - σ
  have hv : 1 < v := by dsimp [v]; linarith
  have hd : 0 < v - 1 := by linarith
  have hv₀ : 0 < v := by linarith
  refine ⟨c * ((v - 1) / v), C * (v / (v - 1)), by positivity, by positivity, fun {t} ht => ?_⟩
  let s := (σ : ℂ) + (t : ℂ) * I
  have hs : s.re = σ := by simp [s]
  have hi : s.im = t := by simp [s]
  have hs' : 1 - s = (v : ℂ) + ((-t : ℝ) : ℂ) * I := by dsimp [s, v]; push_cast; ring
  have hm := H (s := s) (by simp [hs]) (by rwa [hi])
  rw [hs, hi] at hm
  have he := riemannZeta_dualGamma_functional_equation (s := s) (by rw [hi]; exact abs_pos.mp (by linarith))
  change _ ≤ ‖riemannZeta s‖ ∧ ‖riemannZeta s‖ ≤ _
  rw [he, norm_mul, hs']
  have hlo := norm_riemannZeta_ge_of_one_lt_re hv (-t)
  have hup := norm_riemannZeta_le_of_one_lt_re hv (-t)
  constructor
  · convert mul_le_mul hm.1 hlo (by positivity) (norm_nonneg _) using 1 <;> ring
  · convert mul_le_mul hm.2 hup (norm_nonneg _) (by positivity) using 1 <;> ring

/-- Zeta has polynomial growth uniformly on Re(s) ≥ l at heights |t| ≥ 2.
The exponent is explicit for every left boundary l ≤ 1/2. -/
theorem norm_riemannZeta_half_plane_polynomial {l : ℝ} (hl : l ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : ℂ}, l ≤ s.re → 2 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * (|s.im| + 2) ^ (3 / 2 - l) := by
  obtain ⟨A, hA, HA⟩ := riemannZeta_weyl_right_half_plane (ε := 1 / 2) (by norm_num)
  obtain ⟨B, hB, HB⟩ := norm_riemannDualGamma_on_strip l (1 / 2)
  have right_bound {z : ℂ} (hz : 1 / 2 ≤ z.re) (ht : 2 ≤ |z.im|) : ‖riemannZeta z‖ ≤ A * (|z.im| + 2) := by
    have h := HA hz ht
    rw [Complex.re_add_im] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ hA.le
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ |z.im| + 2)
      (by rcases le_total 0 (1 - z.re) with h | h <;> simp [max_eq_left, max_eq_right, h] <;> linarith :
        max (1 - z.re) 0 / 3 + 1 / 2 ≤ 1)).trans_eq (Real.rpow_one _)
  refine ⟨max A (B * A), hA.trans_le (le_max_left ..), fun {s} hs ht => ?_⟩
  let X := |s.im| + 2
  have hX : 1 ≤ X := by dsimp [X]; linarith
  have hX₀ : 0 < X := by linarith
  have hP := Real.rpow_nonneg hX₀.le (3 / 2 - l)
  rcases le_or_gt (1 / 2) s.re with h | h
  · apply (right_bound h ht).trans
    have hx := Real.rpow_le_rpow_of_exponent_le hX (show (1 : ℝ) ≤ 3 / 2 - l by linarith)
    rw [Real.rpow_one] at hx
    exact mul_le_mul (le_max_left ..) hx hX₀.le (hA.trans_le (le_max_left ..)).le
  · have hi : |(1 - s).im| = |s.im| := by simp
    have hr := right_bound (z := 1 - s) (by simp; linarith) (hi ▸ ht)
    rw [hi] at hr
    have hg := HB s ⟨hs, h.le⟩ (by linarith)
    have hqp : |s.im| ^ (1 / 2 - s.re) ≤ X ^ (1 / 2 - l) :=
      (Real.rpow_le_rpow (abs_nonneg _) (by dsimp [X]; linarith) (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
    rw [riemannZeta_dualGamma_functional_equation (s := s) (abs_pos.mp (by linarith)), norm_mul]
    calc
      _ ≤ (B * X ^ (1 / 2 - l)) * (A * X) := mul_le_mul (hg.trans (mul_le_mul_of_nonneg_left hqp hB.le))
        hr (norm_nonneg _) (by positivity)
      _ = (B * A) * X ^ (3 / 2 - l) := by
        rw [show (3 / 2 - l) = (1 / 2 - l) + 1 by ring, Real.rpow_add hX₀, Real.rpow_one]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) hP

end AnalyticNumberTheory.RiemannZeta
