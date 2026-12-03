import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.GaussianRectangle
import AnalyticNumberTheory.RiemannZeta.ReflectedGrowth
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Localizing horizontal growth to a short vertical segment -/

noncomputable section

open Complex Real Set
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
namespace AnalyticNumberTheory.RiemannZeta

private theorem window_geometry {y H : ℝ} (hH : H ≤ |y| - 2) {v : ℝ}
    (hv : v ∈ Icc (y - H) (y + H)) : 2 ≤ |v| ∧ |v| + 2 ≤ 2 * |y| := by
  have hd : |v - y| ≤ H := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hu := (abs_sub_abs_le_abs_sub v y).trans hd
  have hl := abs_sub_abs_le_abs_sub y v
  rw [abs_sub_comm y v] at hl
  constructor <;> linarith

/-- Throughout 0≤a≤σ≤3/2, the value of ζ(σ+iy) is controlled by a
single value on the line Re(s)=a within sqrt(2 log |y|) of y, uniformly
at all positive and negative heights |y|≥10. -/
theorem exists_zeta_value_in_sqrt_log_window :
    ∃ C : ℝ, 0 < C ∧ ∀ {a σ y : ℝ}, 0 ≤ a → a ≤ σ → σ ≤ 3 / 2 → 10 ≤ |y| →
      ∃ v : ℝ, |v| ≤ Real.sqrt (2 * Real.log |y|) ∧
        ‖riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C * (1 + ‖riemannZeta ((a : ℂ) + ((y + v : ℝ) : ℂ) * I)‖) := by
  obtain ⟨K, hK, HK⟩ := norm_riemannZeta_half_plane_polynomial (l := 0) (by norm_num)
  let A := 4 * K + 2
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A * Real.exp 4, by positivity, fun {a σ y} ha haσ hσ hy => ?_⟩
  let X := |y|
  let H := Real.sqrt (2 * Real.log X)
  have hX : 10 ≤ X := hy
  have hx : 0 < X := by linarith
  have hl : 0 < Real.log X := Real.log_pos (by linarith)
  have hH : 0 < H := Real.sqrt_pos_of_pos (by positivity)
  have hH₂ : H ^ 2 = 2 * Real.log X := Real.sq_sqrt (by positivity)
  have hr : H ≤ |y| - 2 := by
    change H ≤ X - 2
    nlinarith [Real.log_le_sub_one_of_pos hx, mul_nonneg (show 0 ≤ X - 6 by linarith) hx.le]
  have heH : Real.exp (H ^ 2) = X ^ 2 := by rw [hH₂, two_mul, Real.exp_add, Real.exp_log hx, sq]
  have hc : ContinuousOn (fun v : ℝ => ‖riemannZeta ((a : ℂ) + (v : ℂ) * I)‖) (Icc (y - H) (y + H)) := by
    intro v hv
    apply ((differentiableAt_riemannZeta _).continuousAt.comp (f := fun u : ℝ => (a : ℂ) + (u : ℂ) * I) (by fun_prop)).norm.continuousWithinAt
    intro hz
    have h := congrArg Complex.im hz
    have hi := (window_geometry hr hv).1
    simp at h
    rw [h, abs_zero] at hi
    linarith
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith)) hc
  let P := ‖riemannZeta ((a : ℂ) + (u : ℂ) * I)‖
  have hP : 0 ≤ P := norm_nonneg _
  let M := A * (1 + P)
  have hAM : A ≤ M := le_mul_of_one_le_right hA.le (by linarith)
  have hM := hA.trans_le hAM
  have hPM : P ≤ M := by
    have h := le_mul_of_one_le_left (show 0 ≤ 1 + P by linarith) (show 1 ≤ A by dsimp [A]; linarith)
    linarith
  have hf : DifferentiableOn ℂ riemannZeta (Icc a 2 ×ℂ Icc (y - H) (y + H)) := by
    intro z hz
    apply (differentiableAt_riemannZeta _).differentiableWithinAt
    intro he
    have hi := (window_geometry hr hz.2).1
    rw [he, Complex.one_im, abs_zero] at hi
    linarith
  have hV (z : ℂ) (hz : z.re = a ∨ z.re = 2) (hi : z.im ∈ Icc (y - H) (y + H)) : ‖riemannZeta z‖ ≤ M := by
    rcases hz with he | he
    · have hn := hmax hi
      change ‖riemannZeta ((a : ℂ) + (z.im : ℂ) * I)‖ ≤ P at hn
      rw [← he, Complex.re_add_im] at hn
      exact hn.trans hPM
    · have hn := norm_riemannZeta_le_of_one_lt_re (by linarith : 1 < z.re) z.im
      rw [Complex.re_add_im, he] at hn
      norm_num at hn
      exact hn.trans ((show 2 ≤ A by dsimp [A]; linarith).trans hAM)
  have hE (z : ℂ) (hs : z.re ∈ Icc a 2) (hi : z.im = y - H ∨ z.im = y + H) :
      ‖riemannZeta z‖ ≤ M * Real.exp (H ^ 2) := by
    have him : z.im ∈ Icc (y - H) (y + H) := hi.elim (fun h => h ▸ ⟨le_rfl, by linarith⟩) (fun h => h ▸ ⟨by linarith, le_rfl⟩)
    obtain ⟨hlo, hup⟩ := window_geometry hr him
    have h := HK (ha.trans hs.1) hlo
    have he : (|z.im| + 2) ^ (3 / 2 - (0 : ℝ)) ≤ (2 * X) ^ 2 := by
      calc
        _ ≤ (|z.im| + 2) ^ ((2 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = (|z.im| + 2) ^ 2 := Real.rpow_natCast ..
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hup 2
    apply (h.trans (mul_le_mul_of_nonneg_left he hK.le)).trans
    rw [heH, show K * (2 * X) ^ 2 = (4 * K) * X ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right ((show 4 * K ≤ A by dsimp [A]; linarith).trans hAM) (sq_nonneg _)
  have hb := norm_le_on_gaussian_rectangle (f := riemannZeta) (a := a) (b := 2) (x := σ) (y := y)
    (by linarith) ⟨haσ, by linarith⟩ hH hM.le hf hV hE
  refine ⟨u - y, abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
  rw [show y + (u - y) = u by ring]
  have hwidth : (2 - a) ^ 2 ≤ (4 : ℝ) := by nlinarith [mul_nonneg ha (show 0 ≤ 4 - a by linarith)]
  exact hb.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hwidth) hM.le).trans_eq (by dsimp only [M, P]; ring))

/-- The same estimate holds with the classical squared-logarithm window.
A uniform bound on that vertical segment bounds the whole horizontal segment. -/
theorem norm_zeta_le_of_left_log_sq_window :
    ∃ C : ℝ, 0 < C ∧ ∀ {a σ y M : ℝ}, 0 ≤ a → a ≤ σ → σ ≤ 3 / 2 → 10 ≤ |y| →
      (∀ v : ℝ, |v| ≤ (Real.log |y|) ^ 2 → ‖riemannZeta ((a : ℂ) + ((y + v : ℝ) : ℂ) * I)‖ ≤ M) →
      ‖riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C * (1 + M) := by
  obtain ⟨C, hC, H⟩ := exists_zeta_value_in_sqrt_log_window
  refine ⟨C, hC, fun {a σ y M} ha haσ hσ hy hM => ?_⟩
  obtain ⟨v, hv, hz⟩ := H ha haσ hσ hy
  have hexp : Real.exp 2 < 10 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1, mul_pos (by linarith [Real.exp_one_lt_d9] : 0 < 3 - Real.exp 1)
      (by positivity : 0 < 3 + Real.exp 1)]
  have hl : 2 ≤ Real.log |y| := (Real.le_log_iff_exp_le (by linarith)).mpr (hexp.le.trans hy)
  have hs : Real.sqrt (2 * Real.log |y|) ≤ Real.log |y| := (Real.sqrt_le_left (by linarith)).mpr (by
    nlinarith [mul_nonneg (show 0 ≤ Real.log |y| - 2 by linarith) (show 0 ≤ Real.log |y| by linarith)])
  have hw : Real.sqrt (2 * Real.log |y|) ≤ (Real.log |y|) ^ 2 :=
    hs.trans (le_self_pow₀ (by linarith) (by norm_num))
  exact hz.trans (mul_le_mul_of_nonneg_left (add_le_add_right (hM v (hv.trans hw)) 1) hC.le)

end AnalyticNumberTheory.RiemannZeta
