import AnalyticNumberTheory.RiemannZeta.HardyGammaAmplitude
import AnalyticNumberTheory.RiemannZeta.HardyOscillation
import AnalyticNumberTheory.RiemannZeta.ZeroCounting

/-! # The vertical phase of the exponentially normalized gamma factor -/

noncomputable section

open Complex Real

namespace AnalyticNumberTheory.RiemannZeta

private theorem phase_from_thetaMain {t : ℝ} (ht : 0 < t) :
    hardyPhase t = π * thetaMain t - π / 8 := by
  rw [hardyPhase, thetaMain, Real.log_div ht.ne' (by positivity),
    Real.log_mul (by positivity : 2 * π ≠ 0) (Real.exp_pos _).ne', Real.log_exp]
  field_simp [Real.pi_ne_zero]

/-- On every positive vertical line the normalized gamma factor has the same
leading phase as Hardy's critical-line factor. The phase error is O(1/t). -/
theorem hardyGammaFactor_vertical_phase {σ : ℝ} (hσ : 0 < σ) :
    ∃ P : ℝ, 0 < P ∧ ∀ {t : ℝ}, 2 ≤ t → ∃ δ : ℝ, |δ| ≤ P / t ∧
      hardyGammaFactor ((σ : ℂ) + (t : ℂ) * I) =
        (‖hardyGammaFactor ((σ : ℂ) + (t : ℂ) * I)‖ : ℝ) *
          Complex.exp (((hardyPhase t + δ : ℝ) : ℂ) * I) := by
  obtain ⟨C, hC, H⟩ := stirlingLogGamma_vertical_strip_im_asymptotic (σ / 2) (by linarith)
  refine ⟨π * C, by positivity, fun {t} ht => ?_⟩
  let s := (σ : ℂ) + (t : ℂ) * I
  let w := ((σ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I
  let L := stirlingLogGamma w
  let B := (1 / π) * L.im - (t / (2 * π)) * Real.log π - (thetaMain t + (σ / 2 - 1 / 2) / 2)
  let v : ℂ := -(π : ℂ) * I / 4 * (s - 1 / 2) + (Real.log π : ℂ) * (-s / 2) + L
  have hw : w ∈ Complex.slitPlane := Or.inl (by dsimp only [w]; simp; linarith)
  have hs : s / 2 = w := by dsimp only [s, w]; push_cast; ring
  have hv : hardyGammaFactor s = Complex.exp v := by
    rw [hardyGammaFactor, hardyExponentialFactor, Complex.Gammaℝ_def,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), hs,
      ← Complex.ofReal_log Real.pi_pos.le, ← exp_stirlingLogGamma hw,
      ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  have him : v.im = hardyPhase t + π * B := by
    rw [phase_from_thetaMain (by linarith)]
    dsimp only [v, B, s]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.sub_im, Complex.sub_re,
      Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, Complex.one_re, Complex.one_im, mul_one,
      mul_zero, zero_mul, sub_zero, add_zero, zero_add, neg_zero, zero_div]
    field_simp [Real.pi_ne_zero]
    ring
  refine ⟨π * B, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos Real.pi_pos]
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left (H t ht) Real.pi_pos.le
  · change hardyGammaFactor s = (‖hardyGammaFactor s‖ : ℝ) * _
    rw [hv, ← him, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

private theorem perturb_phase (θ δ : ℝ) :
    ‖Complex.exp (((θ + δ : ℝ) : ℂ) * I) - Complex.exp ((θ : ℂ) * I)‖ ≤ |δ| := by
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, show ∀ z w : ℂ, z * w - z = z * (w - 1) by intros; ring]
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa only [mul_comm, Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := δ)

/-- Complex Stirling approximation including phase and amplitude, with
relative error O(1/t) on any fixed line σ>0. -/
theorem norm_hardyGammaFactor_sub_main {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 2 ≤ t →
      ‖hardyGammaFactor ((σ : ℂ) + (t : ℂ) * I) -
        ((hardyGammaAmplitude σ * t ^ (σ / 2 - 1 / 2) : ℝ) : ℂ) *
          Complex.exp ((hardyPhase t : ℂ) * I)‖ ≤
        (C / t) * (hardyGammaAmplitude σ * t ^ (σ / 2 - 1 / 2)) := by
  obtain ⟨K, hK, H⟩ := norm_hardyGammaFactor_relative σ σ
  obtain ⟨P, hP, hp⟩ := hardyGammaFactor_vertical_phase hσ
  refine ⟨K + P, by positivity, fun {t} ht => ?_⟩
  let G := hardyGammaFactor ((σ : ℂ) + (t : ℂ) * I)
  let M := hardyGammaAmplitude σ * t ^ (σ / 2 - 1 / 2)
  let E (θ : ℝ) := Complex.exp ((θ : ℂ) * I)
  have hM : 0 ≤ M := mul_nonneg (hardyGammaAmplitude_pos _).le (Real.rpow_nonneg (by linarith) _)
  have hE (θ : ℝ) : ‖E θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  obtain ⟨δ, hd, he⟩ := hp ht
  change G = (‖G‖ : ℝ) * E (hardyPhase t + δ) at he
  have hA : |‖G‖ - M| ≤ K / t * M := H ⟨le_rfl, le_rfl⟩ ht
  change ‖G - (M : ℂ) * E (hardyPhase t)‖ ≤ (K + P) / t * M
  calc
    _ ≤ ‖G - (M : ℂ) * E (hardyPhase t + δ)‖ +
        ‖(M : ℂ) * E (hardyPhase t + δ) - (M : ℂ) * E (hardyPhase t)‖ :=
      norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ K / t * M + M * (P / t) := by
      apply add_le_add
      · nth_rw 1 [he]
        rw [← sub_mul, norm_mul, hE, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hA
      · rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM]
        exact mul_le_mul_of_nonneg_left ((perturb_phase _ _).trans hd) hM
    _ = _ := by ring

end AnalyticNumberTheory.RiemannZeta
