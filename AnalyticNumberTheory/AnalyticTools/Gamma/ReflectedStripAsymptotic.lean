import AnalyticNumberTheory.AnalyticTools.Gamma.Stirling
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-! # Stirling's formula for the reflected real-place gamma ratio

The exponential decay and the common square-root term cancel. Both
parities have the same leading factor (|t|/(2π))^(1/2−σ).
-/

noncomputable section

open Real Complex Set

namespace AnalyticNumberTheory.AnalyticTools.Gamma

private theorem norm_real_place (s : ℂ) :
    ‖Gammaℝ s‖ = Real.pi^(-s.re/2)*‖Complex.Gamma (s/2)‖ := by
  rw [Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  simp

/-- On any fixed vertical strip, the logarithmic relative error in the reflected gamma ratio is O(1/|t|). -/
theorem reflectedGammaReal_log_error (a b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : ℂ}, s.re ∈ Icc a b → 2 ≤ |s.im| → ∀ k : ℕ, k ≤ 1 →
      ∃ r : ℝ, ‖Gammaℝ (1-s+k)‖ / ‖Gammaℝ (s+k)‖ =
        (|s.im|/(2*Real.pi))^(1/2-s.re) * Real.exp r ∧ |r| ≤ C/|s.im| := by
  let lo := min ((1-b)/2) (a/2)
  let hi := max ((2-a)/2) ((b+1)/2)
  let B := stirlingStripErrorConst lo hi
  refine ⟨4*B, mul_pos (by norm_num) (stirlingStripErrorConst_pos ..), ?_⟩
  intro s hs ht k hk
  let x := (1-s.re+(k : ℝ))/2
  let y := (s.re+(k : ℝ))/2
  let v := s.im/2
  have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast hk
  have hk0 := Nat.cast_nonneg (α := ℝ) k
  have hx : x ∈ Icc lo hi := by
    constructor
    · apply (min_le_left ..).trans; dsimp [x]; linarith [hs.2]
    · apply le_trans _ (le_max_left ..); dsimp [x]; linarith [hs.1]
  have hy : y ∈ Icc lo hi := by
    constructor
    · apply (min_le_right ..).trans; dsimp [y]; linarith [hs.1]
    · apply le_trans _ (le_max_right ..); dsimp [y]; linarith [hs.2]
  have hav : |v| = |s.im|/2 := by simp [v, abs_div]
  have hv : 1 ≤ |v| := by rw [hav]; linarith
  have hv' : 0 < |v| := zero_lt_one.trans_le hv
  obtain ⟨r,hr,er⟩ := norm_complex_gamma_strip_log_error_le (t := -v) hx (by simpa using hv)
  obtain ⟨u,hu,eu⟩ := norm_complex_gamma_strip_log_error_le (t := v) hy hv
  rw [abs_neg] at er hr
  have hxz : (1-s+k)/2 = (x : ℂ)+((-v : ℝ) : ℂ)*I := by
    apply Complex.ext <;> simp [x,v,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring
  have hyz : (s+k)/2 = (y : ℂ)+(v : ℂ)*I := by
    apply Complex.ext <;> simp [y,v,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring
  have hK : Real.sqrt (2*Real.pi)*Real.exp (-(Real.pi/2)*|v|) ≠ 0 := by positivity
  have hratio : ‖Complex.Gamma ((1-s+k)/2)‖ / ‖Complex.Gamma ((s+k)/2)‖ =
      |v|^(1/2-s.re)*Real.exp (r-u) := by
    rw [hxz, hyz, hr, hu, mul_div_mul_comm, ← Real.exp_sub, mul_div_mul_left _ _ hK,
      ← Real.rpow_sub hv', show x-1/2-(y-1/2)=1/2-s.re by dsimp [x,y]; ring]
  refine ⟨r-u, ?_, ?_⟩
  · rw [norm_real_place, norm_real_place, mul_div_mul_comm, hratio, ← Real.rpow_sub Real.pi_pos]
    have he : -(1-s+k).re/2- -(s+k).re/2 = -(1/2-s.re) := by simp; ring
    rw [he, Real.rpow_neg Real.pi_pos.le, Real.div_rpow (abs_nonneg _) (by positivity),
      hav, Real.div_rpow (abs_nonneg _) (by norm_num), Real.mul_rpow (by norm_num) Real.pi_pos.le]
    ring
  · apply (abs_sub _ _).trans
    apply (add_le_add er eu).trans_eq
    rw [hav]
    dsimp [B]
    ring

end AnalyticNumberTheory.AnalyticTools.Gamma
