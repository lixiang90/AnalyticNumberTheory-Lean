import AnalyticNumberTheory.DirichletSeries.PerronKernelUniform

/-! # The transition of the truncated Perron kernel across a cutoff -/

noncomputable section

open Complex

namespace AnalyticNumberTheory.DirichletSeries

/-- Away from the jump, the Perron error satisfies both a uniform bound and a bound
inversely proportional to the logarithmic distance from the jump. -/
theorem norm_perronKernel_sub_limit_le_min {y c T : ℝ} (hy : 0 < y) (hne : y ≠ 1)
    (hc : 0 < c) (hT : 0 < T) :
    ‖perronKernel y c T - (perronLimit y : ℂ)‖ ≤
      min (3 * y ^ c) (y ^ c / (Real.pi * T * |Real.log y|)) := by
  have hK := norm_perronKernel_le_two_mul_rpow hy hc hT
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp only [perronLimit, ite_eq_right hlt.not_gt, ite_eq_right hne, ofReal_zero, sub_zero]
    exact le_min (by linarith [Real.rpow_pos_of_pos hy c]) (norm_perronKernel_lt_one_le hy hlt hc hT)
  · simp only [perronLimit, ite_eq_left hgt, ofReal_one, abs_of_pos (Real.log_pos hgt)]
    refine le_min ?_ (norm_perronKernel_gt_one_sub_one_le hgt hc hT)
    have hpow := Real.one_le_rpow hgt.le hc.le
    have h := norm_sub_le (perronKernel y c T) (1 : ℂ)
    rw [norm_one] at h
    linarith

/-- On the central band, distance d from the jump gives an error controlled by
the smaller of one and x/(T d), independently of how near x is to an integer. -/
theorem norm_perronKernel_div_sub_limit_le {x y c T d : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hlo : x / 2 ≤ y) (hhi : y ≤ 2 * x) (hd : 0 < d) (hdist : d ≤ |x - y|)
    (hc : 0 < c) (hT : 0 < T) :
    ‖perronKernel (x / y) c T - (perronLimit (x / y) : ℂ)‖ ≤
      (3 * (2 : ℝ) ^ c) * min 1 (x / (T * d)) := by
  have hxy : x ≠ y := fun he => by simpa [he] using hd.trans_le hdist
  have hratio : 0 < x / y := div_pos hx hy
  have hne : x / y ≠ 1 := fun h => hxy ((div_eq_one_iff_eq hy.ne').mp h)
  have h := norm_perronKernel_sub_limit_le_min hratio hne hc hT
  have hpow : (x / y) ^ c ≤ (2 : ℝ) ^ c :=
    Real.rpow_le_rpow hratio.le ((div_le_iff₀ hy).mpr (by linarith)) hc.le
  have hlog : d / (2 * x) ≤ |Real.log (x / y)| :=
    (div_le_div_of_nonneg_right hdist (by positivity)).trans (abs_log_div_ge_of_band hx hy hlo hhi)
  have hden : T * (d / (2 * x)) ≤ Real.pi * T * |Real.log (x / y)| := by
    exact mul_le_mul (by nlinarith [Real.pi_gt_three] : T ≤ Real.pi * T) hlog
      (by positivity) (by positivity)
  rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
  refine le_min ((h.trans (min_le_left _ _)).trans (by gcongr)) ?_
  calc
    _ ≤ (x / y) ^ c / (Real.pi * T * |Real.log (x / y)|) := h.trans (min_le_right _ _)
    _ ≤ (2 : ℝ) ^ c / (T * (d / (2 * x))) :=
      (div_le_div_of_nonneg_right hpow (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    _ = (2 * (2 : ℝ) ^ c) * (x / (T * d)) := by field_simp
    _ ≤ (3 * (2 : ℝ) ^ c) * (x / (T * d)) := by
      gcongr
      norm_num

end AnalyticNumberTheory.DirichletSeries
