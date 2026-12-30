import AnalyticNumberTheory.DirichletSeries.PerronNearest
import AnalyticNumberTheory.DirichletSeries.PerronKernelTransition
import AnalyticNumberTheory.DirichletSeries.ShiftedPerron

/-! # Weights and near-cutoff errors for shifted Perron inversion -/

noncomputable section
open Complex
namespace AnalyticNumberTheory.DirichletSeries

variable {a : ℕ → ℂ} {s₀ : ℂ} {x b T : ℝ} {n : ℕ}

/-- On the central band the exact factor (x/n)^b can be kept outside
the capped distance estimate, even when the cutoff nearly hits an integer. -/
theorem norm_perronKernel_sub_limit_le_weight (hx : 0 < x) (hn : 0 < n)
    (hlo : x/2 ≤ n) (hhi : (n:ℝ) ≤ 2*x) (hne : (n:ℝ) ≠ x) (hb : 0 < b) (hT : 0 < T) :
    ‖perronKernel (x/n) b T - (perronLimit (x/n) : ℂ)‖ ≤
      3 * (x/n)^b * perronDistanceWeight x T n := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hy := div_pos hx hn₀
  have hy' : x/n ≠ 1 := fun h => hne ((div_eq_one_iff_eq hn₀.ne').mp h).symm
  have h := norm_perronKernel_sub_limit_le_min hy hy' hb hT
  have hd := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hden : T*(|x-n|/(2*x)) ≤ Real.pi*T*|Real.log (x/n)| :=
    mul_le_mul (by nlinarith [Real.pi_gt_three] : T ≤ Real.pi*T)
      (abs_log_div_ge_of_band hx hn₀ hlo hhi) (by positivity) (by positivity)
  rw [perronDistanceWeight,mul_min_of_nonneg _ _ (by positivity),mul_one]
  refine le_min (h.trans (min_le_left _ _)) ?_
  calc
    _ ≤ (x/n)^b / (Real.pi*T*|Real.log (x/n)|) := h.trans (min_le_right _ _)
    _ ≤ (x/n)^b / (T*(|x-n|/(2*x))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = 2 * (x/n)^b * (x/(T*|x-n|)) := by field_simp
    _ ≤ _ := by gcongr; norm_num

/-- Combining the shift and kernel weights leaves only the absolute
coefficient at the integration line. -/
theorem norm_term_mul_perron_rpow (a : ℕ → ℂ) (s₀ : ℂ) (b : ℝ)
    (hx : 0 < x) (hn : 0 < n) :
    ‖LSeries.term a s₀ n‖ * (x/n)^b = x^b * ‖LSeries.term a (s₀+b) n‖ := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  rw [LSeries.norm_term_eq,LSeries.norm_term_eq,ite_eq_right hn.ne',ite_eq_right hn.ne',
    add_re,ofReal_re,Real.rpow_add hn₀,Real.div_rpow hx.le hn₀.le]
  ring

/-- A power of the central ratio costs at most 2^|σ| for either sign of σ. -/
theorem perron_ratio_rpow_le {y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hlo : x/2 ≤ y) (hhi : y ≤ 2*x) (σ : ℝ) : (x/y)^σ ≤ (2:ℝ)^|σ| := by
  rcases le_total 0 σ with h|h
  · rw [abs_of_nonneg h]
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hy).mpr (by linarith)) h
  · rw [abs_of_nonpos h,show (x/y)^σ = (y/x)^(-σ) by
      rw [Real.rpow_neg_eq_inv_rpow,inv_div]]
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hx).mpr hhi) (by linarith)

/-- The central weight is controlled by the real part of the shifted
line, with no dependence on the imaginary part of the shift. -/
theorem norm_term_perron_band_le (a : ℕ → ℂ) (s₀ : ℂ) (b : ℝ)
    (hx : 0 < x) (hn : 0 < n) (hlo : x/2 ≤ n) (hhi : (n:ℝ) ≤ 2*x) :
    x^b * ‖LSeries.term a (s₀+b) n‖ ≤
      (2:ℝ)^|s₀.re+b| * x^(-s₀.re) * ‖a n‖ := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  calc
    _ = (x/n)^(s₀.re+b) * x^(-s₀.re) * ‖a n‖ := by
      rw [LSeries.norm_term_eq,ite_eq_right hn.ne',add_re,ofReal_re,
        Real.div_rpow hx.le hn₀.le,Real.rpow_add hx,Real.rpow_neg hx.le]
      have h := (Real.rpow_pos_of_pos hx s₀.re).ne'
      field_simp
    _ ≤ _ := by gcongr; exact perron_ratio_rpow_le hx hn₀ hlo hhi _

/-- Bound for one off-jump term with the actual coefficient retained. -/
theorem perron_central_error_le (a : ℕ → ℂ) (s₀ : ℂ) (hx : 0 < x) (hn : 0 < n)
    (hlo : x/2 ≤ n) (hhi : (n:ℝ) ≤ 2*x) (hne : (n:ℝ) ≠ x) (hb : 0 < b) (hT : 0 < T) :
    ‖LSeries.term a s₀ n‖ * ‖perronKernel (x/n) b T - (perronLimit (x/n) : ℂ)‖ ≤
      3 * (2:ℝ)^|s₀.re+b| * x^(-s₀.re) * (‖a n‖ * perronDistanceWeight x T n) := by
  refine (mul_le_mul_of_nonneg_left
    (norm_perronKernel_sub_limit_le_weight hx hn hlo hhi hne hb hT) (norm_nonneg _)).trans ?_
  have he := norm_term_mul_perron_rpow a s₀ b hx hn
  have hu := norm_term_perron_band_le a s₀ b hx hn hlo hhi
  have hw := perronDistanceWeight_nonneg hx hT n
  calc
    _ = 3 * (x^b * ‖LSeries.term a (s₀+b) n‖) * perronDistanceWeight x T n := by rw [← he]; ring
    _ ≤ 3 * ((2:ℝ)^|s₀.re+b| * x^(-s₀.re) * ‖a n‖) * perronDistanceWeight x T n := by gcongr
    _ = _ := by ring

end AnalyticNumberTheory.DirichletSeries
