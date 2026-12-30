import AnalyticNumberTheory.DirichletSeries.CahenAbsolute
import AnalyticNumberTheory.DirichletSeries.AbscissaExamples
import AnalyticNumberTheory.DirichletSeries.AbscissaCriteria

/-! # Sharpness of the density bound for every Dirichlet frequency -/

noncomputable section
open Complex Filter Finset
namespace AnalyticNumberTheory.DirichletSeries.DirichletFrequency

variable {F : DirichletFrequency} {a : ℕ → ℂ}

/-- For unit-modulus coefficients the absolute abscissa is precisely the
upper exponential density of the frequency, even when it is infinite. -/
theorem absoluteAbscissa_eq_exponentDensity_of_norm_one (F : DirichletFrequency)
    (ha : ∀ n, ‖a n‖ = 1) : F.absoluteAbscissa a = F.exponentDensity := by
  have hd : ¬ Summable (fun n => ‖a n‖) := by simp [ha,summable_const_iff]
  rw [F.absoluteAbscissa_eq_exponentialRate_prefix a hd,exponentialRate,exponentDensity]
  have he (n : ℕ) : ((∑ k ∈ range (n+1), ‖a k‖ : ℝ):ℂ) = ((n+1:ℕ):ℂ) := by simp [ha]
  simp only [he,Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _), ↓reduceIte, norm_natCast]

/-- A coefficient sequence of constant modulus one rules out convergence
on or to the left of the imaginary axis, by the term test. -/
theorem ConvergesAt.re_pos_of_norm_one {s : ℂ} (h : F.ConvergesAt a s)
    (ha : ∀ n, ‖a n‖ = 1) : 0 < s.re := by
  by_contra! hs
  obtain ⟨n,hn⟩ := (h.tendsto_term_zero.norm.eventually_lt_const (by simp : ‖(0:ℂ)‖ < 1)).exists
  simp only [norm_mul,ha,one_mul,norm_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,neg_re] at hn
  exact hn.not_ge (Real.one_le_exp (mul_nonneg (neg_nonneg.mpr hs) (F.nonneg n)))

/-- Bounded coefficient sums and unit modulus give the exact open convergence
half-plane, independently of the rate of growth of the frequencies. -/
theorem convergesAt_iff_re_pos_of_bounded_unit (F : DirichletFrequency)
    (ha : ∀ n, ‖a n‖ = 1) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ N, ‖∑ k ∈ range N, a k‖ ≤ C) (s : ℂ) :
    F.ConvergesAt a s ↔ 0 < s.re := by
  refine ⟨fun h => h.re_pos_of_norm_one ha,fun hs =>
    F.convergesAt_of_prefix_bound a le_rfl hC (fun n => ?_) hs⟩
  simpa [partialSum] using hb (n+1)

/-- Alternating signs have ordered convergence exactly for positive real part. -/
theorem alternating_convergesAt_iff (F : DirichletFrequency) (s : ℂ) :
    F.ConvergesAt (fun n => (-1:ℂ)^n) s ↔ 0 < s.re := by
  apply F.convergesAt_iff_re_pos_of_bounded_unit (fun n => by simp) zero_le_one
  intro N
  have he : (∑ k ∈ range N, (-1:ℂ)^k) = ((∑ k ∈ range N, (-1:ℝ)^k):ℝ) := by
    simp only [ofReal_sum,ofReal_pow,ofReal_neg,ofReal_one]
  rw [he,norm_real]
  exact norm_sum_neg_one_pow_le N

/-- For every fixed frequency the same alternating sequence realizes the
full gap allowed by its exponential density. -/
theorem alternating_abscissae (F : DirichletFrequency) :
    F.abscissa (fun n => (-1:ℂ)^n) = 0 ∧
    F.absoluteAbscissa (fun n => (-1:ℂ)^n) = F.exponentDensity := by
  refine ⟨abscissa_eq_iff_threshold.mpr ⟨fun σ hσ => ?_,fun σ hσ hc => ?_⟩,
    F.absoluteAbscissa_eq_exponentDensity_of_norm_one (fun n => by simp)⟩
  · exact (F.alternating_convergesAt_iff σ).mpr (EReal.coe_pos.mp hσ)
  · have ht : σ < 0 := by exact_mod_cast hσ
    exact ht.not_gt ((F.alternating_convergesAt_iff σ).mp hc)

/-- For ordinary Dirichlet series the classical upper bound one is attained. -/
theorem alternating_logarithmic_abscissae :
    logarithmic.abscissa (fun n => (-1:ℂ)^n) = 0 ∧
    logarithmic.absoluteAbscissa (fun n => (-1:ℂ)^n) = 1 := by
  simpa using logarithmic.alternating_abscissae

end AnalyticNumberTheory.DirichletSeries.DirichletFrequency
