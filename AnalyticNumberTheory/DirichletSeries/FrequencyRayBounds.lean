import AnalyticNumberTheory.AnalyticTools.Summation.DecreasingWeights
import AnalyticNumberTheory.DirichletSeries.FrequencyConvergence

/-! # Exponential decay along horizontal rays starting at a point of ordered convergence -/

noncomputable section
open Complex Filter Set
open scoped Topology

namespace AnalyticNumberTheory.DirichletSeries.DirichletFrequency

variable {F : DirichletFrequency} {a : ℕ → ℂ} {s : ℂ} {δ : ℝ}

/-- Translating a term to the right multiplies it by a real exponential. -/
theorem term_add_real (F : DirichletFrequency) (a : ℕ → ℂ) (s : ℂ) (t : ℝ) (n : ℕ) :
    a n * Complex.exp (-(s+t) * F n) =
      Real.exp (-(F n)*t) • (a n * Complex.exp (-s * F n)) := by
  rw [Complex.real_smul,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,
    mul_left_comm,← Complex.exp_add]
  congr 2
  ring

/-- For coefficients supported at frequencies at least δ, translating to the
right by t reduces any common bound on the initial partial sums by exp(-δt). -/
theorem norm_partialSum_add_real_le (hgap : ∀ n, F n < δ → a n = 0)
    {C : ℝ} {N : ℕ} (h : ∀ k ≤ N, ‖F.partialSum a s k‖ ≤ C)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖F.partialSum a (s+t) N‖ ≤ Real.exp (-δ*t) * C := by
  let w (n : ℕ) := Real.exp (-max δ (F n)*t)
  have hw : Antitone w := fun _ _ hmn => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (max_le_max le_rfl (F.strictMono.monotone hmn))) ht)
  have he : F.partialSum a (s+t) N =
      ∑ n ∈ Finset.range N, w n • (a n * Complex.exp (-s * F n)) := by
    apply Finset.sum_congr rfl
    intro n _
    rcases lt_or_ge (F n) δ with hn|hn
    · simp [hgap n hn]
    · simpa only [w,max_eq_right hn] using F.term_add_real a s t n
  have hC : 0 ≤ C := (norm_nonneg _).trans (h N le_rfl)
  rw [he]
  refine (AnalyticTools.Summation.norm_sum_range_antitone_weight
    (z := fun n => a n * Complex.exp (-s * F n)) hw (fun _ => (Real.exp_pos _).le) h).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _)) ht)) hC

/-- A single constant controls every truncation along the entire horizontal ray,
even when the series at the starting point converges only conditionally. -/
theorem ConvergesAt.exists_ray_bound (hs : F.ConvergesAt a s)
    (hgap : ∀ n, F n < δ → a n = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∀ t : ℝ, 0 ≤ t →
      ‖F.partialSum a (s+t) N‖ ≤ Real.exp (-δ*t) * C := by
  obtain ⟨C,hC⟩ := hs.tendsto.norm.bddAbove_range
  exact ⟨C,(norm_nonneg _).trans (hC ⟨0,rfl⟩),fun N _ ht =>
    norm_partialSum_add_real_le hgap (fun k _ => hC ⟨k,rfl⟩) ht⟩

/-- Exponential decay of the sum itself, with the same constant as for the truncations. -/
theorem ConvergesAt.norm_sum_add_real_le (hs : F.ConvergesAt a s)
    (hgap : ∀ n, F n < δ → a n = 0) {C : ℝ} (h : ∀ N, ‖F.partialSum a s N‖ ≤ C)
    {t : ℝ} (ht : 0 ≤ t) : ‖F.sum a (s+t)‖ ≤ Real.exp (-δ*t) * C := by
  have hc : F.ConvergesAt a (s+t) := by
    rcases ht.eq_or_lt with he|hl
    · simpa [← he] using hs
    · exact hs.of_re_lt (by simpa using hl)
  exact le_of_tendsto hc.tendsto.norm
    (Eventually.of_forall fun N => norm_partialSum_add_real_le hgap (fun k _ => h k) ht)

end AnalyticNumberTheory.DirichletSeries.DirichletFrequency
