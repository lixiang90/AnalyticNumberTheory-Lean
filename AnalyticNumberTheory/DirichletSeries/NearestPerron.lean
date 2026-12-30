import AnalyticNumberTheory.DirichletSeries.PerronBandErrors

/-! # A finite-height shifted Perron formula isolating the nearest coefficient -/

noncomputable section
open Complex Finset
namespace AnalyticNumberTheory.DirichletSeries

variable {a : ℕ → ℂ} {s₀ : ℂ} {x b T A B : ℝ}

/-- An explicit bound with absolute mass B, local bound A and a separate
bound u for the nearest coefficient. Only the third contribution depends on
the distance to the nearest integer. -/
def shiftedPerronErrorBound (s₀ : ℂ) (x b T B A u : ℝ) : ℝ :=
  (13+b)*x^b/T * B + 3 * (2:ℝ)^|s₀.re+b| * x^(-s₀.re) *
    (A * (20*x*min 1 (Real.log x/T)) + u * perronDistanceWeight x T (perronNearest x))

private theorem central_sum_le (hx : 1 ≤ x) (hb : 0 < b) (hT : 0 < T)
    (ha : LSeriesSummable a (s₀+b)) (hA : 0 ≤ A)
    (hbound : ∀ n ∈ Icc 1 ⌊2*x⌋₊, n ≠ perronNearest x → ‖a n‖ ≤ A) :
    ∑ n ∈ Icc 1 ⌊2*x⌋₊, perronBandError a s₀ x b T n ≤
      (12*x^b/T) * (∑' n, ‖LSeries.term a (s₀+b) n‖) +
      3 * (2:ℝ)^|s₀.re+b| * x^(-s₀.re) *
        (A * (20*x*min 1 (Real.log x/T)) +
          ‖a (perronNearest x)‖ * perronDistanceWeight x T (perronNearest x)) := by
  have hx₀ : 0 < x := by linarith
  rw [← sum_erase_add _ _ (perronNearest_mem hx),mul_add _ (A * _),← add_assoc]
  refine add_le_add ?_ (perronBandError_le a s₀ hx₀ hb hT (perronNearest_mem hx))
  rcases lt_or_ge x 2 with h|h
  · have hlog := Real.log_nonneg hx
    exact (sum_perronBandError_small hx h hb hT ha).trans (le_add_of_nonneg_right (by positivity))
  · exact (sum_perronBandError_large s₀ h hb hT hA hbound).trans
      (le_add_of_nonneg_left (by positivity))

/-- Shifted Perron inversion at every cutoff x ≥ 1 and positive height T.
The closest coefficient is used at its actual size. The other indices only
require a local bound up to 2x. At a jump the last coefficient has half weight. -/
theorem shiftedPerron_nearest_le (hx : 1 ≤ x) (hb : 0 < b) (hT : 0 < T)
    (ha : LSeriesSummable a (s₀+b)) (hA : 0 ≤ A)
    (hbound : ∀ n ∈ Icc 1 ⌊2*x⌋₊, n ≠ perronNearest x → ‖a n‖ ≤ A) :
    ‖shiftedPerronIntegral a s₀ x b T - midpointPartialSum (LSeries.term a s₀) x‖ ≤
      shiftedPerronErrorBound s₀ x b T (∑' n, ‖LSeries.term a (s₀+b) n‖)
        A ‖a (perronNearest x)‖ := by
  have hx₀ : 0 < x := by linarith
  rw [shiftedPerronIntegral_eq]
  have h := perron_midpoint_error_le_local_kernel hx₀ hb hT
    ((LSeriesSummable_shift_iff a s₀ b).mpr ha)
  dsimp only at h
  simp_rw [term_shift] at h
  have hfar : x^b/(Real.pi*T*Real.log 2) ≤ x^b/T := by
    apply div_le_div_of_nonneg_left (by positivity) hT
    rw [mul_right_comm]
    exact le_mul_of_one_le_left hT.le (by nlinarith [Real.pi_gt_three,Real.log_two_gt_d9])
  refine h.trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_right hfar
    (tsum_nonneg fun n => norm_nonneg (LSeries.term a (s₀+b) n)))
    (central_sum_le hx hb hT ha hA hbound)) (perron_jump_le_mass hx₀ hb hT ha)).trans_eq ?_)
  unfold shiftedPerronErrorBound
  ring

/-- Replacing the line mass and coefficient sizes by larger bounds can
only increase the explicit Perron error. -/
theorem shiftedPerronErrorBound_mono (s₀ : ℂ) (hx : 1 ≤ x) (hb : 0 < b) (hT : 0 < T)
    {B' A' u u' : ℝ} (hB : B ≤ B') (hA : A ≤ A') (hu : u ≤ u') :
    shiftedPerronErrorBound s₀ x b T B A u ≤ shiftedPerronErrorBound s₀ x b T B' A' u' := by
  have hx₀ : 0 < x := by linarith
  have hlog := Real.log_nonneg hx
  have hw := perronDistanceWeight_nonneg hx₀ hT (perronNearest x)
  unfold shiftedPerronErrorBound
  gcongr

/-- A monotone majorant H need only be evaluated at 2x and at the closest
integer. The line mass may be replaced by any available absolute bound B. -/
theorem shiftedPerron_majorant_le (hx : 1 ≤ x) (hb : 0 < b) (hT : 0 < T)
    (ha : LSeriesSummable a (s₀+b)) (hB : (∑' n, ‖LSeries.term a (s₀+b) n‖) ≤ B)
    {H : ℝ → ℝ} (hH : MonotoneOn H (Set.Ici 1)) (hcoeff : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ H n) :
    ‖shiftedPerronIntegral a s₀ x b T - midpointPartialSum (LSeries.term a s₀) x‖ ≤
      shiftedPerronErrorBound s₀ x b T B (H (2*x)) (H (perronNearest x)) := by
  have hbound (n : ℕ) (hn : n ∈ Icc 1 ⌊2*x⌋₊) : ‖a n‖ ≤ H (2*x) := by
    obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
    exact (hcoeff n hn₁).trans (hH (show 1 ≤ (n:ℝ) by exact_mod_cast hn₁)
      (show 1 ≤ 2*x by linarith) ((Nat.le_floor_iff (by linarith : 0 ≤ 2*x)).mp hn₂))
  have hm := perronNearest_mem hx
  have hA := (norm_nonneg _).trans (hbound _ hm)
  exact (shiftedPerron_nearest_le hx hb hT ha hA (fun n hn _ => hbound n hn)).trans
    (shiftedPerronErrorBound_mono s₀ hx hb hT hB le_rfl (hcoeff _ (mem_Icc.mp hm).1))

end AnalyticNumberTheory.DirichletSeries
