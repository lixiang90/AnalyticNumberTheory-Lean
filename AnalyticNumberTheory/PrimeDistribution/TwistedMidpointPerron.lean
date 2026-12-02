import AnalyticNumberTheory.PrimeDistribution.ArithmeticProgressions
import AnalyticNumberTheory.DirichletSeries.SharpPerron

/-! # Symmetric Perron inversion for the twisted Chebyshev sum -/

noncomputable section

open Complex Filter Finset MeasureTheory
open scoped Topology ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.DirichletSeries

namespace AnalyticNumberTheory.PrimeDistribution

/-- The twisted Chebyshev sum with half the mass at an integral endpoint. -/
def midpointPsiChar {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  midpointPartialSum (fun n : ℕ => χ n * (Λ n : ℂ)) x

/-- Away from prime powers the symmetric and inclusive twisted sums agree. -/
theorem midpointPsiChar_eq_psiChar_of_not_primePower {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : ∀ n : ℕ, IsPrimePow n → (n : ℝ) ≠ x) : midpointPsiChar x χ = psiChar x χ := by
  classical
  unfold midpointPsiChar midpointPartialSum psiChar
  apply sum_congr rfl
  intro n _
  by_cases hn : IsPrimePow n
  · simp [hx n hn]
  · simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]

/-- At an integer the half-weight correction is exactly half the twisted von Mangoldt value. -/
theorem midpointPsiChar_nat {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) :
    midpointPsiChar (N : ℝ) χ = psiChar N χ - χ N * (Λ N : ℂ) / 2 := by
  classical
  cases N with
  | zero => simp [midpointPsiChar, midpointPartialSum, psiChar]
  | succ N =>
    let f : ℕ → ℂ := fun n => χ n * (Λ n : ℂ)
    change (∑ n ∈ Icc 1 ⌊((N+1 : ℕ) : ℝ)⌋₊, if (n : ℝ) = ((N+1 : ℕ) : ℝ) then
      (1/2 : ℂ) * f n else f n) =
        (∑ n ∈ Icc 1 ⌊((N+1 : ℕ) : ℝ)⌋₊, f n) - f (N+1)/2
    simp only [Nat.floor_natCast, Nat.cast_inj]
    have hmem : N+1 ∈ Icc 1 (N+1) := mem_Icc.mpr ⟨by omega, le_rfl⟩
    rw [← sum_erase_add _ _ hmem, ← sum_erase_add (Icc 1 (N+1)) f hmem]
    have he : (∑ n ∈ (Icc 1 (N+1)).erase (N+1), if n = N+1 then (1/2 : ℂ)*f n else f n) =
        ∑ n ∈ (Icc 1 (N+1)).erase (N+1), f n :=
      sum_congr rfl fun n hn => ite_eq_right (ne_of_mem_erase hn)
    simp only [he, eq_self, ite_true]
    ring

/-- The sharp Perron integrand for the logarithmic derivative of a character L-function. -/
def characterPerronIntegrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) (s : ℂ) : ℂ :=
  -logDeriv χ.LFunction s * (x : ℂ)^s / s

/-- The normalized finite right-line integral is the Dirichlet-series Perron integral. -/
theorem characterPerron_right_line_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (x T : ℝ) {c : ℝ} (hc : 1 < c) :
    (1/(2*Real.pi : ℂ)) * (∫ t : ℝ in (-T)..T, characterPerronIntegrand χ x ((c : ℂ)+t*I)) =
      dirichletContourIntegral (fun n : ℕ => χ n * (Λ n : ℂ)) x c T := by
  unfold dirichletContourIntegral
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [characterPerronIntegrand, LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction χ
    (by simpa : 1 < ((c : ℂ)+t*I).re), logDeriv_apply, neg_div]

/-- At a fixed positive cutoff the difference from the midpoint sum is bounded by a constant
times the reciprocal of the height, including at a prime-power endpoint. -/
theorem norm_characterPerron_sub_midpointPsiChar_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x c : ℝ} (hx : 0 < x) (hc : 1 < c) :
    ∃ C : ℝ, ∀ T : ℝ, 0 < T →
      ‖(1/(2*Real.pi : ℂ)) * (∫ t : ℝ in (-T)..T, characterPerronIntegrand χ x ((c : ℂ)+t*I)) -
        midpointPsiChar x χ‖ ≤ C/T := by
  simpa only [characterPerron_right_line_eq χ _ _ hc, midpointPsiChar] using
    norm_dirichletContourIntegral_sub_midpointPartialSum_le hx (zero_lt_one.trans hc)
      (LSeriesSummable_twist_vonMangoldt χ hc)

/-- Symmetric truncation in height recovers the twisted midpoint sum at every positive cutoff. -/
theorem tendsto_characterPerron_midpoint {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x c : ℝ} (hx : 0 < x) (hc : 1 < c) :
    Tendsto (fun T : ℝ => (1/(2*Real.pi : ℂ)) *
      ∫ t : ℝ in (-T)..T, characterPerronIntegrand χ x ((c : ℂ)+t*I)) atTop (𝓝 (midpointPsiChar x χ)) := by
  simpa only [characterPerron_right_line_eq χ _ _ hc, midpointPsiChar] using
    tendsto_dirichletContourIntegral_midpointPartialSum hx (zero_lt_one.trans hc)
      (LSeriesSummable_twist_vonMangoldt χ hc)

end AnalyticNumberTheory.PrimeDistribution
