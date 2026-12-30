import AnalyticNumberTheory.AnalyticTools.EntireFunctions.SequenceExponent
import AnalyticNumberTheory.AnalyticTools.Summation.PowerLogSeries

/-! # Logarithmic corrections at the convergence threshold -/

noncomputable section
open Filter
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

/-- The logarithmic series test for arbitrary real exponents. Omitting any
finite prefix, in particular the exceptional indices 0 and 1, gives the same result. -/
theorem summable_power_log_iff (p q : ℝ) :
    Summable (fun n : ℕ => (n:ℝ) ^ (-p) * Real.log (n:ℝ) ^ (-q)) ↔
      1 < p ∨ p = 1 ∧ 1 < q :=
  AnalyticNumberTheory.AnalyticTools.Summation.summable_power_log_iff p q

variable {a : ℕ → ℂ} {r s : ℝ}

/-- Complete power and logarithm test for a sequence starting at n+2. -/
theorem summable_norm_rpow_neg_iff_of_power_log
    (ha : ∀ n, ‖a n‖ = ((n+2:ℕ):ℝ)^r * Real.log ((n+2:ℕ):ℝ)^s) (σ : ℝ) :
    Summable (fun n => ‖a n‖ ^ (-σ)) ↔ 1 < r*σ ∨ r*σ = 1 ∧ 1 < s*σ := by
  rw [← summable_power_log_iff, ← summable_nat_add_iff
    (f := fun n : ℕ => (n:ℝ) ^ (-(r*σ)) * Real.log (n:ℝ) ^ (-(s*σ))) 2]
  apply summable_congr_atTop
  refine Eventually.of_forall fun n => ?_
  dsimp only
  have h := Real.log_natCast_nonneg (n+2)
  rw [ha, Real.mul_rpow (by positivity) (Real.rpow_nonneg h _),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul h, mul_neg, mul_neg]

/-- Logarithmic factors with any fixed real exponent leave the convergence
exponent of a positive power unchanged. -/
theorem convergenceExponent_of_power_log (hr : 0 < r)
    (ha : ∀ n, ‖a n‖ = ((n+2:ℕ):ℝ)^r * Real.log ((n+2:ℕ):ℝ)^s) :
    convergenceExponent a = 1 / r := by
  apply convergenceExponent_eq_of_threshold (by positivity)
  · intro σ h
    exact (summable_norm_rpow_neg_iff_of_power_log ha σ).mpr
      (.inl (by rw [mul_comm]; exact (div_lt_iff₀ hr).mp h))
  · intro σ _ h hs
    have hl : r*σ < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hr).mp h
    exact hl.not_ge (((summable_norm_rpow_neg_iff_of_power_log ha σ).mp hs).elim
      le_of_lt (fun h' => h'.1.ge))

/-- No positive inverse power of a purely logarithmic sequence is summable.
This describes infinite convergence exponent without taking a real infimum
over an empty set. -/
theorem not_hasFiniteConvergenceExponent_of_log
    (ha : ∀ n, ‖a n‖ = Real.log ((n+2:ℕ):ℝ)^s) : ¬ HasFiniteConvergenceExponent a := by
  rintro ⟨σ,_,hs⟩
  have h := (summable_norm_rpow_neg_iff_of_power_log (a := a) (r := 0) (s := s)
    (fun n => by simp [ha]) σ).mp hs
  norm_num at h

/-- For radii (n+2) log^s(n+2), the least genus is zero exactly when s exceeds one. -/
theorem canonicalGenus_eq_zero_iff_of_log_weight
    (ha : ∀ n, ‖a n‖ = ((n+2:ℕ):ℝ) * Real.log ((n+2:ℕ):ℝ)^s) :
    canonicalGenus a = 0 ↔ 1 < s := by
  have ht := summable_norm_rpow_neg_iff_of_power_log (a := a) (r := 1) (s := s)
    (fun n => by rw [ha,Real.rpow_one])
  have hf : HasFiniteConvergenceExponent a := ⟨2, zero_lt_two, (ht _).mpr (.inl (by norm_num))⟩
  have hn : ∀ n, a n ≠ 0 := by
    intro n
    apply norm_pos_iff.mp
    rw [ha]
    have h : 1 < ((n+2:ℕ):ℝ) := by exact_mod_cast (show 1 < n+2 by omega)
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (Real.log_pos h) _)
  rw [← Nat.le_zero, canonicalGenus_le_iff hn hf, ht]
  norm_num

end AnalyticNumberTheory.AnalyticTools.EntireFunctions
