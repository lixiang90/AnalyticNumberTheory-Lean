import AnalyticNumberTheory.AnalyticTools.EntireFunctions.CanonicalGenus
import Mathlib.Analysis.PSeries

/-! # Computing exponents of convergence from summability thresholds -/

noncomputable section
open Filter
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

variable {a : ℕ → ℂ} {β r : ℝ}

/-- A threshold determines the exponent without deciding convergence at the endpoint. -/
theorem convergenceExponent_eq_of_threshold (hβ : 0 ≤ β)
    (above : ∀ σ : ℝ, β < σ → Summable (fun n => ‖a n‖ ^ (-σ)))
    (below : ∀ σ : ℝ, 0 ≤ σ → σ < β → ¬ Summable (fun n => ‖a n‖ ^ (-σ))) :
    convergenceExponent a = β := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε =>
    convergenceExponent_le (by positivity) (above _ (lt_add_of_pos_right _ hε))) ?_
  exact le_csInf ⟨β+1, by positivity, above _ (lt_add_one β)⟩
    fun σ hσ => le_of_not_gt (fun h => below σ hσ.1 h hσ.2)

/-- For power-law radii, convergence is equivalent to a strict inequality.
The arguments of the complex points do not enter the test. -/
theorem summable_norm_rpow_neg_iff_of_power (hr : 0 < r)
    (ha : ∀ n, ‖a n‖ = ((n+1:ℕ):ℝ) ^ r) (σ : ℝ) :
    Summable (fun n => ‖a n‖ ^ (-σ)) ↔ 1 / r < σ := by
  have he : (fun n => ‖a n‖ ^ (-σ)) = (fun n : ℕ => ((n+1:ℕ):ℝ) ^ (r * -σ)) := by
    funext n
    rw [ha, Real.rpow_mul (by positivity)]
  rw [he, summable_nat_add_iff (f := fun n : ℕ => (n:ℝ) ^ (r * -σ)) 1,
    Real.summable_nat_rpow, div_lt_iff₀ hr, mul_neg, neg_lt_neg_iff, mul_comm r]

/-- A sequence of radii (n+1)^r has exponent of convergence 1/r. -/
theorem convergenceExponent_of_power (hr : 0 < r) (ha : ∀ n, ‖a n‖ = ((n+1:ℕ):ℝ) ^ r) :
    convergenceExponent a = 1 / r :=
  convergenceExponent_eq_of_threshold (by positivity)
    (fun σ h => (summable_norm_rpow_neg_iff_of_power hr ha σ).2 h)
    (fun σ _ h hs => h.not_gt ((summable_norm_rpow_neg_iff_of_power hr ha σ).1 hs))

/-- For geometrically increasing radii every positive exponent works. -/
theorem summable_norm_rpow_neg_of_geometric (hr : 1 < r) (ha : ∀ n, ‖a n‖ = r ^ n)
    {σ : ℝ} (hσ : 0 < σ) : Summable (fun n => ‖a n‖ ^ (-σ)) := by
  have h := zero_lt_one.trans hr
  refine (summable_geometric_of_lt_one (Real.rpow_nonneg h.le (-σ))
    (Real.rpow_lt_one_of_one_lt_of_neg hr (neg_lt_zero.mpr hσ))).congr ?_
  intro n
  rw [ha, ← Real.rpow_natCast_mul h.le, ← Real.rpow_mul_natCast h.le, mul_comm]

/-- Geometric progressions with ratio greater than one have exponent zero. -/
theorem convergenceExponent_of_geometric (hr : 1 < r) (ha : ∀ n, ‖a n‖ = r ^ n) :
    convergenceExponent a = 0 :=
  convergenceExponent_eq_of_threshold le_rfl
    (fun _ h => summable_norm_rpow_neg_of_geometric hr ha h)
    (fun _ h h' => False.elim (h'.not_ge h))

end AnalyticNumberTheory.AnalyticTools.EntireFunctions
