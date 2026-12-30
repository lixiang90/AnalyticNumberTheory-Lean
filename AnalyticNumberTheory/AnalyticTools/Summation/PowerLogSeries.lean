import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Series with power and logarithmic weights -/

noncomputable section
open Filter
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- Every fixed real power of the logarithm is eventually bounded by any
positive power of the argument. -/
theorem eventually_log_power_le {r : ℝ} (hr : 0 < r) (q : ℝ) :
    ∀ᶠ n : ℕ in atTop, Real.log (n:ℝ) ^ q ≤ (n:ℝ) ^ r := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop q hr).comp_tendsto
    tendsto_natCast_atTop_atTop).def zero_lt_one] with n hn
  simpa only [Function.comp_apply, one_mul, Real.norm_of_nonneg
    (Real.rpow_nonneg (Real.log_natCast_nonneg _) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hn

private theorem summable_log_weight_at_one {q : ℝ} (hq : 0 ≤ q) :
    Summable (fun n : ℕ => (n:ℝ)⁻¹ * Real.log (n:ℝ) ^ (-q)) ↔ 1 < q := by
  let f (n : ℕ) := (n:ℝ)⁻¹ * Real.log (n:ℝ) ^ (-q)
  have hpos : 0 ≤ᶠ[atTop] f := Eventually.of_forall fun n =>
    mul_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹) (Real.rpow_nonneg (Real.log_natCast_nonneg n) _)
  have hmono : ∀ᶠ n : ℕ in atTop, f (n+1) ≤ f n := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    have h1 : (1:ℝ) < n := by exact_mod_cast hn
    have h2 : (n:ℝ) ≤ ((n+1:ℕ):ℝ) := by simp
    exact mul_le_mul ((inv_le_inv₀ (lt_of_lt_of_le (zero_lt_one.trans h1) h2)
      (zero_lt_one.trans h1)).mpr h2) (Real.rpow_le_rpow_of_nonpos (Real.log_pos h1)
        (Real.log_le_log (zero_lt_one.trans h1) h2) (neg_nonpos.mpr hq))
      (Real.rpow_nonneg (Real.log_natCast_nonneg _) _) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have he : (fun k : ℕ => (2:ℝ)^k * f (2^k)) =
      fun k : ℕ => (k:ℝ) ^ (-q) * Real.log 2 ^ (-q) := by
    funext k
    unfold f
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, Real.log_pow,
      Real.mul_rpow (by positivity) (Real.log_pos one_lt_two).le]
  change Summable f ↔ _
  rw [← summable_condensed_iff_of_eventually_nonneg hpos hmono, he,
    summable_mul_right_iff (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) (-q)).ne',
    Real.summable_nat_rpow, neg_lt_neg_iff]

/-- The logarithmic series test for arbitrary real exponents. Omitting any
finite prefix, in particular the exceptional indices 0 and 1, gives the same result. -/
theorem summable_power_log_iff (p q : ℝ) :
    Summable (fun n : ℕ => (n:ℝ) ^ (-p) * Real.log (n:ℝ) ^ (-q)) ↔
      1 < p ∨ p = 1 ∧ 1 < q := by
  by_cases hp : 1 < p
  · refine iff_of_true ?_ (Or.inl hp)
    obtain ⟨r,h1,hr⟩ := exists_between hp
    apply Summable.of_norm_bounded_eventually
      (Real.summable_nat_rpow.mpr (neg_lt_neg h1))
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_log_power_le (sub_pos.mpr hr) (-q),
      eventually_gt_atTop 0] with n h hn
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg (Real.log_natCast_nonneg _) _))]
    refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (Nat.cast_nonneg n) (-p))).trans_eq ?_
    rw [← Real.rpow_add (by positivity), show -p + (p-r) = -r by ring]
  by_cases hq : 0 ≤ q ∧ p = 1
  · obtain ⟨h,rfl⟩ := hq
    simpa only [Real.rpow_neg_one, lt_self_iff_false, false_or, true_and] using
      summable_log_weight_at_one h
  have hb : ∀ᶠ n : ℕ in atTop, Real.log (n:ℝ) ^ q ≤ (n:ℝ) ^ (1-p) := by
    rcases (not_lt.mp hp).eq_or_lt with he | hl
    · subst p
      have hneg : q ≤ 0 := le_of_not_gt fun h => hq ⟨h.le,rfl⟩
      filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop 1)] with n hn
      rw [sub_self, Real.rpow_zero]
      exact Real.rpow_le_one_of_one_le_of_nonpos hn hneg
    · exact eventually_log_power_le (sub_pos.mpr hl) q
  refine iff_of_false (fun hs => ?_) (fun h => h.elim hp fun h' => hq ⟨zero_le_one.trans h'.2.le,h'.1⟩)
  have hh : Summable (fun n : ℕ => (n:ℝ) ^ (-(1:ℝ))) := by
    apply Summable.of_norm_bounded_eventually hs
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hb, eventually_gt_atTop 1] with n h hn
    have hn' : (1:ℝ) < n := by exact_mod_cast hn
    have hn0 := zero_lt_one.trans hn'
    have hl := Real.log_pos hn'
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hn0.le,
      Real.rpow_neg hn0.le, Real.rpow_neg hl.le, ← mul_inv]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hn0.le p)).trans_eq ?_
    rw [← Real.rpow_add hn0, add_sub_cancel]
  exact (lt_irrefl _ (Real.summable_nat_rpow.mp hh))

end AnalyticNumberTheory.AnalyticTools.Summation
