import AnalyticNumberTheory.PrimeDistribution.ThetaProgressionVariance
import AnalyticNumberTheory.PrimeDistribution.LargeModulusChebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-! # Single-modulus variance when the modulus exceeds the arithmetic endpoint -/

noncomputable section
open Real Finset

namespace AnalyticNumberTheory.PrimeDistribution

/-- In the sparse range q ≥ x the centered variance has the unconditional
bound O(x log x), uniformly even for q arbitrarily large relative to x. -/
theorem thetaProgressionVariance_sparse :
    ∃ C > 0, ∀ {x : ℝ} {q : ℕ} [NeZero q], 3 ≤ x → x ≤ (q : ℝ) →
      thetaProgressionVariance x q ≤ C*x*log x := by
  obtain ⟨K,hK,HK⟩ := div_totient_le_log_cutoff
  refine ⟨2*log 4+K,by positivity,?_⟩
  intro x q _ hx hxq
  let φ : ℝ := q.totient
  let R := (range q).filter (fun a => a.Coprime q)
  let S := ∑ a ∈ R, thetaAP x q a
  have hx₀ : 0 < x := by linarith
  have hq₀ := hx₀.trans_le hxq
  have hφ : 0 < φ := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have he := exp_one_lt_three.le.trans hx
  have hL := (le_log_iff_exp_le hx₀).2 he
  have hLq := (le_log_iff_exp_le hq₀).2 (he.trans hxq)
  have hmain : x/φ ≤ K*log x := by
    have h := HK (NeZero.pos q) le_rfl hLq
    have hl := log_div_self_antitoneOn (show x ∈ Set.Ici (exp 1) from he)
      (show (q : ℝ) ∈ Set.Ici (exp 1) from he.trans hxq) hxq
    calc
      x/φ = x*(((q : ℝ)/φ)/q) := by field_simp
      _ ≤ x*((K*log q)/q) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h hq₀.le) hx₀.le
      _ = K*x*(log q/q) := by ring
      _ ≤ K*x*(log x/x) := mul_le_mul_of_nonneg_left hl (mul_nonneg hK.le hx₀.le)
      _ = K*log x := by field_simp
  have hclass (a : ℕ) : thetaAP x q a ≤ 2*log x := by
    apply (thetaAP_le_piAP_mul_log x q a).trans
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hL)
    have hp := piAP_le_div_add_one hx₀.le (NeZero.pos q) a
    linarith only [hp,(div_le_one hq₀).2 hxq]
  have hsum : S ≤ log 4*x :=
    (sub_nonneg.mp (theta_sub_sum_reduced_thetaAP x q).1).trans (Chebyshev.theta_le_log4_mul_x hx₀.le)
  have hdiag : thetaProgressionSquareSum x q ≤ 2*log x*S := by
    rw [thetaProgressionSquareSum,show 2*log x*S = ∑ a ∈ R, 2*log x*thetaAP x q a from mul_sum ..]
    apply sum_le_sum
    intro a _
    simpa only [sq] using mul_le_mul_of_nonneg_right (hclass a) (thetaAP_nonneg x q a)
  have hcenter := thetaProgressionVariance_centering x q
  change thetaProgressionVariance x q - (thetaProgressionSquareSum x q - x^2/φ) =
    (2*x/φ)*(x-S) at hcenter
  have hS₀ : 0 ≤ S := sum_nonneg (fun a _ => thetaAP_nonneg x q a)
  have hred : thetaProgressionVariance x q ≤ thetaProgressionSquareSum x q+x*(x/φ) := by
    have hneg := mul_nonneg (div_nonneg hx₀.le hφ.le) hS₀
    simp only [div_eq_mul_inv] at hcenter hneg ⊢
    linarith only [hcenter, hneg]
  apply hred.trans
  have hu := hdiag.trans (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*log x))
  nlinarith only [hu,mul_le_mul_of_nonneg_left hmain hx₀.le]

end AnalyticNumberTheory.PrimeDistribution
