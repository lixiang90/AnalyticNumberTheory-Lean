import AnalyticNumberTheory.PrimeDistribution.ThetaProgressionVariance
import AnalyticNumberTheory.PrimeDistribution.UniformThetaRemainder
import AnalyticNumberTheory.PrimeDistribution.ShortIntervalsAndLinnik

/-! # The centering error in the Barban variance over a modulus interval -/

noncomputable section

open Finset

namespace AnalyticNumberTheory.PrimeDistribution

/-- For any set of positive moduli up to x, the second moment of θ can be
centered at x/φ(q) by subtracting x² times the reciprocal-totient sum, with
a uniform error O_A(x²/(log x)^A). -/
theorem sum_thetaProgressionVariance_centering (A : ℝ) :
    ∃ C > 0, ∀ {x : ℝ}, 3 ≤ x → ∀ S : Finset ℕ, S ⊆ Icc 1 ⌊x⌋₊ →
      |(∑ q ∈ S, thetaProgressionVariance x q)-
        ((∑ q ∈ S, thetaProgressionSquareSum x q)-x^2*∑ q ∈ S, (q.totient : ℝ)⁻¹)| ≤
          C*x^2/(Real.log x)^A := by
  obtain ⟨B,hB,HB⟩ := theta_remainder_add_log_uniform (A+1)
  obtain ⟨K,hK,HK⟩ := sum_inv_totient_le_mul_log
  refine ⟨4*B*K,by positivity,?_⟩
  intro x hx S hS
  let L := Real.log x
  let E := B*x/L^(A+1)
  have hx₀ : 0 < x := by linarith
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hx₀).mpr (Real.exp_one_lt_three.le.trans hx)
  have hL₀ := zero_lt_one.trans_le hL
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have ht : |Chebyshev.theta x-x|+L ≤ E := by
    have h := HB (x:=x) hx (by linarith : 1 ≤ x) le_rfl
    change |Chebyshev.theta x-x|+L+1 ≤ E at h
    linarith only [h]
  have hw : (∑ q ∈ S, (q.totient : ℝ)⁻¹) ≤ 2*K*L := by
    have h := sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => (q.totient : ℝ)⁻¹) hS
      (fun _ _ _ => by positivity)
    have hf := Nat.floor_le hx₀.le
    have hlog : Real.log ((⌊x⌋₊ : ℝ)+2) ≤ 2*L := by
      have he : (⌊x⌋₊ : ℝ)+2 ≤ x^2 := by nlinarith [sq_nonneg (x-2)]
      simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity) he
    exact h.trans ((HK _).trans ((mul_le_mul_of_nonneg_left hlog hK.le).trans_eq (by ring)))
  let D (q : ℕ) := thetaProgressionVariance x q-(thetaProgressionSquareSum x q-x^2/q.totient)
  have hD (q : ℕ) (hq : q ∈ S) : |D q| ≤ (2*x*E)*(q.totient : ℝ)⁻¹ := by
    obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp (hS hq)
    let _ : NeZero q := ⟨by omega⟩
    have hqx : (q : ℝ) ≤ x := (Nat.cast_le.mpr hq₂).trans (Nat.floor_le hx₀.le)
    have hlog : Real.log q ≤ L := Real.log_le_log (Nat.cast_pos.mpr hq₁) hqx
    exact (abs_thetaProgressionVariance_centering hx₀.le q).trans
      ((mul_le_mul_of_nonneg_left ((add_le_add le_rfl hlog).trans ht) (by positivity)).trans_eq (by ring))
  have heq : (∑ q ∈ S, D q) = (∑ q ∈ S, thetaProgressionVariance x q)-
      ((∑ q ∈ S, thetaProgressionSquareSum x q)-x^2*∑ q ∈ S, (q.totient : ℝ)⁻¹) := by
    simp only [D,sum_sub_distrib,div_eq_mul_inv,←mul_sum]
  have he : E*L=B*x/L^A := by
    dsimp only [E]
    rw [Real.rpow_add hL₀,Real.rpow_one]
    field_simp
  rw [←heq]
  calc
    _ ≤ ∑ q ∈ S, |D q| := abs_sum_le_sum_abs _ _
    _ ≤ (2*x*E)*∑ q ∈ S, (q.totient : ℝ)⁻¹ := (sum_le_sum hD).trans_eq (mul_sum ..).symm
    _ ≤ (2*x*E)*(2*K*L) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = 4*B*K*x^2/L^A := by linear_combination (4*x*K)*he

end AnalyticNumberTheory.PrimeDistribution
