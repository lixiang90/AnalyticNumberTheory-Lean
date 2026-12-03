import AnalyticNumberTheory.PrimeDistribution.CongruentPrimePairs
import AnalyticNumberTheory.PrimeDistribution.PrimeLogSquareMean

/-! # The diagonal term of the Barban second moment -/

noncomputable section

open Finset

namespace AnalyticNumberTheory.PrimeDistribution

/-- Removing the prime divisors of q from the diagonal costs at most (log q)². -/
theorem primeLogSquareSum_sub_coprime (x : ℝ) (q : ℕ) [NeZero q] :
    let D := primeLogSquareSum x-(∑ p ∈ Nat.primesLE ⌊x⌋₊ with p.Coprime q, (Real.log p)^2)
    0 ≤ D ∧ D ≤ (Real.log q)^2 := by
  let P := Nat.primesLE ⌊x⌋₊
  let S := P.filter (fun p => ¬p.Coprime q)
  have h := sum_filter_add_sum_filter_not P (fun p => p.Coprime q) (fun p => (Real.log p)^2)
  have hsub : S ⊆ q.primeFactors := by
    dsimp only [S,P]
    rw [primesLE_filter_not_coprime]
    exact filter_subset ..
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast NeZero.pos q)
  have hu : (∑ p ∈ S, (Real.log p)^2) ≤ (Real.log q)^2 := calc
    _ ≤ ∑ p ∈ q.primeFactors, (Real.log p)^2 := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ p ∈ q.primeFactors, Real.log q*Real.log p := by
      refine sum_le_sum fun p hp => ?_
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hpq := Nat.le_of_dvd (NeZero.pos q) (Nat.dvd_of_mem_primeFactors hp)
      rw [sq]
      exact mul_le_mul_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hp'.pos) (Nat.cast_le.mpr hpq))
        (Real.log_nonneg (by exact_mod_cast hp'.pos))
    _ = Real.log q*∑ p ∈ q.primeFactors, Real.log p := (mul_sum ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left (sum_log_primeFactors_le q) hlog).trans_eq (sq _).symm
  have hl : 0 ≤ ∑ p ∈ S, (Real.log p)^2 := sum_nonneg fun _ _ => sq_nonneg _
  dsimp only [primeLogSquareSum]
  change (∑ p ∈ P with p.Coprime q, (Real.log p)^2)+(∑ p ∈ S, (Real.log p)^2) =
    ∑ p ∈ P, (Real.log p)^2 at h
  constructor <;> linarith only [h,hu,hl]

/-- For any set S of moduli up to x, the uncentered θ moment equals the
off-diagonal correlation plus |S| (x log x − x), with arbitrary logarithmic
saving in the remainder. -/
theorem sum_thetaProgressionSquareSum_diagonal (A : ℝ) :
    ∃ C > 0, ∀ {x : ℝ}, 3 ≤ x → ∀ S : Finset ℕ, S ⊆ Icc 1 ⌊x⌋₊ →
      |(∑ q ∈ S, thetaProgressionSquareSum x q)-
        ((S.card : ℝ)*(x*Real.log x-x)+∑ q ∈ S, congruentPrimePairSum x q)| ≤ C*x^2/(Real.log x)^A := by
  obtain ⟨B,hB,HB⟩ := primeLogSquareSum_asymptotic A
  obtain ⟨K,hK,HK⟩ := theta_remainder_add_log_uniform (A+1)
  refine ⟨B+K,by positivity,?_⟩
  intro x hx S hS
  let L := Real.log x
  let m := x*L-x
  let D (q : ℕ) := thetaProgressionSquareSum x q-(m+congruentPrimePairSum x q)
  have hx₀ : 0 < x := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  have hCard : (S.card : ℝ) ≤ x :=
    (Nat.cast_le.mpr (card_le_card hS)).trans (by simpa only [Nat.card_Icc,Nat.add_sub_cancel_right] using Nat.floor_le hx₀.le)
  have hlog : L^2 ≤ K*x/L^A := by
    have h := HK hx (by linarith : 1 ≤ x) le_rfl
    change |Chebyshev.theta x-x|+L+1 ≤ K*x/L^(A+1) at h
    have h' : L ≤ K*x/L^(A+1) := by linarith only [h,abs_nonneg (Chebyshev.theta x-x)]
    calc
      _ ≤ (K*x/L^(A+1))*L := by simpa only [sq] using mul_le_mul_of_nonneg_right h' hL.le
      _ = _ := by rw [Real.rpow_add hL,Real.rpow_one]; field_simp
  have hD (q : ℕ) (hq : q ∈ S) : |D q| ≤ (B+K)*x/L^A := by
    obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp (hS hq)
    let _ : NeZero q := ⟨by omega⟩
    have hqx := (Nat.cast_le.mpr hq₂).trans (Nat.floor_le hx₀.le)
    have hh := primeLogSquareSum_sub_coprime x q
    let diag := ∑ p ∈ Nat.primesLE ⌊x⌋₊ with p.Coprime q, (Real.log p)^2
    change 0 ≤ primeLogSquareSum x-diag ∧ primeLogSquareSum x-diag ≤ _ at hh
    have hqlog : (Real.log q)^2 ≤ L^2 := pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hq₁))
      (Real.log_le_log (Nat.cast_pos.mpr hq₁) hqx) _
    have he : D q = (primeLogSquareSum x-m)-(primeLogSquareSum x-diag) := by
      dsimp only [D,diag]
      rw [thetaProgressionSquareSum_eq_diagonal_add_pairs x hq₁]
      ring
    rw [he]
    have h := abs_sub (primeLogSquareSum x-m) (primeLogSquareSum x-diag)
    rw [abs_of_nonneg hh.1] at h
    exact h.trans ((add_le_add (HB hx) (hh.2.trans (hqlog.trans hlog))).trans_eq (by dsimp only [L]; ring))
  have he : (∑ q ∈ S, D q) = (∑ q ∈ S, thetaProgressionSquareSum x q)-
      ((S.card : ℝ)*m+∑ q ∈ S, congruentPrimePairSum x q) := by
    simp only [D,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  rw [←he]
  calc
    _ ≤ ∑ q ∈ S, |D q| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ S, (B+K)*x/L^A := sum_le_sum hD
    _ = (S.card : ℝ)*((B+K)*x/L^A) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ x*((B+K)*x/L^A) := mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by dsimp only [L]; ring

end AnalyticNumberTheory.PrimeDistribution
