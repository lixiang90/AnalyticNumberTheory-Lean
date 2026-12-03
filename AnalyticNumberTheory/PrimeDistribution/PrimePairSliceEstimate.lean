import AnalyticNumberTheory.PrimeDistribution.PrimePairSliceWeights

/-! # The triangular main term after switching the prime-pair divisor -/

noncomputable section

open Finset

namespace AnalyticNumberTheory.PrimeDistribution

/-- For a logarithmically small modulus q, the weighted prime pairs with
difference greater than h contribute (x−h)²/(2φ(q)). The error is uniform
for 1 ≤ h ≤ x and saves any fixed power of the logarithm. -/
theorem primePairSlice_asymptotic {A : ℝ} (hA : 0 ≤ A) (R : ℝ) :
    ∃ C > 0, ∀ {x h : ℝ} {q : ℕ} [NeZero q], 3 ≤ x → (q : ℝ) ≤ x →
      (q : ℝ) ≤ (Real.log x)^A → 1 ≤ h → h ≤ x →
        |primePairSlice x h q-(x-h)^2/(2*(q.totient : ℝ))| ≤ C*x^2/(Real.log x)^R := by
  obtain ⟨B,hB,HB⟩ := siegelWalfisz_strictThetaAP_uniform hA R
  obtain ⟨K,hK,HK⟩ := theta_remainder_add_log_uniform R
  obtain ⟨T,hT,HT⟩ := primeLinearWeightSum_asymptotic R
  let C := Real.log 4*B+K+T
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro x h q _ hx hqx hq hh hhx
  let L := Real.log x
  let E := x^2/L^R
  let P := Nat.primesLE ⌊x⌋₊
  let S := P.filter (fun p => p.Coprime q)
  let Y (p : ℕ) := max ((p : ℝ)-h) 0
  let m : ℝ := q.totient
  let F := ∑ p ∈ S, Real.log p*Y p
  let W := primeLinearWeightSum x h
  let M := (x-h)^2/2
  have hx₀ : 0 < x := by linarith
  have hh₀ := zero_le_one.trans hh
  have hL : 0 < L := Real.log_pos (by linarith)
  have hm : 1 ≤ m := by dsimp only [m]; exact_mod_cast (show 1 ≤ q.totient from Nat.totient_pos.mpr (NeZero.pos q))
  have hm₀ := zero_lt_one.trans_le hm
  have hslog : (∑ p ∈ S, Real.log p) ≤ Real.log 4*x := by
    have H := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => Real.log p) (filter_subset (fun p => p.Coprime q) P)
      (fun p hp _ => Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos))
    exact H.trans ((Chebyshev.theta_eq_sum_primesLE x).ge.trans (Chebyshev.theta_le_log4_mul_x hx₀.le))
  have hfirst : |primePairSlice x h q-F/m| ≤ (Real.log 4*B)*E := by
    have hid : primePairSlice x h q-F/m =
        ∑ p ∈ S, Real.log p*(strictThetaAP (Y p) q p-Y p/m) := by
      rw [primePairSlice_eq_strictThetaAP hx₀.le hh₀]
      dsimp only [F]
      rw [sum_div,←sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by dsimp only [Y]; ring
    rw [hid]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ p ∈ S, Real.log p*(B*x/L^R) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpP,hpc⟩ := mem_filter.mp hp
        have hp' := Nat.mem_primesLE.mp hpP
        have hpx := (Nat.cast_le.mpr hp'.1).trans (Nat.floor_le hx₀.le)
        have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp'.2.pos)
        have hyx : Y p ≤ x := max_le (by linarith) hx₀.le
        rw [abs_mul,abs_of_nonneg hlog]
        exact mul_le_mul_of_nonneg_left (HB hx hq hpc (le_max_right ..) hyx) hlog
      _ = (∑ p ∈ S, Real.log p)*(B*x/L^R) := (sum_mul ..).symm
      _ ≤ (Real.log 4*x)*(B*x/L^R) := mul_le_mul_of_nonneg_right hslog (by positivity)
      _ = _ := by dsimp only [E]; ring
  have hremove : |F/m-W/m| ≤ K*E := by
    have hw := primeLinearWeightSum_sub_reduced hx₀.le hh₀ q
    change 0 ≤ W-F ∧ W-F ≤ x*Real.log q at hw
    rw [←sub_div,abs_div,abs_sub_comm F W,abs_of_nonneg hw.1,abs_of_pos hm₀]
    have hlq : Real.log q ≤ L := Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos q)) hqx
    have hcut := HK hx (by linarith : 1 ≤ x) le_rfl
    have hlog : L ≤ K*x/L^R := by linarith only [hcut,abs_nonneg (Chebyshev.theta x-x)]
    exact (div_le_self hw.1 hm).trans (hw.2.trans ((mul_le_mul_of_nonneg_left
      (hlq.trans hlog) hx₀.le).trans_eq (by dsimp only [E]; ring)))
  have hweight : |W/m-M/m| ≤ T*E := by
    rw [←sub_div,abs_div,abs_of_pos hm₀]
    exact (div_le_self (abs_nonneg _) hm).trans ((HT hx hh hhx).trans_eq (by dsimp only [E,L]; ring))
  have hmid := (abs_sub_le (F/m) (W/m) (M/m)).trans (add_le_add hremove hweight)
  have hlast := (abs_sub_le (primePairSlice x h q) (F/m) (M/m)).trans (add_le_add hfirst hmid)
  rw [show (x-h)^2/(2*(q.totient : ℝ))=M/m by dsimp only [M,m]; ring]
  exact hlast.trans_eq (by dsimp only [C,E,L]; ring)

end AnalyticNumberTheory.PrimeDistribution
