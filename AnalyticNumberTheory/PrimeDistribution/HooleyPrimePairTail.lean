import AnalyticNumberTheory.PrimeDistribution.PrimePairSliceEstimate

/-! # Hooley's estimate for the prime-pair correlation at large moduli -/

noncomputable section

open Finset

namespace AnalyticNumberTheory.PrimeDistribution

/-- Hooley's complementary-divisor formula. Uniformly for
x/(log x)^B ≤ Q ≤ x and Q ≥ 1, the sum of distinct-prime correlations over
Q < q ≤ x equals the triangular reciprocal-totient sum, with a remainder
O_A,B(x²/(log x)^A). The endpoint l = x/Q has weight zero when it is integral. -/
theorem hooley_prime_pair_tail (A : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {x Q : ℝ}, 3 ≤ x → 1 ≤ Q → Q ≤ x → x/(Real.log x)^B ≤ Q →
      |(∑ q ∈ Ioc ⌊Q⌋₊ ⌊x⌋₊, congruentPrimePairSum x q)-
        x^2*∑ l ∈ Icc 1 ⌊x/Q⌋₊, (1-(l : ℝ)*Q/x)^2/(l.totient : ℝ)| ≤ C*x^2/(Real.log x)^A := by
  obtain ⟨K,hK,HK⟩ := primePairSlice_asymptotic hB (A+B)
  refine ⟨2*K,by positivity,?_⟩
  intro x Q hx hQ _ hlow
  let L := Real.log x
  let S := Icc 1 ⌊x/Q⌋₊
  let M (l : ℕ) := (x-(l : ℝ)*Q)^2/(2*(l.totient : ℝ))
  let J (l : ℕ) := primePairSlice x ((l : ℝ)*Q) l
  have hx₀ : 0 < x := by linarith
  have hQ₀ := zero_lt_one.trans_le hQ
  have hL₀ : 0 < L := Real.log_pos (by linarith)
  have hR : x/Q ≤ L^B := (div_le_iff₀ hQ₀).mpr (by
    have h := (div_le_iff₀ (Real.rpow_pos_of_pos hL₀ B)).mp hlow
    linarith only [h])
  have hRx := div_le_self hx₀.le hQ
  have hC : (S.card : ℝ) ≤ L^B := by
    simpa only [S,Nat.card_Icc,Nat.add_sub_cancel_right] using (Nat.floor_le (div_nonneg hx₀.le hQ₀.le)).trans hR
  have hpair (l : ℕ) (hl : l ∈ S) : |J l-M l| ≤ K*x^2/L^(A+B) := by
    obtain ⟨hl₁,hl₂⟩ := mem_Icc.mp hl
    let _ : NeZero l := ⟨by omega⟩
    have h₁ : (1 : ℝ) ≤ l := by exact_mod_cast hl₁
    have hlR := (Nat.cast_le.mpr hl₂).trans (Nat.floor_le (div_nonneg hx₀.le hQ₀.le))
    exact HK hx (hlR.trans hRx) (hlR.trans hR) (one_le_mul_of_one_le_of_one_le h₁ hQ) ((le_div_iff₀ hQ₀).mp hlR)
  have he : x^2*(∑ l ∈ S, (1-(l : ℝ)*Q/x)^2/(l.totient : ℝ))=2*∑ l ∈ S, M l := by
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro l _
    dsimp only [M]
    rw [show (1-(l : ℝ)*Q/x)=(x-l*Q)/x by field_simp]
    rw [div_pow]
    field_simp
  rw [sum_large_modulus_prime_pairs_switch hx₀.le hQ₀,he,←mul_sub,←sum_sub_distrib,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  change 2*|∑ l ∈ S, (J l-M l)| ≤ _
  have hs := (abs_sum_le_sum_abs (fun l => J l-M l) S).trans (sum_le_sum hpair)
  rw [sum_const,nsmul_eq_mul] at hs
  calc
    _ ≤ 2*((L^B)*(K*x^2/L^(A+B))) := mul_le_mul_of_nonneg_left
      (hs.trans (mul_le_mul_of_nonneg_right hC (by positivity))) (by norm_num)
    _ = _ := by
      change 2*(L^B*(K*x^2/L^(A+B)))=2*K*x^2/L^A
      rw [Real.rpow_add hL₀]
      field_simp [(Real.rpow_pos_of_pos hL₀ A).ne',(Real.rpow_pos_of_pos hL₀ B).ne']

end AnalyticNumberTheory.PrimeDistribution
