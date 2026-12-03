import AnalyticNumberTheory.PrimeDistribution.ThetaVarianceCentering
import AnalyticNumberTheory.PrimeDistribution.ThetaVarianceDiagonal

/-! # Hooley's reduction of the interval variance to pairs of distinct primes -/

noncomputable section

open Finset

namespace AnalyticNumberTheory.PrimeDistribution

/-- On any real modulus interval (U,V] up to x, the centered second moment is
the uncentered moment minus x² times the reciprocal-totient sum. In the
uncentered moment the diagonal is (V−U)(x log x−x) and the remaining term
counts distinct congruent primes. Both errors save every power of log x. -/
theorem barban_theta_interval_decomposition (A : ℝ) :
    ∃ C > 0, ∀ {x U V : ℝ}, 3 ≤ x → 0 ≤ U → U ≤ V → V ≤ x →
      let S := Ioc ⌊U⌋₊ ⌊V⌋₊
      let H := ∑ q ∈ S, thetaProgressionSquareSum x q
      let E := C*x^2/(Real.log x)^A
      |(∑ q ∈ S, thetaProgressionVariance x q)-(H-x^2*∑ q ∈ S, (q.totient : ℝ)⁻¹)| ≤ E ∧
      |H-((V-U)*(x*Real.log x-x)+∑ q ∈ S, congruentPrimePairSum x q)| ≤ E := by
  obtain ⟨B,hB,HB⟩ := sum_thetaProgressionVariance_centering A
  obtain ⟨D,hD,HD⟩ := sum_thetaProgressionSquareSum_diagonal A
  obtain ⟨K,hK,HK⟩ := theta_remainder_add_log_uniform A
  let C := max B (D+K)
  refine ⟨C,hB.trans_le (le_max_left ..),?_⟩
  intro x U V hx hU hUV hVx S H E
  let L := Real.log x
  let M := x*L-x
  let J := ∑ q ∈ S, congruentPrimePairSum x q
  have hx₀ : 0 < x := by linarith
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hx₀).mpr (Real.exp_one_lt_three.le.trans hx)
  have hL₀ := zero_lt_one.trans_le hL
  have hS : S ⊆ Icc 1 ⌊x⌋₊ := fun q hq =>
    mem_Icc.mpr ⟨by have h := (mem_Ioc.mp hq).1; omega,(mem_Ioc.mp hq).2.trans (Nat.floor_mono hVx)⟩
  have relax {t : ℝ} (ht : t ≤ C) : t*x^2/L^A ≤ E :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht (sq_nonneg _)) (Real.rpow_pos_of_pos hL₀ _).le
  refine ⟨(HB hx S hS).trans (relax (le_max_left ..)),?_⟩
  have hC : |(S.card : ℝ)-(V-U)| ≤ 1 := by
    dsimp only [S]
    rw [Nat.card_Ioc,Nat.cast_sub (Nat.floor_mono hUV),abs_le]
    constructor <;> linarith only [Nat.floor_le hU,Nat.floor_le (hU.trans hUV),Nat.lt_floor_add_one U,Nat.lt_floor_add_one V]
  have hM₀ : 0 ≤ M := by dsimp [M]; nlinarith only [mul_le_mul_of_nonneg_left hL hx₀.le]
  have hM : M ≤ K*x^2/L^A := by
    have h := HK hx (by linarith : 1 ≤ x) le_rfl
    have hl : L ≤ K*x/L^A := by linarith only [h,abs_nonneg (Chebyshev.theta x-x)]
    calc
      _ ≤ x*L := sub_le_self _ hx₀.le
      _ ≤ x*(K*x/L^A) := mul_le_mul_of_nonneg_left hl hx₀.le
      _ = _ := by ring
  have hdiff : |((S.card : ℝ)*M+J)-((V-U)*M+J)| ≤ K*x^2/L^A := by
    rw [add_sub_add_right_eq_sub,←sub_mul,abs_mul,abs_of_nonneg hM₀]
    exact (mul_le_of_le_one_left hM₀ hC).trans hM
  change |H-((V-U)*M+J)| ≤ E
  exact (abs_sub_le H ((S.card : ℝ)*M+J) ((V-U)*M+J)).trans
    (((add_le_add (HD hx S hS) hdiff).trans_eq (by dsimp only [L]; ring :
      D*x^2/(Real.log x)^A+K*x^2/L^A=(D+K)*x^2/L^A)).trans (relax (le_max_right ..)))

end AnalyticNumberTheory.PrimeDistribution
