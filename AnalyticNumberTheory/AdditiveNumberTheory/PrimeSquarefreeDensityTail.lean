import AnalyticNumberTheory.AdditiveNumberTheory.PrimeSquarefreeDensity
import AnalyticNumberTheory.DivisorProblems.ReciprocalTotientTailBounds

/-! # Uniform truncation of the prime plus squarefree singular series -/

noncomputable section
open Filter Finset Real
open scoped Topology
open AnalyticNumberTheory.DivisorProblems AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.AdditiveNumberTheory

/-- The signed square-divisor density may be truncated at D with error O(1/D),
with one constant for all target integers m. -/
theorem abs_primeSquarefreeDensity_sub_partial :
    ∃ K > 0, ∀ (m : ℕ) {D : ℕ}, 1 ≤ D →
      |primeSquarefreeDensity m - ∑ d ∈ Icc 1 D, primeSquarefreeCoefficient m d| ≤ K/D := by
  let g (n : ℕ) := (n : ℝ)*reciprocalTotientWeight n
  have hpos (n : ℕ) : 0 ≤ g n := mul_nonneg (Nat.cast_nonneg _) (reciprocalTotientWeight_nonneg _)
  have hsum {X : ℕ} (_ : 1 ≤ X) : (∑ n ∈ Icc 1 X, g n) ≤ reciprocalTotientMass*X*(1+log X)^0 := by
    rw [pow_zero,mul_one]
    apply le_trans _ (sum_div_totient_le_mass X)
    apply sum_le_sum
    intro n _
    simpa only [g,div_eq_mul_inv] using
      (mul_le_mul_of_nonneg_left (reciprocalTotientWeight_le_inv n) (Nat.cast_nonneg n))
  obtain ⟨K,hK,HK⟩ := logarithmic_power_tail 0 2 (by decide) hpos
    (zero_lt_one.trans_le one_le_reciprocalTotientMass) hsum
  refine ⟨K,hK,?_⟩
  intro m D hD
  let a := primeSquarefreeCoefficient m
  let S (N : ℕ) := ∑ n ∈ Icc 1 N, a n
  have hs : Summable a := Summable.of_norm (by simpa only [Real.norm_eq_abs] using summable_abs_primeSquarefreeCoefficient m)
  have H : Tendsto S atTop (𝓝 (primeSquarefreeDensity m)) := by
    have hlim : Tendsto (fun N : ℕ => ∑ n ∈ range (N+1), a n) atTop (𝓝 (primeSquarefreeDensity m)) :=
      hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    apply hlim.congr
    intro N
    rw [show range (N+1)=insert 0 (Icc 1 N) by ext d; simp; omega,sum_insert (by simp)]
    simp [a,primeSquarefreeCoefficient_eq,S]
  apply le_of_tendsto (f := fun N => |S N-S D|) ((H.sub tendsto_const_nhds).abs)
  filter_upwards [eventually_ge_atTop D] with N hN
  have hsplit : S D + (∑ n ∈ Ioc D N, a n) = S N := by
    simpa only [S,← Icc_add_one_left_eq_Ioc,zero_add] using sum_Ioc_consecutive a (Nat.zero_le D) hN
  rw [← hsplit,add_sub_cancel_left]
  apply (abs_sum_le_sum_abs a (Ioc D N)).trans
  apply (sum_le_sum (fun n (_ : n ∈ Ioc D N) => abs_primeSquarefreeCoefficient_le m n)).trans
  have he (n : ℕ) (hn : n ∈ Ioc D N) : reciprocalTotientCoefficient n = g n/(n : ℝ)^2 := by
    have hnp : 0 < (n : ℝ) := Nat.cast_pos.mpr (hD.trans (mem_Ioc.mp hn).1.le)
    dsimp only [g,reciprocalTotientCoefficient]
    field_simp
  rw [sum_congr rfl he]
  exact (HK hD N).trans_eq (by have hp : (0 : ℝ)<D := Nat.cast_pos.mpr hD; rw [pow_zero,mul_one]; field_simp)

end AnalyticNumberTheory.AdditiveNumberTheory
