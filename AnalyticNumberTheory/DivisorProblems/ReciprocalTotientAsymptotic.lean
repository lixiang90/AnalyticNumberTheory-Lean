import AnalyticNumberTheory.DivisorProblems.ReciprocalTotientTailBounds
import AnalyticNumberTheory.DirichletSeries.HarmonicConvolutionRemainders

/-! # The error term in the ordinary mean of inverse totients -/

noncomputable section

open Finset Real
open AnalyticNumberTheory.DirichletSeries AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.DivisorProblems

/-- The logarithmic contribution to the constant term is a convergent positive series. -/
theorem summable_reciprocalTotientCoefficient_mul_log :
    Summable fun d : ℕ => reciprocalTotientCoefficient d * log d := by
  apply summable_reciprocalTotientCoefficient_log.of_nonneg_of_le
  · intro d
    apply mul_nonneg (reciprocalTotientCoefficient_nonneg _)
    by_cases h : d = 0
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero h)
  · intro d
    rw [abs_of_nonneg (reciprocalTotientCoefficient_nonneg _)]
    linarith [reciprocalTotientCoefficient_nonneg d]

/-- Euler's constant times the mass, less the positive logarithmic moment. -/
theorem reciprocalTotientConstant_eq_mass_sub_moment :
    reciprocalTotientConstant = reciprocalTotientMass * eulerMascheroniConstant -
      ∑' d : ℕ, reciprocalTotientCoefficient d * log d := by
  unfold reciprocalTotientConstant
  simp_rw [mul_sub]
  rw [(summable_reciprocalTotientCoefficient.mul_right _).tsum_sub
    summable_reciprocalTotientCoefficient_mul_log, tsum_mul_right, reciprocalTotientMass]

/-- The partial sum of inverse totients has remainder O((1+log x)/x),
uniformly at all real cutoffs x ≥ 1. -/
theorem abs_sum_inv_totient_sub_log_constant :
    ∃ K > 0, ∀ {x : ℝ}, 1 ≤ x →
      |(∑ n ∈ Icc 1 ⌊x⌋₊, (n.totient : ℝ)⁻¹) - reciprocalTotientMass * log x -
        reciprocalTotientConstant| ≤ K*(1 + log x)/x := by
  obtain ⟨C, hC, HC⟩ := reciprocalTotientCoefficient_log_tail
  have hA := zero_lt_one.trans_le one_le_reciprocalTotientMass
  refine ⟨reciprocalTotientMass + 2*C, by positivity, ?_⟩
  intro x hx
  let N := ⌊x⌋₊
  let E (d : ℕ) := reciprocalTotientCoefficient d *
    ((harmonic ⌊x/(d : ℝ)⌋₊ : ℝ) - log (x/d) - eulerMascheroniConstant)
  have hx₀ := zero_lt_one.trans_le hx
  have hN : 1 ≤ N := Nat.floor_pos.mpr hx
  have hNp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx₀.le
  have hxN : x ≤ 2*(N : ℝ) := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith only [Nat.lt_floor_add_one x, h1]
  have front : (∑ d ∈ Icc 1 N, |E d|) ≤ reciprocalTotientMass*(1 + log x)/x := by
    calc
      _ ≤ ∑ d ∈ Icc 1 N, (d.totient : ℝ)⁻¹/x := by
        apply sum_le_sum
        intro d hd
        have hp : (0 : ℝ) < d := Nat.cast_pos.mpr (mem_Icc.mp hd).1
        dsimp only [E]
        rw [abs_mul, abs_of_nonneg (reciprocalTotientCoefficient_nonneg _)]
        apply (mul_le_mul_of_nonneg_left (harmonic_floor_remainder (div_pos hx₀ hp))
          (reciprocalTotientCoefficient_nonneg _)).trans
        rw [show reciprocalTotientCoefficient d * (1/(x/d)) = reciprocalTotientWeight d/x by
          dsimp [reciprocalTotientCoefficient]; field_simp]
        exact div_le_div_of_nonneg_right (reciprocalTotientWeight_le_inv _) hx₀.le
      _ ≤ _ := by rw [← sum_div]; exact div_le_div_of_nonneg_right (sum_inv_totient_le_mass_log hx) hx₀.le
  have tail (M : ℕ) : (∑ d ∈ Ioc N M, |E d|) ≤ 2*C*(1 + log x)/x := by
    apply le_trans (sum_le_sum (g := fun d : ℕ => reciprocalTotientCoefficient d * (1 + log d)) ?_)
    · apply (HC hN M).trans
      have hlog := Real.log_le_log hNp hNx
      have hl := Real.log_nonneg hx
      rw [div_le_div_iff₀ hNp hx₀]
      calc
        _ ≤ (C*(1 + log x)) * (2*N) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hlog]) hC.le) hxN hx₀.le (by positivity)
        _ = _ := by ring
    · intro d hd
      have hdx : x < (d : ℝ) := (Nat.floor_lt hx₀.le).1 (mem_Ioc.mp hd).1
      have hp := hx₀.trans hdx
      have hr := (div_lt_one hp).2 hdx
      dsimp only [E]
      rw [abs_mul, abs_of_nonneg (reciprocalTotientCoefficient_nonneg _), Nat.floor_eq_zero.mpr hr,
        harmonic_zero, Rat.cast_zero, Real.log_div hx₀.ne' hp.ne']
      apply mul_le_mul_of_nonneg_left _ (reciprocalTotientCoefficient_nonneg _)
      rw [abs_le]
      have hl := Real.log_le_log hx₀ hdx.le
      constructor <;> linarith [Real.log_nonneg hx, Real.one_half_lt_eulerMascheroniConstant,
        Real.eulerMascheroniConstant_lt_two_thirds]
  let B := (reciprocalTotientMass + 2*C)*(1 + log x)/x
  have bound (M : ℕ) : (∑ d ∈ range M, |E d|) ≤ B := by
    let P := max N M
    have hP : N ≤ P := le_max_left _ _
    have hsub : range M ⊆ insert 0 (Ioc 0 P) := by
      intro d hd
      simp only [mem_range] at hd
      simp only [mem_insert, mem_Ioc]
      have hMP : M ≤ P := le_max_right _ _
      omega
    have he0 : E 0 = 0 := by simp [E, reciprocalTotientCoefficient]
    have hI : Ioc 0 N = Icc 1 N := by ext d; simp; omega
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => abs_nonneg (E d))).trans
    rw [sum_insert (by simp), he0, abs_zero, zero_add, ← sum_Ioc_consecutive (fun d => |E d|) (Nat.zero_le N) hP, hI]
    exact (add_le_add front (tail P)).trans_eq (by dsimp only [B]; ring)
  have hs := summable_of_sum_range_le (fun d => abs_nonneg (E d)) bound
  have hNorm := norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hs :
      Summable fun d => ‖E d‖)
  have hγ := (summable_reciprocalTotientCoefficient.mul_right eulerMascheroniConstant).sub
    summable_reciprocalTotientCoefficient_mul_log
  rw [sum_inv_totient_eq_harmonic_convolution]
  change |(∑' d : ℕ, reciprocalTotientCoefficient d * (harmonic (⌊x⌋₊/d) : ℝ)) -
    (∑' d : ℕ, reciprocalTotientCoefficient d)*log x -
    (∑' d : ℕ, reciprocalTotientCoefficient d*(eulerMascheroniConstant-log d))| ≤ _
  rw [harmonic_convolution_remainder (by simp [reciprocalTotientCoefficient])
    summable_reciprocalTotientCoefficient (by simpa only [mul_sub] using hγ) hx₀]
  exact (by simpa only [Real.norm_eq_abs] using hNorm : |∑' d, E d| ≤ ∑' d, |E d|).trans
    (hs.tsum_le_of_sum_range_le bound)

end AnalyticNumberTheory.DivisorProblems
