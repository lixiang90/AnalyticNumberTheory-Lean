import AnalyticNumberTheory.DivisorProblems.LinearTotientProfile
import AnalyticNumberTheory.DivisorProblems.QuadraticTotientProfile
import AnalyticNumberTheory.AnalyticTools.Summation.HarmonicProfileDifference

/-! # Truncating the correction between the two inverse-totient means -/

noncomputable section
open Real Finset
open AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.DivisorProblems

/-- The correction sum relates the exact centered linear and quadratic means. -/
theorem hasSum_totient_harmonicProfileDifference {x : ℝ} (hx : 0 < x) :
    HasSum (fun d : ℕ => reciprocalTotientWeight d*harmonicProfileDifference (x/d))
      (2*(x*(linearReciprocalTotientSum x - reciprocalTotientMass*log x -
          (reciprocalTotientConstant-reciprocalTotientMass))) -
        x*(quadraticReciprocalTotientSum x - reciprocalTotientMass*log x -
          (reciprocalTotientConstant-3*reciprocalTotientMass/2))) := by
  apply (((hasSum_dilated_linearTotientProfile hx).mul_left 2).sub
    (hasSum_dilated_quadraticTotientProfile hx)).congr_fun
  intro d
  unfold harmonicProfileDifference
  ring

/-- Replacing all scales above Y by the endpoint Y changes the entire
weighted correction by at most 4A(1+log x)/Y. -/
theorem totient_profile_clipping_error {x Y : ℝ} (hx : 1 ≤ x) (hY : 1 ≤ Y) :
    Summable (fun d : ℕ => reciprocalTotientWeight d * harmonicProfileDifference (min (x/d) Y)) ∧
    |(∑' d : ℕ, reciprocalTotientWeight d * harmonicProfileDifference (x/d)) -
      ∑' d : ℕ, reciprocalTotientWeight d * harmonicProfileDifference (min (x/d) Y)| ≤
      4*reciprocalTotientMass*(1+log x)/Y := by
  let F := harmonicProfileDifference
  let w := fun d : ℕ => reciprocalTotientWeight d
  let E (d : ℕ) := w d * (F (x/d) - F (min (x/d) Y))
  have hx₀ := zero_lt_one.trans_le hx
  have hY₀ := zero_lt_one.trans_le hY
  have hsup (d : ℕ) (hd : d ∉ Icc 1 ⌊x⌋₊) : E d = 0 := by
    by_cases h : d = 0
    · simp [E, w, h]
    have hl : ⌊x⌋₊ < d := by simp only [mem_Icc, not_and_or, not_le] at hd; omega
    have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hsmall : x/d ≤ Y := ((div_lt_one hd₀).2 ((Nat.floor_lt hx₀.le).1 hl)).le.trans hY
    simp [E, min_eq_left hsmall]
  have he (d : ℕ) : |E d| ≤ w d * (4/Y) := by
    dsimp only [E]
    rw [abs_mul, abs_of_nonneg (reciprocalTotientWeight_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (reciprocalTotientWeight_nonneg _)
    rcases le_total (x/d) Y with h | h
    · rw [min_eq_left h, sub_self, abs_zero]
      positivity
    rw [min_eq_right h]
    apply (abs_sub _ _).trans
    have hp := (abs_harmonicProfileDifference_le (hY₀.trans_le h)).trans
      (div_le_div_of_nonneg_left (by norm_num) hY₀ h)
    change |harmonicProfileDifference (x/d)| + |harmonicProfileDifference Y| ≤ _
    exact (add_le_add hp (abs_harmonicProfileDifference_le hY₀)).trans_eq (by ring)
  have hE := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) hsup
  have hfull := (hasSum_totient_harmonicProfileDifference hx₀).summable.hasSum
  have hcut := (hfull.sub hE).congr_fun (g := fun d : ℕ => w d * F (min (x/d) Y)) (fun d => by
    dsimp only [E, F, w]; ring)
  refine ⟨hcut.summable,?_⟩
  rw [hcut.tsum_eq, sub_sub_cancel]
  calc
    |∑ d ∈ Icc 1 ⌊x⌋₊, E d| ≤ ∑ d ∈ Icc 1 ⌊x⌋₊, |E d| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ d ∈ Icc 1 ⌊x⌋₊, (d.totient : ℝ)⁻¹*(4/Y) := by
      exact sum_le_sum (fun d _ => (he d).trans (mul_le_mul_of_nonneg_right (reciprocalTotientWeight_le_inv d) (by positivity)))
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (sum_inv_totient_le_mass_log hx) (by positivity : 0 ≤ 4/Y)).trans_eq (by ring)

end AnalyticNumberTheory.DivisorProblems
