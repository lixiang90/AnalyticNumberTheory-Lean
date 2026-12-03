import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Comparing logarithmic modulus windows with the Page range -/

noncomputable section

namespace AnalyticNumberTheory.PrimeDistribution

/-- Above the explicit threshold (8/κ)⁴, every modulus ≤ L^(2-ε)
belongs to the Page range exp(κ sqrt L). -/
theorem logPower_le_page_range {L κ ε : ℝ} (hL : 1 ≤ L) (hκ : 0 < κ)
    (hε : 0 ≤ ε) (hcut : (8/κ)^4 ≤ L) :
    L^(2-ε) ≤ Real.exp (κ*Real.sqrt L) := by
  have hL₀ := zero_lt_one.trans_le hL
  let u := L^(1/4 : ℝ)
  have hu : 0 < u := Real.rpow_pos_of_pos hL₀ _
  have h₀ := Real.rpow_le_rpow (by positivity : 0 ≤ (8/κ)^4) hcut (by norm_num : (0:ℝ) ≤ 1/4)
  have h4 : ((8/κ)^4)^(1/4 : ℝ) = 8/κ := by
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 8/κ)]
    norm_num
  rw [h4] at h₀
  have huκ : 8 ≤ κ*u := by simpa only [mul_comm] using (div_le_iff₀ hκ).mp h₀
  have hus : u*u = Real.sqrt L := by
    dsimp only [u]
    rw [← Real.rpow_add hL₀,Real.sqrt_eq_rpow]
    norm_num
  have hlog : Real.log L ≤ 4*u := (Real.log_le_rpow_div hL₀.le (by norm_num : (0:ℝ)<1/4)).trans_eq (by dsimp [u]; ring)
  rw [Real.rpow_def_of_pos hL₀]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ 2*Real.log L := by nlinarith only [mul_nonneg (Real.log_nonneg hL) hε]
    _ ≤ 8*u := by linarith only [hlog]
    _ ≤ (κ*u)*u := mul_le_mul_of_nonneg_right huκ hu.le
    _ = _ := by rw [mul_assoc,hus]

/-- A positive integer modulus in a positive power of L forces L ≥ 1. -/
theorem one_le_of_logPower_modulus {q : ℕ} [NeZero q] {L A : ℝ} (hL : 0 ≤ L)
    (hA : 0 < A) (hq : (q : ℝ) ≤ L^A) : 1 ≤ L := by
  by_contra! h
  have h₁ : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  exact (Real.rpow_lt_one hL h hA).not_ge (h₁.trans hq)

/-- On L ≥ 1 the entire logarithmic window lies below exp L, so a character
modulus in this range is also below the ambient counting cutoff. -/
theorem logPower_le_exp {L ε : ℝ} (hL : 1 ≤ L) (hε : 0 ≤ ε) : L^(2-ε) ≤ Real.exp L := by
  have h := Real.add_one_le_exp (L/2-1)
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hhalf : L ≤ Real.exp (L/2) := calc
    _ = 2*(L/2-1+1) := by ring
    _ ≤ Real.exp 1*Real.exp (L/2-1) := mul_le_mul he h (by linarith) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1 <;> ring
  calc
    _ ≤ L^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    _ = L^2 := Real.rpow_two L
    _ ≤ (Real.exp (L/2))^2 := pow_le_pow_left₀ (zero_le_one.trans hL) hhalf 2
    _ = _ := by rw [sq,← Real.exp_add]; congr 1 <;> ring

end AnalyticNumberTheory.PrimeDistribution
