import AnalyticNumberTheory.DirichletLFunctions.LogarithmicDerivativeBounds
import AnalyticNumberTheory.DirichletLFunctions.SubcriticalCharacterGrowth
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Uniform derivative estimates on the two sides of the line one -/

noncomputable section

open Complex Real

namespace AnalyticNumberTheory.DirichletLFunctions

/-- On the right of one we may take the smaller of the absolute-convergence and logarithmic bounds.
At the boundary the finite logarithmic estimate is supplied by `norm_iteratedDeriv_LFunction_log_region`. -/
theorem norm_iteratedDeriv_LFunction_right_min (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q}, χ ≠ 1 →
      ∀ {s : ℂ}, 1 < s.re → ‖iteratedDeriv k χ.LFunction s‖ ≤ C *
        min (s.re/(s.re-1)^(k+1)) ((Real.log ((q : ℝ)*(|s.im|+2)))^(k+1)) := by
  obtain ⟨B,hB,HB⟩ := norm_iteratedDeriv_LFunction_log_region 0 le_rfl k
  let D := (2:ℝ)^(k+1)*(k.factorial : ℝ)
  refine ⟨max D B,hB.trans_le (le_max_right ..),?_⟩
  intro q _ hq χ hχ s hs
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hY : 1 ≤ (q:ℝ)*(|s.im|+2) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith [abs_nonneg s.im])
  rw [mul_min_of_nonneg _ _ (hD.trans (le_max_left ..))]
  apply le_min
  · apply (norm_iteratedDeriv_LFunction_absolute χ k hs).trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
  · apply (HB hq hχ (by simpa using hs.le)).trans
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg (Real.log_nonneg hY) _)

/-- On 1/2 ≤ Re(s) < 1 the subunit transition retains its cancellation at one, with the
Pólya–Vinogradov length expressed directly in the modulus and height. -/
theorem norm_iteratedDeriv_LFunction_subunit_transition {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hσ : 1/2 ≤ s.re) (hs : s.re < 1) (k : ℕ) :
    let H := Real.sqrt q*Real.log q*(|s.im|+2)
    let Y := (q:ℝ)*(|s.im|+2)
    let u := 1-s.re
    ‖iteratedDeriv k χ.LFunction s‖ ≤ ((2+32*Real.exp 1*(k.factorial:ℝ))*7^k) *
      (H^u+(H^u-1)/u)*(Real.log Y)^k := by
  intro H Y u
  let M := ⌊H⌋₊
  let X := ((M+1 : ℕ) : ℝ)
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1:ℝ) ≤ q := by linarith
  have ht : 2 ≤ |s.im|+2 := by linarith [abs_nonneg s.im]
  obtain ⟨hH,hH2⟩ := polya_length_bounds hq s.im
  change 1 ≤ H at hH
  change H ≤ Y^2 at hH2
  have hX : H ≤ X := by simpa [X,M] using (Nat.lt_floor_add_one H).le
  have hX2 : X ≤ 2*H := by dsimp [X,M]; push_cast; linarith [Nat.floor_le (zero_le_one.trans hH)]
  have hU : 1+‖s‖ ≤ |s.im|+2 := by
    have he := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg (by linarith : 0≤s.re)] at he
    linarith
  have hM := (mul_le_mul_of_nonneg_left hU (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hq1))).trans hX
  have hY : 4 ≤ Y := by
    dsimp [Y]; nlinarith only [mul_le_mul hq2 ht (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg (α := ℝ) q)]
  have hlog : 1 ≤ Real.log Y := by
    have he := Real.log_le_log (by norm_num : (0:ℝ)<4) hY
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at he
    norm_num at he
    linarith [Real.log_two_gt_d9]
  have hX3 : X ≤ Y^3 := hX2.trans (by nlinarith only [hH2,mul_nonneg (show 0≤Y-2 by linarith) (sq_nonneg Y)])
  have hX1 := hH.trans hX
  have hlX := Real.log_le_log (zero_lt_one.trans_le hX1) hX3
  rw [Real.log_pow] at hlX
  have hL : 4+Real.log X ≤ 7*Real.log Y := by norm_num at hlX; linarith
  have hu : 0 < u := sub_pos.mpr hs
  have hu1 : u ≤ 1 := by dsimp [u]; linarith
  have hH0 := zero_le_one.trans hH
  have hP := Real.one_le_rpow hH hu.le
  have hquot := div_nonneg (sub_nonneg.mpr hP) hu.le
  have htwo : (2:ℝ)^u ≤ 1+u := by
    simpa only [one_add_one_eq_two,mul_one] using
      (rpow_one_add_le_one_add_mul_self (s := (1:ℝ)) (by norm_num) hu.le hu1)
  have hpow : X^u ≤ (1+u)*H^u :=
    (Real.rpow_le_rpow (zero_le_one.trans hX1) hX2 hu.le).trans <| by
      rw [Real.mul_rpow (by norm_num) hH0]
      exact mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hH0 _)
  have hp2 : X^u ≤ 2*H^u := hpow.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hH0 _))
  have hdiff : (X^u-1)/u ≤ (H^u-1)/u+H^u := by
    rw [div_le_iff₀ hu,add_mul,div_mul_cancel₀ _ hu.ne']
    linarith only [hpow]
  let D := 16*Real.exp 1*(k.factorial:ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hbr : 1+(X^u-1)/u+D*X^u ≤ (2+2*D)*(H^u+(H^u-1)/u) := by
    nlinarith only [hP,hdiff,mul_le_mul_of_nonneg_left hp2 hD,hquot,mul_nonneg hD hquot]
  have hB := norm_iteratedDeriv_LFunction_balanced_subunit hq hχ hσ hs hM k
  change ‖iteratedDeriv k χ.LFunction s‖ ≤ (4+Real.log X)^k*(1+(X^u-1)/u+D*X^u) at hB
  have hW := pow_le_pow_left₀ (show 0≤4+Real.log X by linarith [Real.log_nonneg hX1]) hL k
  apply hB.trans
  apply (mul_le_mul_of_nonneg_left hbr (by positivity [Real.log_nonneg hX1] : 0≤(4+Real.log X)^k)).trans
  apply (mul_le_mul_of_nonneg_right hW (mul_nonneg (by linarith) (by linarith))).trans_eq
  rw [mul_pow]
  dsimp [D]
  ring

end AnalyticNumberTheory.DirichletLFunctions
