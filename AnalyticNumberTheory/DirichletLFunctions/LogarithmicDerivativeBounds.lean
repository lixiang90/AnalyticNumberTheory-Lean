import AnalyticNumberTheory.DirichletLFunctions.LogarithmicDerivativeNeighborhood

/-! # The full logarithmic neighborhood for all Dirichlet L-derivatives -/

noncomputable section

open Finset Complex Real
open scoped Classical

namespace AnalyticNumberTheory.DirichletLFunctions

/-- On a bounded disk, finitely many moduli give a uniform bound for every fixed derivative of nonprincipal characters. -/
theorem bounded_level_derivative_on_disk (Q k : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : ℕ} [NeZero q], q ≤ Q → ∀ {χ : DirichletCharacter ℂ q}, χ ≠ 1 →
      ∀ {s : ℂ}, ‖s‖ ≤ R → ‖iteratedDeriv k χ.LFunction s‖ ≤ C := by
  induction Q with
  | zero =>
    exact ⟨0,le_rfl,fun {q} _ hq => ((NeZero.ne q) (Nat.eq_zero_of_le_zero hq)).elim⟩
  | succ Q ih =>
    obtain ⟨B,hB,HB⟩ := ih
    have he (χ : DirichletCharacter ℂ (Q+1)) : ∃ C : ℝ, 0 ≤ C ∧ (χ ≠ 1 →
        ∀ {s : ℂ}, ‖s‖ ≤ R → ‖iteratedDeriv k χ.LFunction s‖ ≤ C) := by
      by_cases h : χ = 1
      · exact ⟨0,le_rfl,fun hn => (hn h).elim⟩
      have hc : Continuous (iteratedDeriv k χ.LFunction) :=
        ((differentiable_LFunction_of_ne_one h).contDiff (n := k)).continuous_iteratedDeriv' k
      obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hc.continuousOn
      exact ⟨max D 0,le_max_right ..,fun _ s hs =>
        (hD s (by simpa [Metric.mem_closedBall,dist_zero_right] using hs)).trans (le_max_left ..)⟩
    choose C hC HC using he
    refine ⟨B+∑ χ, C χ, add_nonneg hB (sum_nonneg fun χ _ => hC χ), ?_⟩
    intro q _ hq χ hχ s hs
    rcases hq.lt_or_eq with hlt | rfl
    · exact (HB (by omega) hχ hs).trans (le_add_of_nonneg_right (sum_nonneg fun χ _ => hC χ))
    · exact (HC χ hχ hs).trans ((single_le_sum (fun j _ => hC j) (mem_univ χ)).trans
        (le_add_of_nonneg_left hB))

/-- For every A ≥ 0, the kth derivative is O_{A,k}(log(q(|t|+2))^(k+1)) on the full region σ ≥ 1−A/log(q(|t|+2)). -/
theorem norm_iteratedDeriv_LFunction_log_region (A : ℝ) (hA : 0 ≤ A) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q}, χ ≠ 1 →
      ∀ {s : ℂ}, 1-A/Real.log ((q : ℝ)*(|s.im|+2)) ≤ s.re →
        ‖iteratedDeriv k χ.LFunction s‖ ≤ C*(Real.log ((q : ℝ)*(|s.im|+2)))^(k+1) := by
  let W := Real.exp (2*A)
  obtain ⟨D,hD,HD⟩ := bounded_level_derivative_on_disk ⌈W⌉₊ k (A+1+W)
  let B := (1+16*Real.exp 1*(k.factorial : ℝ))*Real.exp (3*A)
  let U := (2 : ℝ)^(k+2)*(k.factorial : ℝ)
  let C := 1+max (max D U) (B*8^(k+1))
  have hCD : D ≤ C := by dsimp [C]; linarith [le_max_left D U, le_max_left (max D U) (B*8^(k+1))]
  have hCU : U ≤ C := by dsimp [C]; linarith [le_max_right D U, le_max_left (max D U) (B*8^(k+1))]
  have hCB : B*8^(k+1) ≤ C := by dsimp [C]; linarith [le_max_right (max D U) (B*8^(k+1))]
  have hC : 0 < C := by dsimp [C]; linarith [le_max_left D U, le_max_left (max D U) (B*8^(k+1))]
  refine ⟨C, hC, ?_⟩
  intro q _ hq χ hχ s hs
  let Y := (q : ℝ)*(|s.im|+2)
  change 1-A/Real.log Y ≤ s.re at hs
  change ‖iteratedDeriv k χ.LFunction s‖ ≤ C*(Real.log Y)^(k+1)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have ht : 2 ≤ |s.im|+2 := by linarith [abs_nonneg s.im]
  have hY : 4 ≤ Y := by dsimp [Y]; nlinarith only [mul_le_mul hq2 ht (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg (α := ℝ) q)]
  have hY0 : 0 < Y := by linarith
  have hlog : 1 ≤ Real.log Y := by
    have H := Real.log_le_log (by norm_num : (0:ℝ)<4) hY
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow] at H
    norm_num at H
    linarith [Real.log_two_gt_d9]
  have hlog0 := zero_lt_one.trans_le hlog
  have hLp := one_le_pow₀ hlog (n := k+1)
  have hbig := le_mul_of_one_le_right hC.le hLp
  by_cases hhi : 2 ≤ s.re
  · exact ((norm_iteratedDeriv_LFunction_re_ge_two χ k hhi).trans hCU).trans hbig
  by_cases hlo : 1/2 ≤ s.re
  · have H := norm_iteratedDeriv_LFunction_log_neighborhood_central hq hχ hlo (le_of_not_ge hhi) k hA hs
    change ‖iteratedDeriv k χ.LFunction s‖ ≤ B*(4*(1+Real.log Y))^(k+1) at H
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hp := pow_le_pow_left₀ (show 0 ≤ 4*(1+Real.log Y) by positivity) (by linarith : 4*(1+Real.log Y)≤8*Real.log Y) (k+1)
    apply H.trans ((mul_le_mul_of_nonneg_left hp hB).trans ?_)
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hCB (pow_nonneg hlog0.le _)
  have hδ := (le_div_iff₀ hlog0).mp (show 1-s.re ≤ A/Real.log Y by linarith)
  have hw : Y ≤ W := (Real.log_le_iff_le_exp hY0).mp (by
    nlinarith only [hδ, mul_nonneg (show 0 ≤ 1/2-s.re by linarith) hlog0.le])
  have hlevel : q ≤ ⌈W⌉₊ := by
    have H : (q : ℝ) ≤ (⌈W⌉₊ : ℝ) := (le_mul_of_one_le_right (Nat.cast_nonneg q) (by linarith : 1 ≤ |s.im|+2)).trans
      (hw.trans (Nat.le_ceil W))
    exact_mod_cast H
  have hreal : |s.re| ≤ A+1 := by
    have he := div_le_self hA hlog
    apply abs_le.mpr
    constructor <;> linarith
  have him : |s.im| ≤ W := by
    have he := le_mul_of_one_le_left (show 0 ≤ |s.im|+2 by positivity) hq1
    exact (le_trans (by linarith : |s.im|≤|s.im|+2) he).trans hw
  have hnorm := (Complex.norm_le_abs_re_add_abs_im s).trans (add_le_add hreal him)
  exact ((HD hlevel hχ hnorm).trans hCD).trans hbig

end AnalyticNumberTheory.DirichletLFunctions
