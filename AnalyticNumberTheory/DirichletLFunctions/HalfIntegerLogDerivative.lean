import AnalyticNumberTheory.DirichletLFunctions.OrdinaryLocalZeroPoles

/-! # The ordinary logarithmic derivative on negative half-integer lines -/

noncomputable section

open Complex Finset
open AnalyticNumberTheory.AnalyticTools.Gamma

namespace AnalyticNumberTheory.DirichletLFunctions

/-- The gamma argument on any negative half-integer line has distance at least one quarter
from every pole, for both character parities. -/
theorem quarter_le_poleDistance_half_integer {s : ℂ} {k : ℕ} (hs : s.re = -((k : ℝ)+1/2)) (κ : ℕ) :
    1/4 ≤ poleDistance ((s+(κ : ℂ))/2) := by
  obtain ⟨j,hj⟩ := exists_poleDistance_eq_norm ((s+(κ : ℂ))/2)
  rw [hj]
  apply le_trans _ (Complex.abs_re_le_norm _)
  have h : ((s+(κ : ℂ))/2+(j : ℂ)).re = ((κ : ℝ)+2*j-k-1/2)/2 := by simp [hs]; ring
  rw [h]
  by_cases hle : κ+2*j ≤ k
  · have h' : (κ : ℝ)+2*j ≤ k := by exact_mod_cast hle
    rw [abs_of_nonpos (by linarith)]; linarith
  · have h' : k+1 ≤ κ+2*j := by omega
    have h'' : (k : ℝ)+1 ≤ κ+2*j := by exact_mod_cast h'
    rw [abs_of_nonneg (by linarith)]; linarith

/-- Uniformly on all negative half-integer lines the ordinary logarithmic derivative
of a primitive character costs a single conductor-height logarithm. -/
theorem norm_logDeriv_LFunction_half_integer :
    ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ} [NeZero q], 2≤q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → ∀ (k : ℕ) (s : ℂ), s.re = -((k : ℝ)+1/2) →
        ‖logDeriv χ.LFunction s‖ ≤ C*Real.log ((q : ℝ)*(‖s‖+2)) := by
  obtain ⟨A,hA,HA⟩ := exists_LFunction_global_zero_bound
  obtain ⟨B,hB,HB⟩ := primitive_zero_window_multiplicity
  refine ⟨A+4*B+2,by positivity,?_⟩
  intro q _ hq χ hp k s hs
  let L := Real.log ((q : ℝ)*(‖s‖+2))
  have hL : 1≤L := (conductor_log_bounds hq (norm_nonneg s)).1
  by_cases hzero : χ.LFunction s=0
  · rw [logDeriv_apply,hzero,div_zero,norm_zero]
    change 0 ≤ (A+4*B+2)*L
    positivity
  let S := characterZeroWindow χ s.im 1
  let m (z : CriticalStripZerosL χ) := analyticOrderNatAt χ.LFunction (z : ℂ)
  let P := ∑ z ∈ S,(m z : ℂ)*(s-(z : ℂ))⁻¹
  have hglobal := HA hq hp s hzero
  have hdist := quarter_le_poleDistance_half_integer hs (parityExp χ)
  have hi := inv_anti₀ (show (0 : ℝ)<1/4 by norm_num) hdist
  norm_num only [one_div,inv_inv] at hi
  change ‖logDeriv χ.LFunction s-P‖ ≤ (poleDistance ((s+(parityExp χ : ℂ))/2))⁻¹/2+A*L at hglobal
  have hcount : ∑ z ∈ S,(m z : ℝ) ≤ 2*B*L := by
    have H := HB hq hp s.im 1 zero_le_one
    norm_num only [one_pow,one_add_one_eq_two] at H
    exact H.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (add_le_add (Complex.abs_im_le_norm s) le_rfl) (Nat.cast_nonneg q))) (by positivity))
  have hP : ‖P‖ ≤ 4*B*L := by
    apply (norm_sum_le ..).trans
    calc _ ≤ ∑ z ∈ S,2*(m z : ℝ) := by
           apply sum_le_sum
           intro z _
           have hsep : (1/2:ℝ) ≤ ‖s-(z : ℂ)‖ := by
             apply le_trans _ (Complex.abs_re_le_norm _)
             rw [sub_re,hs,abs_of_neg (by linarith [z.property.1,Nat.cast_nonneg (α:=ℝ) k])]
             linarith [z.property.1,Nat.cast_nonneg (α:=ℝ) k]
           rw [norm_mul,Complex.norm_natCast,norm_inv,mul_comm]
           apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
           simpa using inv_anti₀ (show (0:ℝ)<1/2 by norm_num) hsep
         _ ≤ _ := by rw [←mul_sum]; linarith
  have ht := norm_add_le (logDeriv χ.LFunction s-P) P
  rw [sub_add_cancel] at ht
  change ‖logDeriv χ.LFunction s‖ ≤ (A+4*B+2)*L
  linarith

end AnalyticNumberTheory.DirichletLFunctions
