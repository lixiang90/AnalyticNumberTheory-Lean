import AnalyticNumberTheory.AnalyticTools.Gamma.VerticalDecay
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.VerticalOrderInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # The opposite vertical orders of Gamma and its reciprocal -/

noncomputable section
open Complex Set
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
namespace AnalyticNumberTheory.AnalyticTools

/-- On every vertical line, the Gamma function has order negative infinity. -/
theorem signedVerticalOrder_Gamma (x : ℝ) : signedVerticalOrder Gamma x = ⊥ := by
  apply signedVerticalOrder_eq_bot_iff.mpr
  intro μ
  obtain ⟨m,hm⟩ := exists_nat_gt (-μ)
  obtain ⟨C,hC,h⟩ := norm_Gamma_strip_rapid_decay (a := x) le_rfl m
  refine HasHeightPower.mono (μ := -(m:ℝ)) ?_ (by linarith)
  refine ⟨C,1,hC.le,le_rfl,fun t ht => ?_⟩
  have h' := h ((x:ℂ)+t*I) (by simp) (by simpa using ht)
  simp only [add_im, ofReal_im, zero_add, mul_I_im, ofReal_re] at h'
  rw [Real.rpow_neg (abs_nonneg _), Real.rpow_natCast, ← div_eq_mul_inv]
  exact (le_div_iff₀' (pow_pos (zero_lt_one.trans_le ht) _)).mpr h'

/-- The reciprocal Gamma function admits no polynomial bound on any vertical line. -/
theorem signedVerticalOrder_inv_Gamma (x : ℝ) :
    signedVerticalOrder (fun z => (Gamma z)⁻¹) x = ⊤ := by
  apply signedVerticalOrder_inv_eq_top_of_bot (T := 1) (signedVerticalOrder_Gamma x)
  intro t ht
  apply Gamma_ne_zero
  intro m he
  have h : t = 0 := by simpa using congrArg im he
  norm_num [h] at ht

end AnalyticNumberTheory.AnalyticTools
