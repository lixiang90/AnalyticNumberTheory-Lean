import AnalyticNumberTheory.AnalyticTools.EntireFunctions.FiniteType
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.ShiftedZeroCount

/-! # Zero counts for entire functions of finite order, with arbitrary center -/

noncomputable section
open Complex Metric
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

variable {f : ℂ → ℂ} {ρ C r s : ℝ} {c d : ℂ}

/-- At a nonzero base point d, an outer circle of radius twice s yields an explicit
bound for every disk contained in the disk of radius s about d. -/
theorem zeroCount_le_of_exp_bound (hf : Differentiable ℂ f) (hd : f d ≠ 0)
    (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hb : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖f z‖ ≤ Real.exp (C * ‖z‖^ρ))
    (hr : r + dist c d ≤ s) (hs : 1 + ‖d‖ ≤ s) :
    (zeroCount f c r : ℝ) ≤ (C * (3*s)^ρ - Real.log ‖f d‖) / Real.log 2 := by
  have hs0 : 0 < s := by linarith [norm_nonneg d]
  have hM (z : ℂ) (hz : z ∈ sphere d (2*s)) :
      ‖f z‖ ≤ Real.exp (C * (3*s)^ρ) := by
    rw [mem_sphere,dist_eq_norm] at hz
    have hl : 1 ≤ ‖z‖ := by linarith [norm_sub_le z d]
    have hu : ‖z‖ ≤ 3*s := by linarith [norm_le_norm_sub_add z d]
    exact (hb z hl).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hu hρ) hC))
  have h := shifted_zeroCount_le hr hs0 (by linarith : s < 2*s) (Real.exp_pos _)
    (fun z _ => hf.analyticAt z) hd hM
  rwa [Real.log_exp,mul_div_cancel_right₀ _ hs0.ne'] at h

/-- At finite type the count, with multiplicity, is bounded by a constant times
the exact power of the radius. Even a zero at the chosen disk center is allowed. -/
theorem EntireFiniteType.zeroCount_le (hf : EntireFiniteType f ρ) (hne : f ≠ 0)
    (hρ : 0 ≤ ρ) (c : ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 1 ≤ r → (zeroCount f c r : ℝ) ≤ K * r^ρ := by
  obtain ⟨hd,C,hC,hb⟩ := hf
  obtain ⟨d,hd'⟩ : ∃ d, f d ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  let L := 1 + dist c d + ‖d‖
  have hL : 0 < L := by unfold L; positivity
  have hlog := Real.log_pos one_lt_two
  refine ⟨(C * (3*L)^ρ + |Real.log ‖f d‖|)/Real.log 2,by positivity,fun r hr => ?_⟩
  have hLr : r + dist c d ≤ L*r := by
    unfold L
    nlinarith [dist_nonneg (x := c) (y := d),norm_nonneg d]
  have hs : 1 + ‖d‖ ≤ L*r :=
    (show 1 + ‖d‖ ≤ L by unfold L; linarith [dist_nonneg (x := c) (y := d)]).trans
      (le_mul_of_one_le_right hL.le hr)
  refine (zeroCount_le_of_exp_bound hd hd' hρ hC hb hLr hs).trans ?_
  rw [div_mul_eq_mul_div, ← mul_assoc (3:ℝ), Real.mul_rpow (by positivity) (zero_le_one.trans hr),
    add_mul, ← mul_assoc]
  apply div_le_div_of_nonneg_right _ hlog.le
  exact sub_le_iff_le_add.mpr (by
    have hu := le_mul_of_one_le_right (abs_nonneg (Real.log ‖f d‖)) (Real.one_le_rpow hr hρ)
    linarith only [hu,neg_le_abs (Real.log ‖f d‖)])

/-- Without a type hypothesis one may allow any positive loss in an order bound. -/
theorem EntireOrderLe.zeroCount_le (hf : EntireOrderLe f ρ) (hne : f ≠ 0)
    (hρ : 0 ≤ ρ) (c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 1 ≤ r → (zeroCount f c r : ℝ) ≤ K * r^(ρ+ε) :=
  ((entireOrderLe_iff_finiteType_add hρ).mp hf ε hε).zeroCount_le hne (add_nonneg hρ hε.le) c

/-- The growth exponent of the zero count does not exceed the exact order of a
nonzero finite-order entire function, for disks about any fixed center. -/
theorem HasFiniteOrder.zeroCount_le (hf : HasFiniteOrder f) (hne : f ≠ 0)
    (c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 1 ≤ r →
      (zeroCount f c r : ℝ) ≤ K * r^(exactOrder f + ε) :=
  (entireOrderLe_exactOrder hf).zeroCount_le hne (exactOrder_nonneg _) c hε

end AnalyticNumberTheory.AnalyticTools.EntireFunctions
