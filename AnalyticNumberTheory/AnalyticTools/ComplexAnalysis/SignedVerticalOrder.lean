import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HighStripInterpolation
import Mathlib.Data.EReal.Operations

/-! # Signed vertical orders with values in the extended real line -/

noncomputable section
open Complex Set
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

variable {E : Type*} [NormedAddCommGroup E]

/-- An admissible exponent on a vertical line, using both ends and ignoring bounded heights.
The exponent is allowed to be negative. -/
def HasHeightPower (f : ℂ → E) (x μ : ℝ) : Prop :=
  ∃ C T : ℝ, 0 ≤ C ∧ 1 ≤ T ∧ ∀ t : ℝ, T ≤ |t| → ‖f ((x:ℂ)+t*I)‖ ≤ C * |t|^μ

/-- Infimum of all real admissible exponents. Rapid decay has order negative infinity,
and the absence of any polynomial bound gives positive infinity. -/
def signedVerticalOrder (f : ℂ → E) (x : ℝ) : EReal :=
  ⨅ μ : ℝ, ⨅ (_ : HasHeightPower f x μ), (μ : EReal)

variable {f : ℂ → E} {x μ ν : ℝ}

/-- The admissible exponents form an upper set. -/
theorem HasHeightPower.mono (h : HasHeightPower f x μ) (hm : μ ≤ ν) : HasHeightPower f x ν := by
  obtain ⟨C,T,hC,hT,h⟩ := h
  exact ⟨C,T,hC,hT,fun t ht => (h t ht).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hT.trans ht) hm) hC)⟩

/-- Every admissible exponent is an upper bound for the extended order. -/
theorem HasHeightPower.order_le (h : HasHeightPower f x μ) : signedVerticalOrder f x ≤ μ :=
  iInf₂_le μ h

/-- An exponent strictly above the infimum is admissible even when the infimum
is not attained, including the case of rapid decay. -/
theorem hasHeightPower_of_order_lt (h : signedVerticalOrder f x < μ) :
    HasHeightPower f x μ := by
  obtain ⟨ν,hν⟩ := iInf_lt_iff.mp h
  obtain ⟨hh,hlt⟩ := iInf_lt_iff.mp hν
  exact hh.mono (EReal.coe_lt_coe_iff.mp hlt).le

/-- Characterize an upper bound on the order by allowing arbitrarily small losses. -/
theorem signedVerticalOrder_le_iff :
    signedVerticalOrder f x ≤ μ ↔ ∀ ε : ℝ, 0 < ε → HasHeightPower f x (μ+ε) := by
  constructor
  · exact fun h ε hε => hasHeightPower_of_order_lt
      (h.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hε)))
  · intro h
    apply EReal.le_of_forall_lt_iff_le.mp
    intro y hy
    have he := h (y-μ) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hy))
    rw [add_sub_cancel] at he
    exact he.order_le

/-- Order negative infinity is equivalent to decay faster than every inverse power. -/
theorem signedVerticalOrder_eq_bot_iff :
    signedVerticalOrder f x = ⊥ ↔ ∀ μ : ℝ, HasHeightPower f x μ := by
  constructor
  · intro h μ
    exact hasHeightPower_of_order_lt (h.trans_lt (EReal.bot_lt_coe μ))
  · intro h
    exact bot_unique (EReal.le_of_forall_lt_iff_le.mp (fun y _ => (h y).order_le))

/-- Order positive infinity is equivalent to the failure of all polynomial bounds. -/
theorem signedVerticalOrder_eq_top_iff :
    signedVerticalOrder f x = ⊤ ↔ ¬ ∃ μ : ℝ, HasHeightPower f x μ := by
  constructor
  · rintro h ⟨μ,hμ⟩
    exact (EReal.coe_lt_top μ).not_ge (h ▸ hμ.order_le)
  · intro h
    apply top_unique
    exact le_iInf₂ (fun μ hμ => (h ⟨μ,hμ⟩).elim)

/-- A two-sided threshold for the admissible exponents computes the order. -/
theorem signedVerticalOrder_eq_of_iff
    (h : ∀ ν : ℝ, HasHeightPower f x ν ↔ μ ≤ ν) : signedVerticalOrder f x = μ := by
  exact le_antisymm ((h μ).mpr le_rfl).order_le
    (le_iInf₂ fun ν hν => EReal.coe_le_coe_iff.mpr ((h ν).mp hν))

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
