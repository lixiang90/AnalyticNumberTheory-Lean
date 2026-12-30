import AnalyticNumberTheory.DirichletSeries.VerticalPowerComparison
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.RapidDecayPropagation

/-! # Comparing the nonnegative Lindelöf order with the signed order -/

noncomputable section
open Filter Complex Set Asymptotics
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
namespace AnalyticNumberTheory.DirichletSeries

variable {F : ℂ → ℂ} {x μ : ℝ}

/-- The explicit cutoff definition and the asymptotic filter definition give
identical admissible exponents, including the negative ones. -/
theorem hasHeightPower_iff_hasVerticalOrder :
    HasHeightPower F x μ ↔ HasVerticalOrder F x μ := by
  rw [hasVerticalOrder_iff_isBigO_abs_rpow, isBigO_iff]
  constructor
  · rintro ⟨C,T,_,_,h⟩
    refine ⟨C,eventually_comap.mpr ?_⟩
    filter_upwards [eventually_ge_atTop T] with y hy
    intro t ht
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) μ)] using h t (ht ▸ hy)
  · rintro ⟨C,h⟩
    rw [eventually_comap, eventually_atTop] at h
    obtain ⟨T,hT⟩ := h
    refine ⟨max C 0,max T 1,le_max_right _ _,le_max_right _ _,fun t ht => ?_⟩
    have hh := hT |t| ((le_max_left _ _).trans ht) t rfl
    have hp := Real.rpow_nonneg (abs_nonneg t) μ
    rw [Real.norm_of_nonneg hp] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)

/-- On any line with a power bound the nonnegative order is precisely the signed
order truncated below at zero. -/
theorem verticalOrder_eq_truncated (h : signedVerticalOrder F x ≠ ⊤) :
    verticalOrder F x = truncatedVerticalOrder F 0 x := by
  have hfin : ∃ ν : ℝ, 0 ≤ ν ∧ HasVerticalOrder F x ν := by
    obtain ⟨ν,hν⟩ := not_not.mp (mt signedVerticalOrder_eq_top_iff.mpr h)
    exact ⟨max 0 ν,le_max_left _ _,
      hasHeightPower_iff_hasVerticalOrder.mp (hν.mono (le_max_right _ _))⟩
  apply le_antisymm
  · have ht := (truncatedVerticalOrder_le_iff (m := 0) h).mp le_rfl
    apply le_of_forall_pos_le_add
    intro ε hε
    exact verticalOrder_le_of_hasVerticalOrder (add_nonneg ht.1 hε.le)
      (hasHeightPower_iff_hasVerticalOrder.mp (signedVerticalOrder_le_iff.mp ht.2 ε hε))
  · refine le_csInf hfin ?_
    intro ν hν
    exact (truncatedVerticalOrder_le_iff h).mpr
      ⟨hν.1,(hasHeightPower_iff_hasVerticalOrder.mpr hν.2).order_le⟩

/-- Two-sided comparison with a real power determines the signed order without
a nonnegativity hypothesis on the power. -/
theorem signedVerticalOrder_eq_of_power_bounds {T c C : ℝ} (hc : 0 < c)
    (h : ∀ t : ℝ, T ≤ |t| → c*|t|^μ ≤ ‖F ((x:ℂ)+t*I)‖ ∧
      ‖F ((x:ℂ)+t*I)‖ ≤ C*|t|^μ) :
    signedVerticalOrder F x = μ :=
  signedVerticalOrder_eq_of_iff (fun ν => hasHeightPower_iff_hasVerticalOrder.trans
    (hasVerticalOrder_iff_of_power_bounds hc h ν))

/-- The usual nonnegative order remains convex even when the function is
controlled only outside a central rectangle, which may contain poles. -/
theorem convexOn_verticalOrder_of_high_strip {a b : ℝ} (h : HasFiniteStripOrder F a b) :
    ConvexOn ℝ (Icc a b) (verticalOrder F) := by
  exact (h.convexOn_truncated 0).congr
    (fun x hx => (verticalOrder_eq_truncated (h.order_ne_top hx)).symm)

end AnalyticNumberTheory.DirichletSeries
