import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.FiniteStripOrder
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.Continuous

/-! # Convexity for extended vertical orders -/

noncomputable section
open Set
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

variable {E : Type*} [NormedAddCommGroup E] {f : ℂ → E} {a b x m y : ℝ}

/-- Cut the order off from below at m. On lines admitting a power bound this is
a real-valued function even when the original order is negative infinity. -/
def truncatedVerticalOrder (f : ℂ → E) (m x : ℝ) : ℝ :=
  (max (m:EReal) (signedVerticalOrder f x)).toReal

/-- On a line of finite upper order, the real truncation represents the exact maximum. -/
theorem coe_truncatedVerticalOrder (h : signedVerticalOrder f x ≠ ⊤) (m : ℝ) :
    (truncatedVerticalOrder f m x : EReal) = max (m:EReal) (signedVerticalOrder f x) :=
  EReal.coe_toReal (max_lt (EReal.coe_lt_top _) (lt_top_iff_ne_top.mpr h)).ne
    ((EReal.bot_lt_coe m).trans_le (le_max_left _ _)).ne'

/-- Upper bounds for a truncated order must bound both the floor and the signed order. -/
theorem truncatedVerticalOrder_le_iff (h : signedVerticalOrder f x ≠ ⊤) :
    truncatedVerticalOrder f m x ≤ y ↔ m ≤ y ∧ signedVerticalOrder f x ≤ y := by
  rw [← EReal.coe_le_coe_iff, coe_truncatedVerticalOrder h, max_le_iff, EReal.coe_le_coe_iff]

variable [NormedSpace ℂ E]

/-- Every lower truncation of the signed order is a convex real function on the strip. -/
theorem HasFiniteStripOrder.convexOn_truncated (h : HasFiniteStripOrder f a b) (m : ℝ) :
    ConvexOn ℝ (Icc a b) (truncatedVerticalOrder f m) := by
  apply convexOn_of_slope_mono_adjacent (convex_Icc a b)
  intro x y z hx hz hxy hyz
  have hy : y ∈ Icc a b := ⟨hx.1.trans hxy.le,hyz.le.trans hz.2⟩
  have hxz := hxy.trans hyz
  have hl := (truncatedVerticalOrder_le_iff (m := m) (h.order_ne_top hx)).mp le_rfl
  have hr := (truncatedVerticalOrder_le_iff (m := m) (h.order_ne_top hz)).mp le_rfl
  have hu := (h.mono hx.1 hz.2).order_le_linearInterp hxz hl.2 hr.2
    (show y ∈ Icc x z from ⟨hxy.le,hyz.le⟩)
  have hlow := (le_min hl.1 hr.1).trans (linearInterp_between hxy.le hyz.le hxz).1
  have hmid := (truncatedVerticalOrder_le_iff (h.order_ne_top hy)).mpr ⟨hlow,hu⟩
  rw [linearInterp, ← add_div] at hmid
  have hineq := (le_div_iff₀ (sub_pos.mpr hxz)).mp hmid
  rw [div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz)]
  linarith only [hineq]

/-- Convexity of the epigraph describes the signed order directly, allowing minus
infinity and avoiding undefined products with zero interpolation weights. -/
theorem HasFiniteStripOrder.convex_order_epigraph (h : HasFiniteStripOrder f a b) :
    Convex ℝ {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ signedVerticalOrder f p.1 ≤ p.2} := by
  intro p hp q hq u v hu hv huv
  let m := min p.2 q.2
  have hp' : truncatedVerticalOrder f m p.1 ≤ p.2 :=
    (truncatedVerticalOrder_le_iff (h.order_ne_top hp.1)).mpr ⟨min_le_left _ _,hp.2⟩
  have hq' : truncatedVerticalOrder f m q.1 ≤ q.2 :=
    (truncatedVerticalOrder_le_iff (h.order_ne_top hq.1)).mpr ⟨min_le_right _ _,hq.2⟩
  have hs := (h.convexOn_truncated m).convex_epigraph (x := p) ⟨hp.1,hp'⟩
    (y := q) ⟨hq.1,hq'⟩ hu hv huv
  exact ⟨hs.1,((truncatedVerticalOrder_le_iff (h.order_ne_top hs.1)).mp hs.2).2⟩

/-- If no line is rapidly decreasing, the signed order itself gives a real convex
function on the closed interval. -/
theorem HasFiniteStripOrder.convexOn_order (h : HasFiniteStripOrder f a b)
    (hf : ∀ x ∈ Icc a b, signedVerticalOrder f x ≠ ⊥) :
    ConvexOn ℝ (Icc a b) (fun x => (signedVerticalOrder f x).toReal) := by
  rw [convexOn_iff_convex_epigraph]
  convert h.convex_order_epigraph using 1
  ext p
  simp only [mem_ofPred_eq]
  refine and_congr_right fun hp => ?_
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (h.order_ne_top hp) (hf _ hp)]

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
