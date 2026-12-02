import AnalyticNumberTheory.DirichletSeries.StripOrderConvexity
import AnalyticNumberTheory.DirichletLFunctions.PrimitiveStripGrowth
import AnalyticNumberTheory.DirichletLFunctions.LeftVerticalOrder
import AnalyticNumberTheory.DirichletLFunctions.CriticalStripVerticalOrder

/-! # The vertical order function of a primitive Dirichlet L-function

Convexity gives continuity at the imaginary axis, extending the exact
left-hand formula to the boundary. It also propagates the hypothetical
Lindelöf bound from the critical line to the entire right half-strip.
-/

noncomputable section

open Filter Set
open scoped Topology
open AnalyticNumberTheory.DirichletSeries

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The order function of a primitive character of level greater than one is convex on the whole real line. -/
theorem convexOn_primitiveLFunction_verticalOrder (hp : χ.IsPrimitive) (hq : 2 ≤ q) :
    ConvexOn ℝ univ (verticalOrder χ.LFunction) :=
  convexOn_verticalOrder_of_strip_power (differentiable_LFunction_of_ne_one (isPrimitive_ne_one hp hq))
    (fun a b _ => primitiveLFunction_strip_power hp hq a b)

/-- The vertical order varies continuously with the real part. -/
theorem continuous_primitiveLFunction_verticalOrder (hp : χ.IsPrimitive) (hq : 2 ≤ q) :
    Continuous (verticalOrder χ.LFunction) := by
  apply continuousOn_univ.mp
  simpa using (convexOn_primitiveLFunction_verticalOrder hp hq).continuousOn_interior

/-- In the closed left half-plane the exact vertical order is 1/2−σ, including σ = 0. -/
theorem primitiveLFunction_verticalOrder_of_nonpos (hp : χ.IsPrimitive) (hq : 2 ≤ q) {σ : ℝ}
    (hσ : σ ≤ 0) : verticalOrder χ.LFunction σ = 1/2-σ := by
  rcases hσ.lt_or_eq with h | rfl
  · exact primitiveLFunction_verticalOrder_left hp h
  have he : verticalOrder χ.LFunction =ᶠ[𝓝[<] (0 : ℝ)] (fun x => 1/2-x) :=
    eventually_mem_nhdsWithin.mono fun x hx => primitiveLFunction_verticalOrder_left hp hx
  have hlim := ((continuous_primitiveLFunction_verticalOrder hp hq).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Iio 0))
  exact tendsto_nhds_unique (hlim.congr' he)
    (((continuous_const.sub continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds)

/-- The vertical order is nonincreasing in the real part. -/
theorem antitone_primitiveLFunction_verticalOrder (hp : χ.IsPrimitive) (hq : 2 ≤ q) :
    Antitone (verticalOrder χ.LFunction) := by
  intro x y hxy
  rcases hxy.lt_or_eq with h | rfl
  · let z := max 1 (y+1)
    have hyz : y < z := lt_of_lt_of_le (by linarith : y < y+1) (le_max_right ..)
    have hh := (convexOn_primitiveLFunction_verticalOrder hp hq).slope_mono_adjacent
      (mem_univ x) (mem_univ z) h hyz
    rw [verticalOrder_LFunction_right χ (le_max_left ..)] at hh
    have hsign : (verticalOrder χ.LFunction y - verticalOrder χ.LFunction x)/(y-x) ≤ 0 :=
      hh.trans (div_nonpos_of_nonpos_of_nonneg (by linarith [verticalOrder_nonneg χ.LFunction y])
        (sub_nonneg.mpr hyz.le))
    exact sub_nonpos.mp (by simpa using (div_le_iff₀ (sub_pos.mpr h)).mp hsign)
  · exact le_rfl

/-- Lindelöf growth on the critical line is equivalent to vanishing vertical order everywhere to its right. -/
theorem primitiveLFunction_lindelof_iff (hp : χ.IsPrimitive) (hq : 2 ≤ q) :
    (∀ ε : ℝ, 0 < ε → HasVerticalOrder χ.LFunction (1/2) ε) ↔
      ∀ σ : ℝ, 1/2 ≤ σ → verticalOrder χ.LFunction σ = 0 := by
  constructor
  · intro H σ hσ
    apply le_antisymm _ (verticalOrder_nonneg ..)
    apply (antitone_primitiveLFunction_verticalOrder hp hq hσ).trans
    apply le_of_forall_pos_le_add
    intro ε hε
    simpa using verticalOrder_le_of_hasVerticalOrder hε.le (H ε hε)
  · intro H ε hε
    apply hasVerticalOrder_of_verticalOrder_lt
    · refine ⟨(1-1/2)/2+1, by norm_num, ?_⟩
      exact hasVerticalOrder_LFunction_critical χ (by constructor <;> norm_num) zero_lt_one
    · rwa [H _ le_rfl]

end AnalyticNumberTheory.DirichletLFunctions
