import AnalyticNumberTheory.DirichletLFunctions.HorizontalCharacterLog
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.LogPoleExpansion

/-! # Uniform horizontal variation of the zero-free logarithmic factor -/

noncomputable section

open Complex Real Set Finset MeasureTheory Filter
open scoped Topology

namespace AnalyticNumberTheory.DirichletLFunctions

/-- The analytic logarithmic remainder varies by at most one conductor-height
logarithm times the length of the horizontal segment. This estimate also holds
when the segment or either endpoint goes through a zero of the original function. -/
theorem norm_characterLogRemainder_horizontal_sub :
    ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ} [NeZero q], ∀ (hq : 2≤q) {χ : DirichletCharacter ℂ q}
      (hp : χ.IsPrimitive) (t a b : ℝ), -(3/2:ℝ)≤a → a≤b → b≤3 →
      ‖characterLogRemainder hp hq t ((b:ℂ)+(t:ℂ)*I)-
        characterLogRemainder hp hq t ((a:ℂ)+(t:ℂ)*I)‖ ≤ C*Real.log ((q:ℝ)*(|t|+2))*(b-a) := by
  obtain ⟨C,hC,HC⟩ := exists_LFunction_first_pole_window_bound
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hp t a b ha hab hb
  let p (x : ℝ) : ℂ := (x:ℂ)+(t:ℂ)*I
  let g := characterLogRemainder hp hq t
  let D (x : ℝ) := deriv g (p x)
  let Z := (characterLogWindow χ t).image Complex.re
  have H := Classical.choose_spec (exists_characterLogRemainder hp hq t)
  have ho : IsOpen (characterLogDomain t) := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
  have hU (x : ℝ) (hx : x∈Icc a b) : p x ∈ characterLogDomain t := by
    change -(7/4:ℝ)<(p x).re ∧ t-1<(p x).im ∧ (p x).im<t+1
    simp [p]
    linarith [hx.1]
  have hg : DifferentiableOn ℂ g (characterLogDomain t) := H.1
  have hA := hg.analyticOnNhd ho
  have hc : ContinuousOn D (Icc a b) := fun x hx =>
    (((hA _ (hU x hx)).deriv.continuousAt).comp ((Complex.continuous_ofReal.add continuous_const).continuousAt)).continuousWithinAt
  have hd (x : ℝ) (hx : x∈uIcc a b) : HasDerivAt (fun y : ℝ => g (p y)) (D x) x := by
    rw [uIcc_of_le hab] at hx
    have hg' := (hA _ (hU x hx)).differentiableAt.hasDerivAt
    have hh := hg'.comp (x:ℂ) ((hasDerivAt_id (x:ℂ)).add_const ((t:ℂ)*I))
    exact hh.comp_ofReal.congr_deriv (by simp [D])
  have hme : ∀ᵐ x : ℝ, x∉Z := Z.finite_toSet.countable.ae_notMem volume
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a:=a) (b:=b) (f:=D)
    (C:=C*Real.log ((q:ℝ)*(|t|+2))) (by
      filter_upwards [hme] with x hx
      intro hx'
      rw [uIoc_of_le hab] at hx'
      have hxI := (Ioc_subset_Icc_self hx' : x∈Icc a b)
      have hreg : χ.LFunction (p x)≠0 := by
        intro he
        have hmem := (characterLogWindow_zeros hp hq t).2 _ (hU x hxI) he
        exact hx (mem_image.mpr ⟨p x,hmem,by simp [p]⟩)
      have hl : -(3/2:ℝ) ≤ (p x).re := by simpa [p] using ha.trans hxI.1
      have hr : (p x).re ≤ 3 := by simpa [p] using hxI.2.trans hb
      have hi : (p x).im=t := by simp [p]
      have hlocal := HC hq hp (p x) hl hr hreg
      rw [hi] at hlocal
      change ‖deriv (Classical.choose (exists_characterLogRemainder hp hq t)) (p x)‖ ≤ _
      rw [H.2.2.2 _ (hU x hxI) hreg]
      exact hlocal)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hab),
    abs_of_nonneg (sub_nonneg.mpr hab)] at hbd
  exact hbd

end AnalyticNumberTheory.DirichletLFunctions
