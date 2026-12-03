import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.RectangleSubdivision
import AnalyticNumberTheory.PrimeDistribution.SharpExplicitFormula

/-! # The finite zeta zero formula on a variable Perron abscissa -/

noncomputable section

open Complex Finset MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.DirichletSeries AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
open AnalyticNumberTheory.RiemannZeta

namespace AnalyticNumberTheory.PrimeDistribution

/-- A horizontal zeta Perron edge ending at the real part c, oriented to the right. -/
def zetaPerronHorizontalTo (x R y c : ℝ) : ℂ :=
  ∫ σ : ℝ in perronLeftEdge R..c, zetaPerronIntegrand x ((σ : ℂ)+y*I)

private theorem differentiableAt_zetaPerron {x : ℝ} (hx : 0 < x)
    {z : ℂ} (h₀ : z ≠ 0) (h₁ : z ≠ 1) (hζ : riemannZeta z ≠ 0) :
    DifferentiableAt ℂ (zetaPerronIntegrand x) z := by
  have hA := (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) z h₁
  have hg : AnalyticAt ℂ (logDeriv riemannZeta) z := hA.deriv.div hA hζ
  have hw : DifferentiableAt ℂ (fun s : ℂ => (x : ℂ)^s) z :=
    differentiableAt_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  exact (hg.neg.differentiableAt.mul hw).div differentiableAt_id h₀

set_option maxHeartbeats 800000 in
/-- The zeta contour solved for its nontrivial zero sum on any right abscissa c>1.
All negative even zeros within the rectangle occur with their exact residues. -/
theorem sharpZetaZeroSum_eq_contour_at_abscissa {x T c : ℝ} (hx : 0 < x) (hT : 0 < T)
    (hc : 1 < c) (R : ℝ) (hgood : ∀ z : ℂ, |z.im| = T → riemannZeta z ≠ 0) :
    sharpZetaZeroSum x T = (x : ℂ) - Complex.log (2*(Real.pi : ℂ)) -
      (∑ n ∈ range ⌈R⌉₊, (x : ℂ)^(trivialZetaZero n)/trivialZetaZero n) -
      dirichletContourIntegral (fun n => (Λ n : ℂ)) x c T +
      (zetaPerronHorizontalTo x R T c - zetaPerronHorizontalTo x R (-T) c +
        I*zetaPerronLeft x R T)/(2*Real.pi*I) := by
  have hcont {y : ℝ} (hy : |y|=T) :
      Continuous (fun σ : ℝ => zetaPerronIntegrand x ((σ : ℂ)+y*I)) := by
    apply continuous_horizontal_of_differentiableAt (zetaPerronIntegrand x) y
    intro σ
    let z := (σ : ℂ)+y*I
    have hz : |z.im| = T := by simpa [z] using hy
    have hzi : z.im ≠ 0 := by rintro h; rw [h,abs_zero] at hz; linarith
    exact differentiableAt_zetaPerron (x := x) (z := z) hx
      (fun h => hzi (by rw [h,zero_im])) (fun h => hzi (by rw [h,one_im])) (hgood z hz)
  have he := rectangleBoundary_eq_of_holomorphic_right_strip (a := perronLeftEdge R) (b := 2)
    (c := c) (l := -T) (u := T) (zetaPerronIntegrand x)
    (hcont (by simp [abs_of_pos hT])) (hcont (abs_of_pos hT)) (by
      intro z hr _
      have hz : 1 < z.re := (lt_min (by norm_num : (1 : ℝ)<2) hc).trans_le hr.1
      exact differentiableAt_zetaPerron hx (by rintro rfl; norm_num at hz)
        (by rintro rfl; norm_num at hz) (_root_.riemannZeta_ne_zero_of_one_le_re hz.le))
  have h := he.trans (rectangleBoundary_zetaPerron hx hT ⌈R⌉₊
    (fun z hz he => hgood z he (mem_nontrivialZerosUpTo.mp hz).1))
  change zetaPerronHorizontalTo x R (-T) c - zetaPerronHorizontalTo x R T c +
    I*(∫ t : ℝ in (-T)..T, zetaPerronIntegrand x ((c : ℂ)+t*I)) - I*zetaPerronLeft x R T =
    (2*Real.pi*I)*((x : ℂ)-Complex.log (2*(Real.pi : ℂ))-sharpZetaZeroSum x T-_) at h
  rw [zetaPerron_right_integral x T hc] at h
  generalize (∑ n ∈ range ⌈R⌉₊, (x : ℂ)^(trivialZetaZero n)/trivialZetaZero n) = V at h ⊢
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hπ,Complex.I_ne_zero]
  linear_combination h

end AnalyticNumberTheory.PrimeDistribution
