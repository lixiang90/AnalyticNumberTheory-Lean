import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.RectangleSubdivision
import AnalyticNumberTheory.PrimeDistribution.SharpCharacterContour

/-! # A sharp character Perron contour with an arbitrary right abscissa -/

noncomputable section

open Complex Finset MeasureTheory Set
open AnalyticNumberTheory.DirichletSeries AnalyticNumberTheory.DirichletLFunctions
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.PrimeDistribution

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

private theorem differentiableAt_characterPerron (hn : χ ≠ 1) {x : ℝ} (hx : 0 < x)
    {z : ℂ} (hz : z ≠ 0) (hL : χ.LFunction z ≠ 0) :
    DifferentiableAt ℂ (characterPerronIntegrand χ x) z := by
  have hA := (differentiable_LFunction_of_ne_one hn).analyticAt z
  have hlog : AnalyticAt ℂ (logDeriv χ.LFunction) z := hA.deriv.div hA hL
  have hw : DifferentiableAt ℂ (fun s : ℂ => (x : ℂ)^s) z :=
    differentiableAt_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  exact (hlog.neg.differentiableAt.mul hw).div differentiableAt_id hz

/-- The horizontal side directed from the negative half-integer to a variable
right endpoint c. -/
def characterPerronHorizontalTo (χ : DirichletCharacter ℂ q) (x : ℝ) (N : ℕ) (y c : ℝ) : ℂ :=
  ∫ σ : ℝ in characterPerronLeftEdge N..c, characterPerronIntegrand χ x ((σ : ℂ) + y*I)

set_option maxHeartbeats 800000 in
/-- At a good height the finite contour formula can be placed on any right line
of absolute convergence. Each such line yields the same enclosed zero sum and origin residue. -/
theorem sharpCharacterZeroSum_eq_contour_at_abscissa (hp : χ.IsPrimitive) (hq : 2 ≤ q)
    {x T c : ℝ} (hx : 0 < x) (hT : 0 < T) (hc : 1 < c) (N : ℕ)
    (hgood : ∀ z : ℂ, |z.im| = T → χ.LFunction z ≠ 0) :
    sharpCharacterZeroSum χ x T =
      -characterOriginConstant χ - (1 - (parityExp χ : ℂ)) * (Real.log x : ℂ) +
      (∑ n ∈ range N, -((x : ℂ)^(-(characterTrivialZeroIndex χ n : ℂ)) /
        (-(characterTrivialZeroIndex χ n : ℂ)))) -
      dirichletContourIntegral (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) x c T +
      (characterPerronHorizontalTo χ x N T c - characterPerronHorizontalTo χ x N (-T) c +
        I * characterPerronLeftIntegral χ x N T)/(2*Real.pi*I) := by
  have hn := isPrimitive_ne_one hp hq
  have hcont {y : ℝ} (hy : |y| = T) :
      Continuous (fun σ : ℝ => characterPerronIntegrand χ x ((σ : ℂ) + y*I)) := by
    apply continuous_horizontal_of_differentiableAt (characterPerronIntegrand χ x) y
    intro σ
    let z := (σ : ℂ) + y*I
    have hz : |z.im| = T := by simpa [z] using hy
    have hz₀ : z ≠ 0 := by
      intro he
      rw [he, zero_im, abs_zero] at hz
      linarith
    exact differentiableAt_characterPerron (χ := χ) (x := x) (z := z) hn hx hz₀ (hgood z hz)
  have hshift := rectangleBoundary_eq_of_holomorphic_right_strip (a := characterPerronLeftEdge N)
    (b := 2) (c := c) (l := -T) (u := T) (characterPerronIntegrand χ x)
    (hcont (by simp [abs_of_pos hT])) (hcont (abs_of_pos hT)) (by
      intro z hr _
      have hr₁ : 1 < z.re := (lt_min (by norm_num : (1 : ℝ) < 2) hc).trans_le hr.1
      have hz : z ≠ 0 := by rintro rfl; norm_num at hr₁
      exact differentiableAt_characterPerron hn hx hz (χ.LFunction_ne_zero_of_one_le_re (.inl hn) hr₁.le))
  have h := hshift.trans (rectangleBoundary_ordinary_characterPerron hp hq hx hT N (fun z hz he =>
    hgood z he ((mem_criticalStripZeroFinset χ).mp hz).2.2.2.2))
  change characterPerronHorizontalTo χ x N (-T) c - characterPerronHorizontalTo χ x N T c +
    I*(∫ t : ℝ in (-T)..T, characterPerronIntegrand χ x ((c : ℂ)+t*I)) -
    I*characterPerronLeftIntegral χ x N T =
    (2*Real.pi*I)*(-characterOriginConstant χ-(1-(parityExp χ : ℂ))*(Real.log x : ℂ) -
      sharpCharacterZeroSum χ x T+_) at h
  rw [← characterPerron_right_line_eq χ x T hc]
  generalize (∑ n ∈ range N, -((x : ℂ)^(-(characterTrivialZeroIndex χ n : ℂ)) /
    (-(characterTrivialZeroIndex χ n : ℂ)))) = V at h ⊢
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hπ, Complex.I_ne_zero]
  linear_combination h

end AnalyticNumberTheory.PrimeDistribution
