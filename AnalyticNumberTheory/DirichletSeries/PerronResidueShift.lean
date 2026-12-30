import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.MeromorphicRectangle
import AnalyticNumberTheory.DirichletSeries.PerronResidueKernel
import AnalyticNumberTheory.DirichletSeries.ShiftedPerron

/-! # Moving a finite Perron integral through arbitrary meromorphic singularities -/

noncomputable section
open Complex MeasureTheory Set
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.DirichletSeries

variable {a : ℕ → ℂ} {s₀ R : ℂ} {F : ℂ → ℂ} {x l b T : ℝ}

/-- Sum of the other three integrals when the upward right edge is
replaced by the bottom edge directed left, the left edge directed up and
the top edge directed right. The normalization includes 1/(2πi). -/
def perronSideIntegral (G : ℂ → ℂ) (l b T : ℝ) : ℂ :=
  (1/(2*Real.pi*I)) *
    (I * (∫ t in -T..T, G ((l : ℂ)+t*I)) +
      (∫ u in l..b, G ((u : ℂ)+T*I)) - (∫ u in l..b, G ((u : ℂ)+(-T : ℝ)*I)))

/-- Substitute the original series only on the finite right edge. All
other edges are evaluated using its continuation in the integration variable. -/
theorem shiftedPerronIntegral_eq_of_rectangle (hT : 0 < T)
    (hright : ∀ t ∈ Icc (-T) T, LSeries a (s₀+((b : ℂ)+t*I)) = F ((b : ℂ)+t*I))
    (hrect : rectangleBoundary (perronIntegrand F x) ⟨l,-T⟩ ⟨b,T⟩ = 2*Real.pi*I*R) :
    shiftedPerronIntegral a s₀ x b T = R + perronSideIntegral (perronIntegrand F x) l b T := by
  let G := perronIntegrand F x
  have hi : shiftedPerronIntegral a s₀ x b T =
      (1 / (2*Real.pi : ℂ)) * ∫ t in -T..T, G ((b : ℂ)+t*I) := by
    unfold shiftedPerronIntegral
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith : -T ≤ T)] at ht
    rw [hright t ht]
    rfl
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hi]
  unfold perronSideIntegral
  have hc : (2*Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hπ
  have hcI := mul_ne_zero hc I_ne_zero
  have he : (2*Real.pi*I : ℂ) * (1/(2*Real.pi)) = I := by
    rw [mul_right_comm, mul_one_div_cancel hc, one_mul]
  apply mul_left_cancel₀ hcI
  rw [← mul_assoc, he, mul_add _ R, ← mul_assoc _ (1/(2*Real.pi*I)) _,
    mul_one_div_cancel hcI, one_mul]
  dsimp only [rectangleBoundary] at hrect
  linear_combination hrect

/-- Finite contour displacement with a supplied list of interior poles.
Include the origin in the list if the shift crosses it. -/
theorem shiftedPerronIntegral_eq_residues (hx : 0 < x) (hlb : l < b) (hT : 0 < T)
    (hright : ∀ t ∈ Icc (-T) T, LSeries a (s₀+((b : ℂ)+t*I)) = F ((b : ℂ)+t*I))
    (Z : Finset ℂ) (hZ : ∀ p ∈ Z, p.re ∈ Ioo l b ∧ p.im ∈ Ioo (-T) T)
    (hreg : ∀ z ∈ Icc l b ×ℂ Icc (-T) T, z ∉ Z → AnalyticAt ℂ F z ∧ z ≠ 0)
    (hpole : ∀ p ∈ Z, MeromorphicAt F p) :
    shiftedPerronIntegral a s₀ x b T = (∑ p ∈ Z, residueAt (perronIntegrand F x) p) +
      perronSideIntegral (perronIntegrand F x) l b T := by
  apply shiftedPerronIntegral_eq_of_rectangle hT hright
  apply rectangleBoundary_eq_sum_residueAt hlb (by linarith) Z hZ
  · intro z hz hn
    obtain ⟨hF, hnz⟩ := hreg z hz hn
    exact (analyticAt_perronIntegrand hx hF hnz).differentiableAt
  · exact fun p hp => meromorphicAt_perronIntegrand hx (hpole p hp)

/-- The sum of Perron residues in the closed rectangle, automatically
formed from meromorphy. The origin is treated just like any other point. -/
def perronResidueSum (hx : 0 < x) (hF : MeromorphicOn F (Icc l b ×ℂ Icc (-T) T)) : ℂ :=
  ∑ p ∈ compactSingularities (isCompact_Icc.reProdIm isCompact_Icc)
    (show MeromorphicOn (perronIntegrand F x) (Icc l b ×ℂ Icc (-T) T) from
      fun z hz => meromorphicAt_perronIntegrand hx (hF z hz)), residueAt (perronIntegrand F x) p

/-- Shift to either side of zero without supplying the pole list.
The continuation is assumed analytic on the four edges. -/
theorem shiftedPerronIntegral_meromorphic (hx : 0 < x) (hl : l ≠ 0) (hb : 0 < b)
    (hlb : l < b) (hT : 0 < T) (hF : MeromorphicOn F (Icc l b ×ℂ Icc (-T) T))
    (hedge : ∀ z ∈ Icc l b ×ℂ Icc (-T) T, z.re=l ∨ z.re=b ∨ z.im = -T ∨ z.im=T → AnalyticAt ℂ F z)
    (hright : ∀ t ∈ Icc (-T) T, LSeries a (s₀+((b : ℂ)+t*I)) = F ((b : ℂ)+t*I)) :
    shiftedPerronIntegral a s₀ x b T = perronResidueSum hx hF +
      perronSideIntegral (perronIntegrand F x) l b T := by
  apply shiftedPerronIntegral_eq_of_rectangle hT hright
  apply rectangleBoundary_meromorphic hlb (by linarith)
    (fun z hz => meromorphicAt_perronIntegrand hx (hF z hz))
  intro z hz he
  apply analyticAt_perronIntegrand hx (hedge z hz he)
  rintro rfl
  simp [Ne.symm hl, hb.ne, hT.ne, hT.ne'] at he

end AnalyticNumberTheory.DirichletSeries
