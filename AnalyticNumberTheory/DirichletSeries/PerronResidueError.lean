import AnalyticNumberTheory.DirichletSeries.PerronSideBounds
import AnalyticNumberTheory.DirichletSeries.PerronEndpoints

/-! # Summatory functions as a residue sum with two explicit errors -/

noncomputable section
open Complex Set
namespace AnalyticNumberTheory.DirichletSeries

/-- Data for shifting the truncated Perron integral of A(s₀+s) from b
to a nonzero real part l. The right edge is a line of absolute convergence
and the continuation is required to agree there only up to height T. -/
structure PerronContinuationOn (a : ℕ → ℂ) (s₀ : ℂ) (F : ℂ → ℂ) (l b T : ℝ) : Prop where
  /-- The new integration line avoids the pole of the kernel. -/
  left_ne : l ≠ 0
  /-- The initial line lies to the right of zero. -/
  right_pos : 0 < b
  /-- The rectangle has positive width. -/
  left_lt : l < b
  /-- The height of the upper edge is positive. -/
  height_pos : 0 < T
  /-- Absolute convergence on the shifted line used for inversion. -/
  summable : LSeriesSummable a (s₀+b)
  /-- The continuation is meromorphic at every point of the closed rectangle. -/
  meromorphic : MeromorphicOn F (Icc l b ×ℂ Icc (-T) T)
  /-- No singularities of the continuation lie on the four edges. -/
  regular : ∀ z ∈ Icc l b ×ℂ Icc (-T) T, z.re=l ∨ z.re=b ∨ z.im = -T ∨ z.im=T → AnalyticAt ℂ F z
  /-- The continuation agrees with the series along the finite right edge. -/
  right : ∀ t ∈ Icc (-T) T, LSeries a (s₀+((b : ℂ)+t*I)) = F ((b : ℂ)+t*I)

/-- The truncation error with sign chosen so that it is added to the
finite integral to recover the midpoint sum. -/
def perronTruncationError (a : ℕ → ℂ) (s₀ : ℂ) (x b T : ℝ) : ℂ :=
  midpointPartialSum (LSeries.term a s₀) x - shiftedPerronIntegral a s₀ x b T

variable {a : ℕ → ℂ} {s₀ : ℂ} {F : ℂ → ℂ} {x b l T A B V H : ℝ}

/-- The first error requires no information about analytic continuation. -/
theorem norm_perronTruncationError_le (hx : 1 ≤ x) (hb : 0 < b) (hT : 0 < T)
    (ha : LSeriesSummable a (s₀+b)) (hA : 0 ≤ A)
    (hbound : ∀ n ∈ Finset.Icc 1 ⌊2*x⌋₊, n ≠ perronNearest x → ‖a n‖ ≤ A) :
    ‖perronTruncationError a s₀ x b T‖ ≤
      shiftedPerronErrorBound s₀ x b T (∑' n, ‖LSeries.term a (s₀+b) n‖) A
        ‖a (perronNearest x)‖ := by
  rw [perronTruncationError, norm_sub_rev]
  exact shiftedPerron_nearest_le hx hb hT ha hA hbound

namespace PerronContinuationOn

/-- Exact separation of the midpoint sum into residues, the truncation
error on the right, and the three integrals on the displaced contour. -/
theorem midpoint_eq (h : PerronContinuationOn a s₀ F l b T) (hx : 0 < x) :
    midpointPartialSum (LSeries.term a s₀) x =
      perronResidueSum hx h.meromorphic + perronTruncationError a s₀ x b T +
        perronSideIntegral (perronIntegrand F x) l b T := by
  rw [perronTruncationError, shiftedPerronIntegral_meromorphic hx h.left_ne h.right_pos h.left_lt
    h.height_pos h.meromorphic h.regular h.right]
  abel

/-- Transfer an arbitrary right-edge approximation to a bound for the
difference from the residue sum. -/
theorem norm_sub_residues_le (h : PerronContinuationOn a s₀ F l b T) (hx : 1 ≤ x)
    {S : ℂ} {E : ℝ} (hE : ‖shiftedPerronIntegral a s₀ x b T - S‖ ≤ E)
    (hV : 0 ≤ V) (hH : 0 ≤ H) (hv : ∀ t ∈ Icc (-T) T, ‖F ((l : ℂ)+t*I)‖ ≤ V)
    (hu : ∀ y : ℝ, |y| = T → ∀ u ∈ Icc l b, ‖F ((u : ℂ)+y*I)‖ ≤ H) :
    ‖S - perronResidueSum (zero_lt_one.trans_le hx) h.meromorphic‖ ≤
      E + perronSideBound x l b T V H := by
  have hs := norm_perronSideIntegral_of_bounds hx h.left_ne h.left_lt.le h.height_pos
    hV hH h.regular hv hu
  rw [shiftedPerronIntegral_meromorphic (zero_lt_one.trans_le hx) h.left_ne h.right_pos
    h.left_lt h.height_pos h.meromorphic h.regular h.right, norm_sub_rev] at hE
  exact (norm_add_le_of_le hE hs).trans_eq' (by
    rw [← sub_sub, sub_add_cancel])

/-- Explicit residue approximation at all cutoffs, with half weight at an
integer and separate treatment of the nearest coefficient. -/
theorem midpoint_sub_residues_le (h : PerronContinuationOn a s₀ F l b T) (hx : 1 ≤ x)
    (hA : 0 ≤ A) (hbound : ∀ n ∈ Finset.Icc 1 ⌊2*x⌋₊, n ≠ perronNearest x → ‖a n‖ ≤ A)
    (hV : 0 ≤ V) (hH : 0 ≤ H) (hv : ∀ t ∈ Icc (-T) T, ‖F ((l : ℂ)+t*I)‖ ≤ V)
    (hu : ∀ y : ℝ, |y| = T → ∀ u ∈ Icc l b, ‖F ((u : ℂ)+y*I)‖ ≤ H) :
    ‖midpointPartialSum (LSeries.term a s₀) x -
      perronResidueSum (zero_lt_one.trans_le hx) h.meromorphic‖ ≤
      shiftedPerronErrorBound s₀ x b T (∑' n, ‖LSeries.term a (s₀+b) n‖) A
        ‖a (perronNearest x)‖ + perronSideBound x l b T V H :=
  h.norm_sub_residues_le hx
    (shiftedPerron_nearest_le hx h.right_pos h.height_pos h.summable hA hbound) hV hH hv hu

/-- At x = N + 1/2 the sum is the ordinary Dirichlet polynomial up to N.
The nearest coefficient is absorbed in the local term with constant 26. -/
theorem partialSum_sub_residues_le (h : PerronContinuationOn a s₀ F l b T) {N : ℕ} (hN : 1 ≤ N)
    (hB : (∑' n, ‖LSeries.term a (s₀+b) n‖) ≤ B) (hA : 0 ≤ A)
    (hcoeff : ∀ n ∈ Finset.Icc 1 (2*N+1), ‖a n‖ ≤ A)
    (hV : 0 ≤ V) (hH : 0 ≤ H) (hv : ∀ t ∈ Icc (-T) T, ‖F ((l : ℂ)+t*I)‖ ≤ V)
    (hu : ∀ y : ℝ, |y| = T → ∀ u ∈ Icc l b, ‖F ((u : ℂ)+y*I)‖ ≤ H) :
    let y := (N : ℝ)+1/2
    ‖dirichletPartialSum a s₀ N - perronResidueSum (show 0 < y by dsimp [y]; positivity)
      h.meromorphic‖ ≤ (13+b)*y^b/T*B + 3*(2:ℝ)^|s₀.re+b| * y^(-s₀.re) *
        (A * (26*y*min 1 (Real.log y/T))) + perronSideBound y l b T V H := by
  intro y
  have hy : 1 ≤ y := by dsimp [y]; linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN]
  exact h.norm_sub_residues_le hy
    (shiftedPerron_half_le hN h.right_pos h.height_pos h.summable hB hA hcoeff) hV hH hv hu

end PerronContinuationOn
end AnalyticNumberTheory.DirichletSeries
