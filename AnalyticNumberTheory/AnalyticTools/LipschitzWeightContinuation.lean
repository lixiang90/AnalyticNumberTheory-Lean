import AnalyticNumberTheory.AnalyticTools.LipschitzRegularPart

/-! # Entire continuation in the weight of a shifted Lipschitz lattice sum -/

noncomputable section
open Complex Real Filter Set
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools

/-- The exponentially damped positive series with Mellin weight s-1. -/
def dampedGammaSeries (a : ℝ) (v s : ℂ) : ℂ :=
  ∑' n : ℕ,((n:ℂ)+(a:ℂ))^(s-1)*Complex.exp (-v*((n:ℂ)+(a:ℂ)))

/-- The damped positive series is entire in its weight whenever Re v > 0 and a > 0. -/
theorem differentiable_dampedGammaSeries {a : ℝ} (ha : 0<a) {v : ℂ} (hv : 0<v.re) :
    Differentiable ℂ (dampedGammaSeries a v) := by
  intro s
  let F (w : ℂ) (n : ℕ) := ((n:ℂ)+(a:ℂ))^(w-1)*Complex.exp (-v*((n:ℂ)+(a:ℂ)))
  let U := {w : ℂ | s.re-1<w.re ∧ w.re<s.re+1}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hmem : s∈U := by change s.re-1<s.re ∧ s.re<s.re+1;constructor <;> linarith
  have hsum (w : ℂ) : Summable (F w) := summable_shifted_gamma_density w hv ha
  have hN (n : ℕ) : 0<(n:ℝ)+a := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) ha
  have hnorm (w : ℂ) (n : ℕ) : ‖F w n‖=((n:ℝ)+a)^(w.re-1)*‖Complex.exp (-v*((n:ℂ)+(a:ℂ)))‖ := by
    dsimp only [F]
    rw [norm_mul,←Complex.ofReal_natCast,←Complex.ofReal_add,Complex.norm_cpow_eq_rpow_re_of_pos (hN n)]
    simp
  apply DifferentiableWithinAt.differentiableAt _ (hU.mem_nhds hmem)
  apply Complex.differentiableOn_tsum_of_summable_norm
    ((hsum (s-1)).norm.add (hsum (s+1)).norm) ?_ hU ?_ s hmem
  · intro n w _
    have hbase : (n:ℂ)+(a:ℂ)≠0 := by exact_mod_cast (hN n).ne'
    exact (((differentiableAt_id.sub_const 1).const_cpow (Or.inl hbase)).mul_const _).differentiableWithinAt
  · intro n w hw
    change ‖F w n‖≤‖F (s-1) n‖+‖F (s+1) n‖
    have h := (show s.re-1<w.re ∧ w.re<s.re+1 from hw)
    simp only [hnorm,Complex.add_re,Complex.sub_re,Complex.one_re,←add_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rcases le_total 1 ((n:ℝ)+a) with hn | hn
    · exact (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [h.2])).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg (hN n).le _))
    · exact (Real.rpow_le_rpow_of_exponent_ge (hN n) hn (by linarith only [h.1])).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (hN n).le _))

/-- Continuation in s obtained from the damped side of the Lipschitz formula. -/
def lipschitzWeightContinuation (a : ℝ) (z s : ℂ) : ℂ :=
  (2*(π:ℂ))^s/Complex.Gamma s*dampedGammaSeries a (2*(π:ℂ)*z) s-z^(-s)

/-- At each fixed point in the open right half-plane the continued regular
lattice sum is an entire function of the complex weight. -/
theorem differentiable_lipschitzWeightContinuation {a : ℝ} (ha : 0<a) {z : ℂ} (hz : 0<z.re) :
    Differentiable ℂ (lipschitzWeightContinuation a z) := by
  have hv : 0<(2*(π:ℂ)*z).re := by simpa [Complex.mul_re] using mul_pos (show 0<2*π by positivity) hz
  have hb : 2*(π:ℂ)≠0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hzne : z≠0 := by intro e;subst z;norm_num at hz
  intro s
  unfold lipschitzWeightContinuation
  simp only [div_eq_mul_inv]
  exact ((((differentiableAt_id.const_cpow (Or.inl hb)).mul (Complex.differentiable_one_div_Gamma s)).mul
    (differentiable_dampedGammaSeries ha hv s)).sub (differentiableAt_id.neg.const_cpow (Or.inl hzne)))

/-- Agreement with the absolutely convergent lattice sum in its original weight half-plane. -/
theorem lipschitzWeightContinuation_eq_regularPart {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) {s z : ℂ}
    (hs : 1<s.re) (hz : 0<z.re) : lipschitzWeightContinuation a z s=lipschitzRegularPart a s z := by
  rw [lipschitzWeightContinuation,dampedGammaSeries,←lipschitz_summation_shifted ha hs hz,
    lipschitz_row_eq_singular_add_regular a z hs]
  abel

end AnalyticNumberTheory.AnalyticTools
