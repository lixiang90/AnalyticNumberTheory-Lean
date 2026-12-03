import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The polylogarithm on the open unit disk -/

noncomputable section
open Set Finset Filter Complex Real
open scoped Topology
namespace AnalyticNumberTheory.DirichletSeries

/-- Positive-index polylogarithm series, expressed with a zero-based index. -/
def polylogTerm (s z : ℂ) (n : ℕ) : ℂ := z^(n+1)*((n+1:ℕ):ℂ)^(-s)

/-- Sum of the usual power series for the polylogarithm on the open unit disk. -/
def polylogarithm (s z : ℂ) : ℂ := ∑' n : ℕ,polylogTerm s z n

/-- A single summable majorant for all |z| ≤ r < 1 and Re s ≥ -A, with no
restriction on the imaginary part of the weight. -/
theorem polylog_uniform_majorant (A : ℝ) {r : ℝ} (hr : 0≤r) (hr₁ : r<1) :
    ∃ u : ℕ→ℝ,Summable u ∧ ∀ (n : ℕ) (s z : ℂ), -A ≤ s.re → ‖z‖≤r → ‖polylogTerm s z n‖≤u n := by
  obtain ⟨k,hk⟩ := exists_nat_ge A
  let u (n : ℕ) := ((n+1:ℕ):ℝ)^k*r^(n+1)
  have hu : Summable u := (summable_nat_add_iff (f:=fun n : ℕ => (n:ℝ)^k*r^n) 1).mpr (summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖r‖<1 by simpa [Real.norm_of_nonneg hr] using hr₁))
  refine ⟨u,hu,?_⟩
  intro n s z hs hz
  rw [polylogTerm,norm_mul,norm_pow,Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n),Complex.neg_re]
  change _≤((n+1:ℕ):ℝ)^k*r^(n+1)
  rw [mul_comm _ (r^_)]
  have hn : (1:ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
  have hx := Real.rpow_le_rpow_of_exponent_le hn (show -s.re≤(k:ℝ) by linarith)
  rw [Real.rpow_natCast] at hx
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz (n+1)) hx (Real.rpow_nonneg (by positivity) _) (pow_nonneg hr (n+1))

/-- Absolute convergence at every complex weight in the open unit disk. -/
theorem summable_norm_polylogTerm (s : ℂ) {z : ℂ} (hz : ‖z‖<1) : Summable fun n => ‖polylogTerm s z n‖ := by
  obtain ⟨u,hu,h⟩ := polylog_uniform_majorant (-s.re) (norm_nonneg z) hz
  exact hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => h n s z (by simp) le_rfl)

/-- The partial sums tend uniformly to the polylogarithm jointly on bounded
closed subdisks and full right half-planes of weights. -/
theorem tendstoUniformlyOn_polylogarithm (A : ℝ) {r : ℝ} (hr : 0≤r) (hr₁ : r<1) :
    TendstoUniformlyOn (fun (N : ℕ) (p : ℂ × ℂ) => ∑ n∈range N,polylogTerm p.1 p.2 n)
      (fun p => polylogarithm p.1 p.2) atTop {p : ℂ × ℂ | -A≤p.1.re ∧ ‖p.2‖≤r} := by
  obtain ⟨u,hu,h⟩ := polylog_uniform_majorant A hr hr₁
  exact tendstoUniformlyOn_tsum_nat hu (fun n p hp => h n p.1 p.2 hp.1 hp.2)

/-- For each point of the open unit disk the weight dependence is entire. -/
theorem differentiable_polylogarithm_weight {z : ℂ} (hz : ‖z‖<1) :
    Differentiable ℂ (fun s => polylogarithm s z) := by
  intro s
  let U := {w : ℂ | s.re-1<w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hw : s∈U := by change s.re-1<s.re;linarith
  obtain ⟨u,hu,h⟩ := polylog_uniform_majorant (1-s.re) (norm_nonneg z) hz
  apply DifferentiableWithinAt.differentiableAt _ (hU.mem_nhds hw)
  apply Complex.differentiableOn_tsum_of_summable_norm hu (U:=U) _ hU _ s hw
  · intro n w _
    exact ((differentiableAt_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))).const_mul _).differentiableWithinAt
  · intro n w hw;exact h n w z (by change s.re-1<w.re at hw;linarith) le_rfl

/-- The spatial power series defines a holomorphic function of z on |z|<1. -/
theorem differentiableAt_polylogarithm_argument (s : ℂ) {z : ℂ} (hz : ‖z‖<1) :
    DifferentiableAt ℂ (polylogarithm s) z := by
  obtain ⟨r,hr,hr₁⟩ := exists_between hz
  have hU : IsOpen {w : ℂ | ‖w‖<r} := isOpen_lt continuous_norm continuous_const
  obtain ⟨u,hu,h⟩ := polylog_uniform_majorant (-s.re) ((norm_nonneg z).trans hr.le) hr₁
  apply DifferentiableWithinAt.differentiableAt _ (hU.mem_nhds hr)
  apply Complex.differentiableOn_tsum_of_summable_norm hu _ hU _ z hr
  · intro n;unfold polylogTerm;fun_prop
  · intro n w hw;exact h n s w (by simp) hw.le

/-- The Euler derivative in the spatial variable lowers the weight by one,
also at z=0. -/
theorem polylogarithm_weight_sub_one (s : ℂ) {z : ℂ} (hz : ‖z‖<1) :
    polylogarithm (s-1) z=z*deriv (polylogarithm s) z := by
  obtain ⟨r,hr,hr₁⟩ := exists_between hz
  have hU : IsOpen {w : ℂ | ‖w‖<r} := isOpen_lt continuous_norm continuous_const
  obtain ⟨u,hu,h⟩ := polylog_uniform_majorant (-s.re) ((norm_nonneg z).trans hr.le) hr₁
  have hD := Complex.hasSum_deriv_of_summable_norm (F:=fun n w => polylogTerm s w n) hu
    (fun n => by unfold polylogTerm;fun_prop) hU (fun n w hw => h n s w (by simp) hw.le) hr
  apply HasSum.tsum_eq ((hD.mul_left z).congr_fun fun n => ?_)
  have hd := ((hasDerivAt_pow (n+1) z).mul_const (((n+1:ℕ):ℂ)^(-s))).deriv
  rw [show deriv (fun w => polylogTerm s w n) z=_ from hd,polylogTerm,show -(s-1)= -s+1 by ring,
    Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)),Complex.cpow_one,pow_succ]
  simp only [Nat.add_sub_cancel]
  ring

/-- At weight zero the series sums to the elementary geometric function. -/
theorem polylogarithm_zero_weight {z : ℂ} (hz : ‖z‖<1) : polylogarithm 0 z=z/(1-z) := by
  have h := (hasSum_geometric_of_norm_lt_one hz).mul_right z
  simpa only [polylogarithm,polylogTerm,neg_zero,Complex.cpow_zero,mul_one,pow_succ,div_eq_inv_mul] using h.tsum_eq

/-- At weight one the power series sums to the negative principal logarithm. -/
theorem polylogarithm_one_weight {z : ℂ} (hz : ‖z‖<1) :
    polylogarithm 1 z= -Complex.log (1-z) := by
  simpa only [polylogarithm,polylogTerm,Complex.cpow_neg_one,Nat.cast_add,Nat.cast_one,div_eq_mul_inv] using
    (Complex.hasSum_taylorSeries_neg_log' hz).tsum_eq

end AnalyticNumberTheory.DirichletSeries
