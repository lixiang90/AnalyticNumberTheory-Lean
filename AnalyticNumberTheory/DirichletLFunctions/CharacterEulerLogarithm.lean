import AnalyticNumberTheory.RiemannZeta.EulerLogBounds
import AnalyticNumberTheory.DirichletLFunctions.ZeroFreeRegion
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.LogarithmBranch

/-! # The absolute-convergence branch of the character Euler logarithm -/

noncomputable section

open Complex Real Set Filter
open scoped Topology ComplexOrder
open AnalyticNumberTheory.RiemannZeta
open AnalyticNumberTheory.DirichletSeries
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ}

/-- The Euler-normalized logarithm of a character L-function in Re(s)>1,
written as the Dirichlet series with coefficients χ(n)Λ(n)/log n. -/
def characterEulerLog (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  LSeries (fun n => χ n*logZetaCoeff n) s

private theorem coeff_bound (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖χ n*logZetaCoeff n‖ ≤ ‖logZetaCoeff n‖ := by
  rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_char_le_one χ (n:ZMod q))

private theorem coeff_summable (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (fun n => χ n*logZetaCoeff n) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (m:=1) (fun n _ => (coeff_bound χ n).trans (norm_logZetaCoeff_le_one n)) hs

/-- The prime sum of principal Euler-factor logarithms gives the same branch. -/
theorem characterEulerLog_eq_prime_sum (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    characterEulerLog χ s=∑' p : Nat.Primes, -Complex.log (1-χ p*(p:ℂ)^(-s)) := by
  rw [dirichletLSeries_eulerProduct_log_eq_LSeries χ hs,characterEulerLog]
  congr 1
  funext n
  rw [logZetaCoeff,MulChar.one_apply (isUnit_of_subsingleton (n:ZMod 1)),one_mul]; ring

/-- Exponentiating the Euler logarithm recovers the ordinary L-function. -/
theorem exp_characterEulerLog [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    Complex.exp (characterEulerLog χ s)=χ.LFunction s := by
  rw [characterEulerLog_eq_prime_sum χ hs,dirichletLSeries_eulerProduct_exp_log χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs]

/-- The Euler logarithm is holomorphic, with derivative L'/L throughout Re(s)>1. -/
theorem hasDerivAt_characterEulerLog [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    HasDerivAt (characterEulerLog χ) (logDeriv χ.LFunction s) s := by
  have hab := LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x:=1) (fun x hx => coeff_summable χ (s:=(x:ℂ)) hx)
  have hlt : LSeries.abscissaOfAbsConv (fun n => χ n*logZetaCoeff n) < s.re := hab.trans_lt (by exact_mod_cast hs)
  have hc : ContinuousAt (characterEulerLog χ) s := (LSeries_hasDerivAt hlt).continuousAt
  have hdiff := DirichletCharacter.differentiableAt_LFunction χ (s:=s) (.inl (fun he => by simp [he] at hs))
  apply hasDerivAt_logarithm_of_eventually_exp_eq hc hdiff.hasDerivAt
  have ho : IsOpen {w : ℂ | 1<w.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [ho.mem_nhds hs] with w hw using exp_characterEulerLog χ hw

set_option maxHeartbeats 800000 in
/-- A sharp real-axis majorant for every character Euler logarithm on Re(s) ≥ a > 1. -/
theorem norm_characterEulerLog_le_log_zeta (χ : DirichletCharacter ℂ q) {a : ℝ} (ha : 1<a) {s : ℂ}
    (hs : a≤s.re) : ‖characterEulerLog χ s‖ ≤ Real.log ‖riemannZeta (a:ℂ)‖ := by
  have hA := lSeriesSummable_logZetaCoeff (s:=(a:ℂ)) ha
  let f (n : ℕ) := χ n*logZetaCoeff n
  have hχ : LSeriesSummable f (a:ℂ) := coeff_summable χ (s:=(a:ℂ)) ha
  change ‖LSeries f s‖ ≤ _
  refine (norm_LSeries_le_tsum_norm_of_re_ge hχ hs).trans ?_
  have hsum : (∑' n, ‖LSeries.term f (a:ℂ) n‖) ≤ (∑' n, ‖LSeries.term logZetaCoeff (a:ℂ) n‖) :=
    hχ.norm.tsum_le_tsum (fun n => LSeries.norm_term_le (f:=f) (g:=logZetaCoeff) (a:ℂ) (coeff_bound χ n)) hA.norm
  apply hsum.trans_eq
  rw [←logZeta_re_eq_log_norm (s:=(a:ℂ)) ha,logZeta_eq_LSeries (s:=(a:ℂ)) ha,LSeries,Complex.re_tsum hA]
  exact tsum_congr fun n => (congrArg Complex.re (Complex.eq_coe_norm_of_nonneg
    (LSeries.term_nonneg (logZetaCoeff_nonneg n) a))).symm

/-- In Re(s) ≥ 2 the normalized Euler logarithm agrees with the principal logarithm
of the value, and has norm at most log 2. -/
theorem characterEulerLog_eq_principal_of_two_le [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 2≤s.re) :
    characterEulerLog χ s=Complex.log (χ.LFunction s) ∧ ‖characterEulerLog χ s‖≤Real.log 2 := by
  have h := norm_characterEulerLog_le_log_zeta χ (a:=2) (by norm_num) hs
  have hζ := norm_logZeta_le_log_one_add_inv (s:=(2:ℂ)) (δ:=1) (by norm_num) (by norm_num)
  have hre := Complex.re_le_norm (logZeta 2)
  rw [logZeta_re_eq_log_norm (by norm_num : 1<(2:ℂ).re)] at hre
  norm_num at hζ
  have hb := h.trans (hre.trans hζ)
  have him := (Complex.abs_im_le_norm (characterEulerLog χ s)).trans_lt (hb.trans_lt (show Real.log 2<Real.pi by linarith [Real.log_two_lt_d9,Real.two_le_pi]))
  refine ⟨?_,hb⟩
  rw [←exp_characterEulerLog χ (by linarith)]
  exact (Complex.log_exp (abs_lt.mp him).1 (abs_lt.mp him).2.le).symm

end AnalyticNumberTheory.DirichletLFunctions
