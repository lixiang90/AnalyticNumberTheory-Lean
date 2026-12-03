import AnalyticNumberTheory.AnalyticTools.LipschitzRegularPart
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.RingTheory.Polynomial.Pochhammer

/-! # Taylor coefficients of the regular Lipschitz lattice sum -/

noncomputable section
open Complex Real Filter Set
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools

/-- Termwise differentiation on a smaller disk raises the weight by one. -/
theorem hasDerivAt_lipschitzRegularPart (a : ℝ) {s z : ℂ} (hs : 1<s.re) (hz : ‖z‖<1) :
    HasDerivAt (lipschitzRegularPart a s) (-s*lipschitzRegularPart a (s+1) z) z := by
  obtain ⟨r,hzr,hr⟩ := exists_between hz
  let U := {w : ℂ | ‖w‖<r}
  have hU : IsOpen U := isOpen_lt continuous_norm continuous_const
  have h := Complex.hasSum_deriv_of_summable_norm (F:=fun n w => lipschitzRegularTerm a s w n)
    ((Real.summable_abs_int_rpow hs).mul_right ((1-r)^(-s.re)*Real.exp (π*|s.im|)))
    (fun n w (hw : w∈U) => (hasDerivAt_lipschitzRegularTerm a s (lt_trans hw hr) n).differentiableAt.differentiableWithinAt)
    hU (fun n w hw => norm_lipschitzRegularTerm_le a (zero_lt_one.trans hs).le hr (le_of_lt hw) n) hzr
  have hg := (analyticAt_lipschitzRegularPart a hs hz).differentiableAt.hasDerivAt
  have he (n : ℤ) := (hasDerivAt_lipschitzRegularTerm a s hz n).deriv
  simp_rw [he] at h
  change HasSum (fun n => -s*lipschitzRegularTerm a (s+1) z n) (deriv (lipschitzRegularPart a s) z) at h
  rw [←h.tsum_eq,tsum_mul_left] at hg
  exact hg

/-- Every spatial derivative of the regular lattice sum is a shifted sum
multiplied by a signed rising factorial. -/
theorem iteratedDeriv_lipschitzRegularPart (a : ℝ) {s : ℂ} (hs : 1<s.re) (k : ℕ)
    {z : ℂ} (hz : ‖z‖<1) :
    iteratedDeriv k (lipschitzRegularPart a s) z=
      (-1:ℂ)^k*(ascPochhammer ℂ k).eval s*lipschitzRegularPart a (s+k) z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have hk : 1<(s+k).re := by simp;linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hd := (hasDerivAt_lipschitzRegularPart a hk hz).const_mul ((-1:ℂ)^k*(ascPochhammer ℂ k).eval s)
    have hev : iteratedDeriv k (lipschitzRegularPart a s) =ᶠ[𝓝 z]
        (fun w => (-1:ℂ)^k*(ascPochhammer ℂ k).eval s*lipschitzRegularPart a (s+k) w) :=
      eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hz) fun w hw => ih hw
    rw [iteratedDeriv_succ,(hd.congr_of_eventuallyEq hev).deriv,ascPochhammer_succ_eval,pow_succ,Nat.cast_succ,
      show s+((k:ℂ)+1)=s+k+1 by ring]
    ring

/-- Taylor expansion about zero on the whole open unit disk. Its kth
coefficient is (-1)^k (s)_k/k! times the boundary value at weight s+k. -/
theorem hasSum_lipschitzRegularPart_taylor (a : ℝ) {s z : ℂ} (hs : 1<s.re) (hz : ‖z‖<1) :
    HasSum (fun k : ℕ => (-1:ℂ)^k*(ascPochhammer ℂ k).eval s/(k.factorial:ℂ)*
      lipschitzRegularPart a (s+k) 0*z^k) (lipschitzRegularPart a s z) := by
  have h (w : ℂ) (hw : w∈Metric.ball (0:ℂ) 1) :=
    (analyticAt_lipschitzRegularPart a hs (show ‖w‖<1 by simpa [Metric.mem_ball] using hw)).differentiableAt
  have H := Complex.hasSum_taylorSeries_on_ball (show DifferentiableOn ℂ _ (Metric.ball (0:ℂ) 1) from
    fun w hw => (h w hw).differentiableWithinAt) (show z∈Metric.ball (0:ℂ) 1 by simpa [Metric.mem_ball] using hz)
  apply H.congr_fun
  intro k
  rw [iteratedDeriv_lipschitzRegularPart a hs k (by norm_num)]
  simp only [sub_zero,smul_eq_mul]
  ring

end AnalyticNumberTheory.AnalyticTools
