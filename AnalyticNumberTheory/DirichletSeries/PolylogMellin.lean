import AnalyticNumberTheory.DirichletSeries.Polylogarithm
import AnalyticNumberTheory.DirichletSeries.PolylogKernel

/-! # Mellin representation of the positive-index polylogarithm series -/

noncomputable section
open Complex Real Set MeasureTheory
open AnalyticNumberTheory.AnalyticTools
namespace AnalyticNumberTheory.DirichletSeries

/-- The geometric kernel on the positive ray has an absolutely convergent
exponential series for every z in the closed unit disk. -/
theorem hasSum_polylogMellinKernel {z : ℂ} (hz : ‖z‖≤1) {t : ℝ} (ht : 0<t) :
    HasSum (fun n : ℕ => z^(n+1)*(Real.exp (-((n+1:ℕ):ℝ)*t):ℂ)) (polylogMellinKernel z t) := by
  let v := z*Complex.exp (-(t:ℂ))
  have hv : ‖v‖<1 := by
    rw [show ‖v‖=‖z‖*Real.exp (-t) by simp [v,Complex.norm_exp]]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le hz).trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have h := (hasSum_geometric_of_norm_lt_one hv).mul_right v
  have he (n : ℕ) : v^n*v=z^(n+1)*(Real.exp (-((n+1:ℕ):ℝ)*t):ℂ) := by
    dsimp only [v]
    rw [←pow_succ,mul_pow,←Complex.exp_nat_mul,Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [show (1-v)⁻¹*v=polylogMellinKernel z t by rw [polylogMellinKernel,div_eq_inv_mul]] at h
  exact h.congr_fun fun n => (he n).symm

/-- For |z|<1 the Mellin integral equals Γ(s) Li_s(z) on the full right
half-plane, and its absolute integrability holds there. -/
theorem polylogarithm_mellin {z s : ℂ} (hz : ‖z‖<1) (hs : 0<s.re) :
    MellinConvergent (fun t : ℝ => polylogMellinKernel z t) s ∧
      mellin (fun t : ℝ => polylogMellinKernel z t) s=Complex.Gamma s*polylogarithm s z := by
  refine ⟨(polylogMellinKernel_properties (mem_polylogSlitPlane_of_norm_lt_one hz) hs).1,?_⟩
  have hm := summable_norm_polylogTerm s hz
  have hsum : Summable (fun n : ℕ => ‖z^(n+1)‖/((n+1:ℕ):ℝ)^s.re) := by
    apply hm.congr
    intro n
    rw [polylogTerm,norm_mul,Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n),Complex.neg_re,
      Real.rpow_neg (by positivity),div_eq_mul_inv]
  have h := mellin_tsum_exp_neg_mul_eq (a:=fun n : ℕ => z^(n+1)) (p:=fun n : ℕ => ((n+1:ℕ):ℝ))
    (fun n => Or.inr (by positivity)) hs (fun _ ht => hasSum_polylogMellinKernel hz.le ht) hsum
  rw [h,polylogarithm]
  congr 1
  apply tsum_congr
  intro n
  simp only [polylogTerm,Complex.ofReal_natCast,Complex.cpow_neg,div_eq_mul_inv]

end AnalyticNumberTheory.DirichletSeries
