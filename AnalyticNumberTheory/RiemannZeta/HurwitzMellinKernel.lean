import AnalyticNumberTheory.AnalyticTools.Transforms
import Mathlib.NumberTheory.LSeries.HurwitzZeta

/-! # The geometric Mellin kernel of the real-shift Hurwitz zeta function -/

noncomputable section
open Set Real Complex HurwitzZeta MeasureTheory
open AnalyticNumberTheory.AnalyticTools
namespace AnalyticNumberTheory.RiemannZeta

/-- The exponential kernel whose Mellin transform is Γ(s)ζ(s,a). -/
def hurwitzMellinKernel (a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(a : ℂ)*z)/(1-Complex.exp (-z))

/-- On the positive ray the geometric kernel is the sum of its exponentials. -/
theorem hasSum_hurwitzMellinKernel (a : ℝ) {t : ℝ} (ht : 0<t) :
    HasSum (fun n : ℕ => (Real.exp (-((n : ℝ)+a)*t) : ℂ)) (hurwitzMellinKernel a t) := by
  have h := (hasSum_geometric_of_lt_one (Real.exp_pos (-t)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).mul_left (Real.exp (-a*t))
  have hg := Complex.hasSum_ofReal.mpr h
  have hk : ((Real.exp (-a*t)*((1-Real.exp (-t))⁻¹) : ℝ) : ℂ)=hurwitzMellinKernel a t := by
    simp only [hurwitzMellinKernel,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_sub,
      Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_exp,div_eq_mul_inv]
  rw [hk] at hg
  refine hg.congr_fun fun n => ?_
  rw [←Real.exp_nat_mul,←Real.exp_add]
  congr 2
  ring

/-- For 0 < a ≤ 1 and Re s > 1 the Mellin transform of
exp(-at)/(1-exp(-t)) equals Γ(s) times the Hurwitz zeta function. -/
theorem mellin_hurwitzMellinKernel {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) {s : ℂ} (hs : 1<s.re) :
    mellin (fun t : ℝ => hurwitzMellinKernel a t) s = Complex.Gamma s*hurwitzZeta a s := by
  have hsum : Summable fun n : ℕ => ‖(1 : ℂ)‖/((n : ℝ)+a)^s.re := by
    simpa only [norm_one,abs_of_nonneg (add_nonneg (Nat.cast_nonneg _) ha.1.le)] using (Real.summable_one_div_nat_add_rpow a s.re).mpr hs
  have h := mellin_tsum_exp_neg_mul_eq (a:=fun _ : ℕ => (1:ℂ)) (p:=fun n => (n:ℝ)+a)
    (fun n => Or.inr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) ha.1)) (zero_lt_one.trans hs)
    (fun t ht => by simpa only [one_mul] using hasSum_hurwitzMellinKernel a ht) hsum
  rw [h,←(hasSum_hurwitzZeta_of_one_lt_re ⟨ha.1.le,ha.2⟩ hs).tsum_eq]
  simp only [Complex.ofReal_add,Complex.ofReal_natCast]

end AnalyticNumberTheory.RiemannZeta
