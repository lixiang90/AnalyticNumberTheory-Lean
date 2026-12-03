import AnalyticNumberTheory.RiemannZeta.GeneralizedStieltjesConstants
import AnalyticNumberTheory.RiemannZeta.HurwitzBernoulliValues
import AnalyticNumberTheory.AnalyticTools.ShiftedHarmonicRemainder

/-! # The exponential generating sum and the digamma reflection of Stieltjes constants -/

noncomputable section
open Complex Real Filter Set Finset HurwitzZeta
open scoped Topology
open AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.AnalyticTools.Gamma
namespace AnalyticNumberTheory.RiemannZeta

/-- Summing all generalized Stieltjes constants with the factorial denominator
evaluates the entire regular part at zero. -/
theorem hasSum_generalizedStieltjes_div_factorial {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) :
    HasSum (fun m : ℕ => generalizedStieltjesConstant a m/(m.factorial:ℝ)) (3/2-a) := by
  have H := hasSum_hurwitzStieltjesExpansion (a:UnitAddCircle) 0
  have hz := hurwitzZeta_eq_pole_add_regularPart (a:UnitAddCircle) (s:=0) (by norm_num)
  rw [hurwitzZeta_at_zero ha] at hz
  have he : hurwitzZetaRegularPart a 0=((3/2-a:ℝ):ℂ) := by push_cast;linear_combination -hz
  rw [he] at H
  apply Complex.hasSum_ofReal.mp
  apply H.congr_fun
  intro m
  have hm : (-1:ℂ)^m*(-1)^m=1 := by rw [←mul_pow];simp
  push_cast;rw [zero_sub]
  linear_combination -(generalizedStieltjesConstant a m:ℂ)/(m.factorial:ℂ)*hm

/-- The unshifted zeroth Stieltjes constant is Euler's constant. -/
theorem generalizedStieltjesConstant_unshifted_zero :
    generalizedStieltjesConstant (0:UnitAddCircle) 0=Real.eulerMascheroniConstant := by
  simp [generalizedStieltjesConstant,hurwitzZetaRegularPart_zero]

/-- The zeroth generalized Stieltjes constant is minus the logarithmic derivative
of the gamma function at the shift. -/
theorem generalizedStieltjesConstant_zero_eq_neg_digamma {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) :
    generalizedStieltjesConstant a 0= -realDigamma a := by
  have ht : Tendsto (fun N : ℕ => (N:ℝ)+a) atTop atTop := tendsto_atTop_add_const_right atTop a tendsto_natCast_atTop_atTop
  have h₁ := ((tendsto_stieltjesCutoff ha 0).add_const (realDigamma a)).abs
  have h₂ : Tendsto (fun N : ℕ => 4/((N:ℝ)+a)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have hev : ∀ᶠ N : ℕ in atTop,|stieltjesCutoff a 0 N+realDigamma a|≤4/((N:ℝ)+a) := by
    filter_upwards [ht (eventually_ge_atTop 2)] with N hN
    have h := shifted_harmonic_floor_remainder ha hN
    simpa only [stieltjesCutoff,zero_add,pow_zero,zero_add,pow_one,Nat.cast_zero,div_one,
      add_sub_cancel_right,Nat.floor_natCast,Nat.range_succ_eq_Icc_zero] using h
  have hh := abs_nonpos_iff.mp (le_of_tendsto_of_tendsto h₁ h₂ hev)
  linarith

/-- Digamma reflection gives the cotangent difference of the finite parts at
the complementary shifts a and 1-a. -/
theorem generalizedStieltjesConstant_zero_reflection {a : ℝ} (ha : a∈Ioo (0:ℝ) 1) :
    generalizedStieltjesConstant a 0-generalizedStieltjesConstant (1-a:ℝ) 0=π*Real.cot (π*a) := by
  have hcomp : 1-a∈Ioc (0:ℝ) 1 := ⟨sub_pos.mpr ha.2,by linarith [ha.1]⟩
  have hn (n : ℤ) : (a:ℂ)≠(n:ℂ) := by
    intro h
    have hr : a=(n:ℝ) := by exact_mod_cast h
    have hn₀ : (0:ℤ)<n := by exact_mod_cast (hr ▸ ha.1)
    have hn₁ : n<(1:ℤ) := by exact_mod_cast (hr ▸ ha.2)
    omega
  have hp {x : ℝ} (hx : 0<x) (n : ℕ) : x≠ -(n:ℝ) := ne_of_gt (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have H := AnalyticNumberTheory.AnalyticTools.Gamma.digamma_one_sub hn
  rw [←Complex.ofReal_one,←Complex.ofReal_sub,digamma_ofReal (hp hcomp.1),digamma_ofReal (hp ha.1),
    ←Complex.ofReal_mul,←Complex.ofReal_cot,←Complex.ofReal_mul,←Complex.ofReal_add] at H
  rw [generalizedStieltjesConstant_zero_eq_neg_digamma ⟨ha.1,ha.2.le⟩,generalizedStieltjesConstant_zero_eq_neg_digamma hcomp]
  linarith only [Complex.ofReal_injective H]

end AnalyticNumberTheory.RiemannZeta
