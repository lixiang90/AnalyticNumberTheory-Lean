import AnalyticNumberTheory.RiemannZeta.HurwitzSubtractedKernel
import AnalyticNumberTheory.RiemannZeta.HurwitzRegularPart

/-! # Mellin representation of the entire regular Hurwitz part on Re s > 0 -/

noncomputable section
open Complex Real Set Filter MeasureTheory HurwitzZeta Asymptotics
open scoped Topology
namespace AnalyticNumberTheory.RiemannZeta

/-- The geometric kernel regularized at the origin by an exponentially decaying
multiple of its reciprocal pole. -/
def hurwitzExponentialMellinKernel (a t : ℝ) : ℂ :=
  hurwitzMellinKernel a t-(Real.exp (-t):ℂ)/(t:ℂ)

private theorem kernel_properties {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) {s : ℂ} (hs : 0<s.re) :
    MellinConvergent (hurwitzExponentialMellinKernel a) s ∧
      DifferentiableAt ℂ (mellin (hurwitzExponentialMellinKernel a)) s := by
  let E (t : ℝ) := (Real.exp (-t):ℂ)/(t:ℂ)
  have hloc : LocallyIntegrableOn (hurwitzExponentialMellinKernel a) (Ioi 0) := by
    apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
    intro t ht
    have hc := (differentiableAt_hurwitzMellinKernel a (show 0<(t:ℂ).re from ht)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt
    exact (hc.sub ((Complex.continuous_ofReal.comp (continuous_neg.rexp)).continuousAt.div
      Complex.continuous_ofReal.continuousAt (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)))).continuousWithinAt
  have hE : E =O[atTop] fun t => Real.exp (-a*t) := by
    refine isBigO_iff.mpr ⟨1,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    have ht₀ : 0<t := zero_lt_one.trans_le ht
    simp only [E,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg ht₀.le,one_mul]
    apply (div_le_self (Real.exp_pos _).le ht).trans
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) ht₀.le]
  have htop := (hurwitzMellinKernel_isBigO_atTop a).sub hE
  have hbot : hurwitzExponentialMellinKernel a =O[𝓝[>] 0] fun t : ℝ => t^(-(0:ℝ)) := by
    refine isBigO_iff.mpr ⟨2,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
    have hB := norm_hurwitzMellinKernel_sub_inv_le_one ⟨ha.1.le,ha.2⟩ ht
    have hpos : 0≤1-Real.exp (-t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))
    have hreal : ‖((1-Real.exp (-t))/t:ℝ)‖≤1 := by
      rw [Real.norm_of_nonneg (div_nonneg hpos ht.le),div_le_one ht]
      linarith [Real.add_one_le_exp (-t)]
    have he : hurwitzExponentialMellinKernel a t=(hurwitzMellinKernel a t-(t:ℂ)⁻¹)+
        (((1-Real.exp (-t))/t:ℝ):ℂ) := by unfold hurwitzExponentialMellinKernel;push_cast;ring
    rw [he,neg_zero,Real.rpow_zero,norm_one,mul_one]
    exact (norm_add_le ..).trans (by rw [Complex.norm_real];linarith only [hB,hreal])
  exact ⟨mellinConvergent_of_isBigO_rpow_exp ha.1 hloc htop hbot hs,
    mellin_differentiableAt_of_isBigO_rpow_exp ha.1 hloc htop hbot hs⟩

private theorem mellin_right {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) {s : ℂ} (hs : 1<s.re) :
    mellin (hurwitzExponentialMellinKernel a) s=Complex.Gamma s*hurwitzZetaRegularPart a s := by
  have hpos : 0<(s-1).re := by simpa using sub_pos.mpr hs
  have hn : s≠1 := by intro e;subst s;norm_num at hs
  have he (t : ℝ) (ht : t∈Ioi (0:ℝ)) : (t:ℂ)^(s-1)*hurwitzExponentialMellinKernel a t=
      hurwitzMellinKernel a t*(t:ℂ)^(s-1)-(Real.exp (-t):ℂ)*(t:ℂ)^(s-1-1) := by
    rw [Complex.cpow_sub (s-1) 1 (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)),Complex.cpow_one,hurwitzExponentialMellinKernel]
    ring
  have H := mellin_hurwitzMellinKernel ha hs
  simp only [mellin,smul_eq_mul] at H ⊢
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_sub (integrable_hurwitzMellinKernel ha.1 hs)
    (Complex.GammaIntegral_convergent hpos)]
  have hΓ := Complex.Gamma_add_one (s-1) (sub_ne_zero.mpr hn)
  rw [sub_add_cancel] at hΓ
  rw [show (∫ t in Ioi (0:ℝ),(Real.exp (-t):ℂ)*(t:ℂ)^(s-1-1))=Complex.Gamma (s-1) from
    (Complex.Gamma_eq_integral hpos).symm]
  simp only [mul_comm (hurwitzMellinKernel a _) _]
  rw [H,hurwitzZeta_eq_pole_add_regularPart a hn,hΓ]
  field_simp [sub_ne_zero.mpr hn];ring

/-- The Mellin integral of K_a(t) - exp(-t)/t converges absolutely for Re s > 0
and equals Γ(s) times the regular part of Hurwitz zeta throughout that half-plane. -/
theorem hurwitzZetaRegularPart_exponential_mellin {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) {s : ℂ} (hs : 0<s.re) :
    MellinConvergent (hurwitzExponentialMellinKernel a) s ∧
      mellin (hurwitzExponentialMellinKernel a) s=Complex.Gamma s*hurwitzZetaRegularPart a s := by
  refine ⟨(kernel_properties ha hs).1,?_⟩
  let U := {z : ℂ | 0<z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hL : AnalyticOnNhd ℂ (mellin (hurwitzExponentialMellinKernel a)) U :=
    (show DifferentiableOn ℂ _ U from fun z hz => (kernel_properties ha hz).2.differentiableWithinAt).analyticOnNhd hU
  have hR : AnalyticOnNhd ℂ (fun z : ℂ => Complex.Gamma z*hurwitzZetaRegularPart a z) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hΓ := Complex.differentiableAt_Gamma z (fun n e => by
      rw [e] at hz;change 0<(-(n:ℂ)).re at hz;simp at hz;exact (Nat.cast_nonneg (α:=ℝ) n).not_gt hz)
    exact (hΓ.mul (differentiable_hurwitzZetaRegularPart a z)).differentiableWithinAt
  have ho : IsOpen {z : ℂ | 1<z.re} := isOpen_lt continuous_const Complex.continuous_re
  apply hL.eqOn_of_preconnected_of_eventuallyEq hR (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ)∈U by change 0<(2:ℂ).re;norm_num) _ hs
  exact eventually_of_mem (ho.mem_nhds (show 1<(2:ℂ).re by norm_num)) fun z hz => mellin_right ha hz

end AnalyticNumberTheory.RiemannZeta
