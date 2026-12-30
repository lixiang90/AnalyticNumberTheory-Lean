import AnalyticNumberTheory.AnalyticTools.Gamma.LogarithmSeries
import AnalyticNumberTheory.AnalyticTools.Gamma.InfiniteProducts

/-! # Normalization, derivative and translation of the logarithm of Gamma -/

noncomputable section
open Filter Complex Set
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.Gamma

/-- Exponentiating the normalized logarithm recovers Gamma without any branch correction. -/
theorem exp_logGamma {s : ℂ} (hs : s ∈ slitPlane) : exp (logGamma s) = Gamma s := by
  have he (n : ℕ) : exp (reciprocalGammaLogTerm n s) =
      (1+s/((n:ℂ)+1))*exp (-s/((n:ℂ)+1)) := by
    rw [reciprocalGammaLogTerm, sub_eq_add_neg, exp_add,
      exp_log (slitPlane_ne_zero (mem_slitPlane_one_add_div_nat hs n)), neg_div]
  rw [logGamma, exp_neg, exp_add, exp_add, exp_log (slitPlane_ne_zero hs),
    AnalyticNumberTheory.AnalyticTools.Gamma.cexp_tsum_eq_tprod
      (summable_reciprocalGammaLogTerm s)]
  simp_rw [he, ← inv_gamma_eq_weierstrass_tprod, inv_inv]

/-- The real part of the normalized logarithm is independent of the choice of branch. -/
theorem logGamma_re {s : ℂ} (hs : s ∈ slitPlane) :
    (logGamma s).re = Real.log ‖Gamma s‖ := by
  rw [← exp_logGamma hs, norm_exp, Real.log_exp]

/-- The derivative of the normalized logarithm is the digamma function. -/
theorem hasDerivAt_logGamma {s : ℂ} (hs : s ∈ slitPlane) :
    HasDerivAt logGamma (Complex.digamma s) s := by
  have hd := (differentiableOn_logGamma.differentiableAt (isOpen_slitPlane.mem_nhds hs)).hasDerivAt
  have hg : HasDerivAt Gamma (exp (logGamma s) * deriv logGamma s) s :=
    hd.cexp.congr_of_eventuallyEq (by
      filter_upwards [isOpen_slitPlane.mem_nhds hs] with z hz using (exp_logGamma hz).symm)
  rw [Complex.digamma_def, logDeriv_apply, hg.deriv, ← exp_logGamma hs,
    mul_div_cancel_left₀ _ (exp_ne_zero _)]
  exact hd

/-- On the positive ray this branch takes the real value log Γ(x). -/
theorem logGamma_ofReal {x : ℝ} (hx : 0 < x) :
    logGamma x = (Real.log (Real.Gamma x) : ℂ) := by
  have he (n : ℕ) : (reciprocalGammaLogTerm n (x:ℂ)).im = 0 := by
    have h : (x:ℂ)/(n+1) = ((x / ((n:ℝ)+1) : ℝ) : ℂ) := by push_cast; rfl
    rw [reciprocalGammaLogTerm, h, ← ofReal_one, ← ofReal_add,
      ← ofReal_log (by positivity), ← ofReal_sub, ofReal_im]
  have hi : (logGamma x).im = 0 := by
    rw [logGamma, ← ofReal_log hx.le, ← ofReal_mul, ← ofReal_add, neg_im, add_im,
      ofReal_im, im_tsum (summable_reciprocalGammaLogTerm _)]
    simp [he]
  rw [← Complex.log_exp (x := logGamma x) (by rw [hi]; exact neg_lt_zero.mpr Real.pi_pos)
      (by rw [hi]; exact Real.pi_pos.le),
    exp_logGamma (ofReal_mem_slitPlane.mpr hx), Gamma_ofReal, ofReal_log (Real.Gamma_pos_of_pos hx).le]

/-- Normalization at one. -/
@[simp] theorem logGamma_one : logGamma 1 = 0 := by
  simpa using logGamma_ofReal zero_lt_one

/-- Two functions holomorphic on the slit plane agree there if they agree on the real ray x > 1. -/
theorem eqOn_slitPlane_of_eqOn_real_gt_one {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f slitPlane) (hg : AnalyticOnNhd ℂ g slitPlane)
    (he : ∀ x : ℝ, 1 < x → f x = g x) : EqOn f g slitPlane := by
  have ht : Tendsto ofReal (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_ofReal.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Ioi (1:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using (show 1 < x from hx).ne'
  refine hf.eqOn_of_preconnected_of_frequently_eq hg
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    one_mem_slitPlane (ht.frequently (Eventually.frequently ?_))
  filter_upwards [self_mem_nhdsWithin] with x hx using he x hx

/-- Translation by one adds the principal logarithm of the argument exactly. -/
theorem logGamma_add_one {s : ℂ} (hs : s ∈ slitPlane) :
    logGamma (s+1) = logGamma s + log s := by
  have hmap : MapsTo (fun z : ℂ => z+1) slitPlane slitPlane := by
    intro z hz
    simpa [add_comm] using mem_slitPlane_one_add_div_nat hz 0
  have hL : DifferentiableOn ℂ (fun z : ℂ => logGamma (z+1)) slitPlane :=
    differentiableOn_logGamma.comp (differentiable_id.add_const _).differentiableOn hmap
  have hR : DifferentiableOn ℂ (fun z : ℂ => logGamma z + log z) slitPlane :=
    differentiableOn_logGamma.add (fun _ hz => (differentiableAt_log hz).differentiableWithinAt)
  refine eqOn_slitPlane_of_eqOn_real_gt_one (hL.analyticOnNhd isOpen_slitPlane)
    (hR.analyticOnNhd isOpen_slitPlane) (fun x hx => ?_) hs
  have h := zero_lt_one.trans hx
  rw [← ofReal_one, ← ofReal_add, logGamma_ofReal (by positivity), logGamma_ofReal h,
    Real.Gamma_add_one h.ne', Real.log_mul h.ne' (Real.Gamma_pos_of_pos h).ne',
    ofReal_add, ofReal_log h.le, add_comm]

end AnalyticNumberTheory.AnalyticTools.Gamma
