import AnalyticNumberTheory.AnalyticTools.Gamma.Logarithm

/-! # Euler's limit for the logarithm of Gamma on the slit plane -/

noncomputable section
open Filter Complex Set
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.Gamma

/-- After shifting by one the logarithmic factors avoid the branch cut even for
real arguments strictly between zero and one. -/
theorem mem_slitPlane_one_add_div_nat_of_add_one {w : ℂ} (hw : w+1 ∈ slitPlane) (n : ℕ) :
    1 + w / (n+1) ∈ slitPlane := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  have he : (n:ℂ)+1 = ((n:ℝ)+1 : ℝ) := by push_cast; rfl
  rw [he, mem_slitPlane_iff, add_re, add_im, one_re, one_im, zero_add,
    div_ofReal_re, div_ofReal_im]
  rw [mem_slitPlane_iff, add_re, add_im, one_re, one_im, add_zero] at hw
  rcases hw with h|h
  · left
    rw [add_comm, ← neg_lt_iff_pos_add, lt_div_iff₀ hn]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · exact Or.inr (div_ne_zero h hn.ne')

/-- Holomorphy of the series with parameter shifted by one. -/
theorem differentiableOn_shifted_log_series :
    DifferentiableOn ℂ (fun s => ∑' n, reciprocalGammaLogTerm n (s-1)) slitPlane := by
  let D := (fun w : ℂ => w+1) ⁻¹' slitPlane
  have ho : IsOpen D := isOpen_slitPlane.preimage (continuous_id.add continuous_const)
  have hd (n : ℕ) : DifferentiableOn ℂ (reciprocalGammaLogTerm n) D := by
    have h : DifferentiableOn ℂ (fun s : ℂ => s/(n+1)) D :=
      (differentiable_id.div_const _).differentiableOn
    exact ((h.const_add 1).clog fun _ hw =>
      mem_slitPlane_one_add_div_nat_of_add_one hw n).sub h
  exact (differentiableOn_tsum_reciprocalGammaLogTerm ho hd).comp
    (differentiable_id.sub_const 1).differentiableOn
    (show MapsTo (fun s : ℂ => s-1) slitPlane D from fun s hs => by simpa [D])

/-- Shifted Weierstrass series for the normalized logarithm at every point of the slit plane. -/
theorem logGamma_eq_shifted_series {s : ℂ} (hs : s ∈ slitPlane) :
    logGamma s = -((Real.eulerMascheroniConstant:ℂ) * (s-1) +
      ∑' n, reciprocalGammaLogTerm n (s-1)) := by
  have hd : DifferentiableOn ℂ (fun z : ℂ => -((Real.eulerMascheroniConstant:ℂ) * (z-1) +
      ∑' n, reciprocalGammaLogTerm n (z-1))) slitPlane :=
    (((differentiable_const _).mul (differentiable_id.sub_const 1)).differentiableOn.add
      differentiableOn_shifted_log_series).neg
  refine eqOn_slitPlane_of_eqOn_real_gt_one analyticOnNhd_logGamma
    (hd.analyticOnNhd isOpen_slitPlane) (fun x hx => ?_) hs
  have hm : (x:ℂ)-1 ∈ slitPlane := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_mem_slitPlane]
    exact sub_pos.mpr hx
  have h := logGamma_add_one hm
  rw [sub_add_cancel] at h
  conv_rhs at h => lhs; unfold logGamma
  rw [h]
  abel

/-- Finite logarithmic Euler approximation indexed by the number of factors. -/
def logGammaEuler (N : ℕ) (s : ℂ) : ℂ :=
  (s-1) * (Real.log N : ℂ) - ∑ n ∈ Finset.range N, log (1 + (s-1) / (n+1))

/-- Separation of the harmonic correction from the absolutely convergent logarithmic sum. -/
theorem logGammaEuler_eq (N : ℕ) (s : ℂ) :
    logGammaEuler N s =
      -((((harmonic N : ℚ) : ℂ) - (Real.log N : ℂ)) * (s-1) +
        ∑ n ∈ Finset.range N, reciprocalGammaLogTerm n (s-1)) := by
  have hsum : (∑ n ∈ Finset.range N, (s-1) / (n+1)) = (s-1) * ((harmonic N : ℚ) : ℂ) := by
    unfold harmonic
    push_cast
    rw [Finset.mul_sum]
    simp [div_eq_mul_inv]
  simp only [logGammaEuler, reciprocalGammaLogTerm, Finset.sum_sub_distrib, hsum]
  ring

/-- Euler's logarithmic limit throughout the slit plane, with the principal logarithm
taken separately in each factor. -/
theorem tendsto_logGammaEuler {s : ℂ} (hs : s ∈ slitPlane) :
    Tendsto (fun N => logGammaEuler N s) atTop (𝓝 (logGamma s)) := by
  have hc : Tendsto (fun N : ℕ => ((harmonic N : ℚ) : ℂ) - (Real.log N : ℂ))
      atTop (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
    ((continuous_ofReal.tendsto _).comp Real.tendsto_harmonic_sub_log).congr fun _ =>
      ofReal_sub _ _
  rw [logGamma_eq_shifted_series hs]
  exact (((hc.mul_const (s-1)).add
    (summable_reciprocalGammaLogTerm (s-1)).hasSum.tendsto_sum_nat).neg).congr
      (fun N => (logGammaEuler_eq N s).symm)

end AnalyticNumberTheory.AnalyticTools.Gamma
