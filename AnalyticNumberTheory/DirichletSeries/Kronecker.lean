import AnalyticNumberTheory.DirichletSeries.WeightedFrequency
import AnalyticNumberTheory.DirichletSeries.FrequencyConvergence

/-! # Kronecker's necessary condition for convergence at a complex point -/

noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace AnalyticNumberTheory.DirichletSeries.DirichletFrequency

variable {F : DirichletFrequency} {a : ℕ → ℂ} {s z : ℂ} {u v M : ℝ}

private theorem exp_weight_variation (hz : 0 < z.re) (u v : ℝ) :
    (∫ t in u..v, ‖Complex.exp (z*t) * z‖) =
      (Real.exp (z.re*v) - Real.exp (z.re*u)) * (‖z‖/z.re) := by
  have h : (∫ t in u..v, Real.exp (z.re*t) * z.re) =
      Real.exp (z.re*v) - Real.exp (z.re*u) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => Real.exp (z.re*t))
    · intro t _
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul z.re).exp
    · exact (by fun_prop : Continuous (fun t : ℝ => Real.exp (z.re*t) * z.re)).intervalIntegrable _ _
  simp only [norm_mul,Complex.norm_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  rw [← h,intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const]
  field_simp

/-- If the summatory function stays within M of a constant on a window, its
increments at a point to the left admit an explicit exponential bound. -/
theorem norm_summatory_sub_le_of_close_to_const (hz : 0 < z.re)
    (huv : u ≤ v) (hM : 0 ≤ M) {L : ℂ}
    (h : ∀ t ∈ Icc u v, ‖F.summatory a s t - L‖ ≤ M) :
    ‖F.summatory a (s-z) v - F.summatory a (s-z) u‖ ≤
      M * (2 + ‖z‖/z.re) * Real.exp (z.re*v) := by
  have hw (t : ℝ) : HasDerivAt (fun y : ℝ => Complex.exp (z*y))
      (Complex.exp (z*t)*z) t := by
    simpa only [mul_one] using (((hasDerivAt_id' (t:ℂ)).const_mul z).cexp).comp_ofReal
  have H := F.norm_summatory_weight_sub_integral a s huv
    (G := fun _ => L) (g := fun _ => 0) (w := fun t => Complex.exp (z*t))
    (d := fun t => Complex.exp (z*t)*z) (fun t _ => hasDerivAt_const t L)
    continuousOn_const (fun t _ => hw t) (by fun_prop) h
  have he (n : ℕ) : a n * Complex.exp (-s*F n) * Complex.exp (z*F n) =
      a n * Complex.exp (-(s-z)*F n) := by
    rw [mul_assoc,← Complex.exp_add,show -s*(F n:ℂ)+z*F n = -(s-z)*F n by ring]
  rw [exp_weight_variation hz] at H
  simp only [he,zero_mul,intervalIntegral.integral_zero,sub_zero,norm_exp,mul_re,ofReal_re,
    ofReal_im,mul_zero] at H
  rw [Finset.sum_Ico_eq_sub _ (F.monotone_count huv)] at H
  refine H.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hM
  have hle := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huv hz.le)
  nlinarith only [hle,mul_nonneg (Real.exp_pos (z.re*u)).le (div_nonneg (norm_nonneg z) hz.le)]

/-- Kronecker's lemma for complex shifts: at any point strictly to the left of
a convergence point, the partial sums are little-o of the corresponding
exponential. Both the base point and the displacement may be nonreal. -/
theorem ConvergesAt.tendsto_summatory_div_exp (hc : F.ConvergesAt a s) (hz : 0 < z.re) :
    Tendsto (fun v : ℝ => ‖F.summatory a (s-z) v‖ / Real.exp (z.re*v)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K := 2 + ‖z‖/z.re
  have hk : 0 < K := by unfold K; positivity
  let M := (ε/2)/K
  have hm : 0 < M := by unfold M; positivity
  have ht := (F.tendsto_summatory_iff a s _).mpr hc.tendsto
  obtain ⟨u,hu⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp ht) M hm)
  have hp : Tendsto (fun v : ℝ => ‖F.summatory a (s-z) u‖ / Real.exp (z.re*v)) atTop (𝓝 0) :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hz)).const_div_atTop _
  filter_upwards [eventually_ge_atTop u,hp.eventually (gt_mem_nhds (half_pos hε))] with v hv hb
  have hi := norm_summatory_sub_le_of_close_to_const (a := a) (F := F) (s := s)
    (L := F.sum a s) hz hv hm.le (fun t ht => by simpa [dist_eq_norm] using (hu t ht.1).le)
  have he : M * (2+‖z‖/z.re) = ε/2 := div_mul_cancel₀ _ hk.ne'
  rw [he] at hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hnorm := norm_le_norm_sub_add (F.summatory a (s-z) v) (F.summatory a (s-z) u)
  calc
    _ ≤ (ε/2 * Real.exp (z.re*v) + ‖F.summatory a (s-z) u‖) / Real.exp (z.re*v) :=
      div_le_div_of_nonneg_right (hnorm.trans (add_le_add_left hi _)) (Real.exp_pos _).le
    _ < ε := by
      rw [add_div,mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
      exact (add_lt_add_right hb _).trans_eq (add_halves ε)

/-- Normalization by the last included frequency gives the same limit for
ordered prefixes, even when consecutive frequencies have large gaps. -/
theorem ConvergesAt.tendsto_partialSum_div_exp (hc : F.ConvergesAt a s) (hz : 0 < z.re) :
    Tendsto (fun n : ℕ => ‖F.partialSum a (s-z) (n+1)‖ / Real.exp (z.re*F n))
      atTop (𝓝 0) := by
  simpa only [Function.comp_def,summatory,count_exponent] using
    (hc.tendsto_summatory_div_exp hz).comp F.tendsto_atTop

/-- For a convergence point in the positive half-plane the unweighted coefficient
sums are little-o of the exponential at its real part. -/
theorem ConvergesAt.tendsto_coeff_sum_div_exp (hc : F.ConvergesAt a s) (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => ‖∑ k ∈ Finset.range (n+1), a k‖ / Real.exp (s.re*F n))
      atTop (𝓝 0) := by
  simpa [partialSum] using hc.tendsto_partialSum_div_exp hs

end AnalyticNumberTheory.DirichletSeries.DirichletFrequency
