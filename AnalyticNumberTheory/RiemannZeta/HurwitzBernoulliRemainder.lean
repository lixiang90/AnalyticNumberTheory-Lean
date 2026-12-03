import AnalyticNumberTheory.AnalyticTools.BoundedMellinTail
import AnalyticNumberTheory.AnalyticTools.Summation.BernoulliKernels
import AnalyticNumberTheory.RiemannZeta.AsymptoticsAndMeans

/-! # Absolute and improper Euler–Maclaurin tails for Hurwitz zeta -/

noncomputable section
open Set Complex Real Filter MeasureTheory
open scoped Topology
open AnalyticNumberTheory.AnalyticTools
open AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.RiemannZeta

/-- The order-k normalized periodic Bernoulli coefficient times the shifted Dirichlet power. -/
def hurwitzBernoulliIntegrand (k : ℕ) (a : ℝ) (s : ℂ) (u : ℝ) : ℂ :=
  (bernoulliKernel k u:ℂ)*((u+a:ℝ):ℂ)^(-(s+k))

/-- Each order has an absolutely integrable remainder on Re s > 1-k. -/
theorem hurwitzBernoulliTail_absolute (k : ℕ) {a x : ℝ} (hx : 0<x+a) {s : ℂ} (hs : 1<s.re+k) :
    IntegrableOn (hurwitzBernoulliIntegrand k a s) (Ioi x) ∧
    DifferentiableAt ℂ (fun z => ∫ u in Ioi x,hurwitzBernoulliIntegrand k a z u) s := by
  let f := fun u : ℝ => (bernoulliKernel k u:ℂ)
  have hm : Measurable f := Complex.continuous_ofReal.measurable.comp
    (((continuous_bernoulliFun k).measurable.comp measurable_fract).div_const _)
  obtain ⟨M,_,H⟩ := bernoulliKernel_bounded k
  have hb (u : ℝ) : ‖f u‖≤M := by simpa [f,Complex.norm_real,Real.norm_eq_abs] using H u
  have hg := shiftedMellinTail_of_bounded hx hm hb (s:=1-(s+k)) (by simpa using sub_neg.mpr hs)
  have he (w : ℂ) : 1-(w+k)-1= -(w+k) := by ring
  refine ⟨?_,?_⟩
  · unfold hurwitzBernoulliIntegrand
    simpa only [he,f] using hg.1
  · have hd : DifferentiableAt ℂ (fun w : ℂ => 1-(w+k)) s := by fun_prop
    simpa only [Function.comp_def,shiftedMellinTail,hurwitzBernoulliIntegrand,he,f] using hg.2.comp s hd

/-- One integration by parts defines the improper order-k tail up to Re s > -k. -/
def hurwitzBernoulliRemainder (k : ℕ) (a x : ℝ) (s : ℂ) : ℂ :=
  -(bernoulliKernel (k+1) x:ℂ)*((x+a:ℝ):ℂ)^(-(s+k))+
    (s+k)*∫ u in Ioi x,hurwitzBernoulliIntegrand (k+1) a s u

/-- The regularized tail is holomorphic on the larger half-plane, including points
where its original integral only converges as an improper integral. -/
theorem differentiableAt_hurwitzBernoulliRemainder (k : ℕ) {a x : ℝ} (hx : 0<x+a)
    {s : ℂ} (hs : 0<s.re+k) : DifferentiableAt ℂ (hurwitzBernoulliRemainder k a x) s := by
  have hb := Complex.ofReal_ne_zero.mpr hx.ne'
  have hpow : DifferentiableAt ℂ (fun z : ℂ => ((x+a:ℝ):ℂ)^(-(z+k))) s :=
    (differentiableAt_id.add_const (k:ℂ)).neg.const_cpow (c:=((x+a:ℝ):ℂ)) (Or.inl hb)
  have hi := (hurwitzBernoulliTail_absolute (k+1) hx (s:=s) (by push_cast;linarith)).2
  exact (hpow.const_mul _).add ((differentiableAt_id.add_const (k:ℂ)).mul hi)

/-- On a finite interval with positive shifted endpoints, differentiating the power and
integrating the periodic Bernoulli function raises the order of the kernel by one. -/
theorem integral_hurwitzBernoulliIntegrand_parts {k : ℕ} (hk : 1≤k) {a x y : ℝ} (hx : 0<x+a) (hxy : x≤y) (s : ℂ) :
    (∫ t in x..y,hurwitzBernoulliIntegrand k a s t) =
      ((bernoulliKernel (k+1) y:ℂ)*((y+a:ℝ):ℂ)^(-(s+k))-
       (bernoulliKernel (k+1) x:ℂ)*((x+a:ℝ):ℂ)^(-(s+k)))+
      (s+k)*∫ t in x..y,hurwitzBernoulliIntegrand (k+1) a s t := by
  let g (t : ℝ) : ℂ := ((t+a:ℝ):ℂ)^(-(s+k))
  let g' (t : ℝ) : ℂ := -(s+k)*((t+a:ℝ):ℂ)^(-(s+(k+1:ℕ)))
  have hg (t : ℝ) (ht : t∈Icc x y) : HasDerivAt g (g' t) t := by
    have H := cpow_shift_hasDerivAt (t:=t) (a:=a) (by linarith [ht.1]) (-(s+k))
    simpa only [g,g',show -(s+k)-1= -(s+(k+1:ℕ)) by push_cast;ring] using H
  have hg' : ContinuousOn g' (Icc x y) := by
    intro t ht
    exact (continuousAt_const.mul (cpow_shift_hasDerivAt (t:=t) (a:=a) (by linarith [ht.1])
      (-(s+(k+1:ℕ)))).continuousAt).continuousWithinAt
  have H := integral_bernoulliKernel_mul_complex hk hxy hg hg'
  have he : (fun t => (bernoulliKernel (k+1) t:ℂ)*g' t)=
      fun t => -(s+k)*hurwitzBernoulliIntegrand (k+1) a s t := by funext t;dsimp only [g',hurwitzBernoulliIntegrand];ring
  rw [he,intervalIntegral.integral_const_mul] at H
  dsimp only [g] at H
  unfold hurwitzBernoulliIntegrand at *
  linear_combination H

/-- For Re s > -k, finite interval integrals of the original order-k kernel converge
to the regularized expression as the right endpoint tends to infinity. -/
theorem tendsto_hurwitzBernoulliRemainder {k : ℕ} (hk : 1≤k) {a x : ℝ} (hx : 0<x+a)
    {s : ℂ} (hs : 0<s.re+k) :
    Tendsto (fun y => ∫ t in x..y,hurwitzBernoulliIntegrand k a s t) atTop
      (𝓝 (hurwitzBernoulliRemainder k a x s)) := by
  obtain ⟨M,_,hM⟩ := bernoulliKernel_bounded (k+1)
  have hpow : Tendsto (fun y : ℝ => (y+a)^(-(s.re+(k:ℝ)))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hs).comp (tendsto_atTop_add_const_right atTop a tendsto_id)
  have hbd : Tendsto (fun y : ℝ => (bernoulliKernel (k+1) y:ℂ)*((y+a:ℝ):ℂ)^(-(s+k)))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g:=fun y : ℝ => M*(y+a)^(-(s.re+(k:ℝ)))) (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [mul_zero] using hpow.const_mul M)
    filter_upwards [eventually_gt_atTop (-a)] with y hy
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0<y+a)]
    simp only [Complex.neg_re,Complex.add_re,Complex.natCast_re]
    apply mul_le_mul_of_nonneg_right (hM y)
    exact Real.rpow_nonneg (by linarith only [hy] : 0≤y+a) _
  have hI := intervalIntegral_tendsto_integral_Ioi x
    (hurwitzBernoulliTail_absolute (k+1) hx (s:=s) (by push_cast;linarith)).1 tendsto_id
  have H := (hbd.sub_const ((bernoulliKernel (k+1) x:ℂ)*((x+a:ℝ):ℂ)^(-(s+k)))).add (hI.const_mul (s+k))
  simp only [zero_sub,←neg_mul] at H
  exact H.congr' ((eventually_ge_atTop x).mono fun y hy => (integral_hurwitzBernoulliIntegrand_parts hk hx hy s).symm)

/-- Where the original tail is absolutely convergent, its Bochner integral equals the improper value. -/
theorem hurwitzBernoulliRemainder_eq_integral {k : ℕ} (hk : 1≤k) {a x : ℝ} (hx : 0<x+a)
    {s : ℂ} (hs : 1<s.re+k) :
    hurwitzBernoulliRemainder k a x s=∫ t in Ioi x,hurwitzBernoulliIntegrand k a s t :=
  tendsto_nhds_unique (tendsto_hurwitzBernoulliRemainder hk hx (zero_lt_one.trans hs))
    (intervalIntegral_tendsto_integral_Ioi x (hurwitzBernoulliTail_absolute k hx hs).1 tendsto_id)

end AnalyticNumberTheory.RiemannZeta
