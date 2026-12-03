import AnalyticNumberTheory.RiemannZeta.HurwitzBernoulliRemainder

/-! # The Bernoulli integral at the singular lower endpoint of a Hurwitz strip -/

noncomputable section
open Set Real Complex Filter MeasureTheory
open scoped Topology
open AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.RiemannZeta

/-- The finite piece obtained by translating the power singularity to zero. -/
def hurwitzBernoulliHead (k : ℕ) (a : ℝ) (s : ℂ) : ℂ :=
  ∫ t : ℝ in 0..a, (bernoulliKernel k (t-a):ℂ)*(t:ℂ)^(-(s+k))

/-- The head integral is absolutely convergent at zero on Re s < 1-k. -/
theorem intervalIntegrable_hurwitzBernoulliHead (k : ℕ) {a : ℝ} (ha : 0<a)
    {s : ℂ} (hs : s.re+k<1) :
    IntervalIntegrable (fun t : ℝ => (bernoulliKernel k (t-a):ℂ)*(t:ℂ)^(-(s+k))) volume 0 a := by
  have hi : IntervalIntegrable (fun t : ℝ => (t:ℂ)^(-(s+k))) volume 0 a :=
    intervalIntegral.intervalIntegrable_cpow' (by simpa using neg_lt_neg hs)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le] at hi ⊢
  obtain ⟨M,_,H⟩ := bernoulliKernel_bounded k
  have hm : Measurable (fun t : ℝ => (bernoulliKernel k (t-a):ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((((continuous_bernoulliFun k).measurable.comp
      measurable_fract).div_const _).comp (measurable_id.sub_const a))
  apply (hi.norm.const_mul M).mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards with t
  dsimp only [Pi.mul_apply]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (H (t-a)) (norm_nonneg _)

private theorem head_limit (k : ℕ) {a : ℝ} (ha : 0<a) {s : ℂ} (hs : s.re+k<1) :
    Tendsto (fun δ : ℝ => ∫ t in δ..a,(bernoulliKernel k (t-a):ℂ)*(t:ℂ)^(-(s+k)))
      (𝓝[>] 0) (𝓝 (hurwitzBernoulliHead k a s)) := by
  have hi := intervalIntegrable_hurwitzBernoulliHead k ha hs
  have hu : IntegrableOn (fun t : ℝ => (bernoulliKernel k (t-a):ℂ)*(t:ℂ)^(-(s+k))) (uIcc 0 a) := by
    rwa [uIcc_of_le ha.le,←intervalIntegrable_iff_integrableOn_Icc_of_le ha.le]
  have hf : Tendsto id (𝓝[>] (0:ℝ)) (𝓝[uIcc 0 a] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [Ioo_mem_nhdsGT ha] with δ hδ
    rw [uIcc_of_le ha.le];exact ⟨hδ.1.le,hδ.2.le⟩
  exact ((intervalIntegral.continuousOn_primitive_interval_left hu) 0 left_mem_uIcc).tendsto.comp hf

/-- At negative enough weights the lower endpoint contributes zero on integration by parts,
relating the finite heads of two successive orders. -/
theorem hurwitzBernoulliHead_parts {k : ℕ} (hk : 1≤k) {a : ℝ} (ha : 0<a) {s : ℂ} (hs : s.re+k<0) :
    hurwitzBernoulliHead k a s=(bernoulliKernel (k+1) 0:ℂ)*(a:ℂ)^(-(s+k))+
      (s+k)*hurwitzBernoulliHead (k+1) a s := by
  have he (j : ℕ) (δ : ℝ) :
      (∫ t in δ..a,(bernoulliKernel j (t-a):ℂ)*(t:ℂ)^(-(s+j)))=
      ∫ u in δ-a..0,hurwitzBernoulliIntegrand j a s u := by
    have H := intervalIntegral.integral_comp_sub_right (a:=δ) (b:=a) (hurwitzBernoulliIntegrand j a s) a
    simpa only [hurwitzBernoulliIntegrand,sub_add_cancel,sub_self] using H
  have hpow : Continuous (fun t : ℝ => (t:ℂ)^(-(s+k))) :=
    Complex.continuous_ofReal_cpow_const (by simpa using neg_pos.mpr hs)
  have hkernel : Continuous (fun t : ℝ => (bernoulliKernel (k+1) (t-a):ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_bernoulliKernel (by omega)).comp (continuous_id.sub continuous_const))
  have h₀ := ((hkernel.mul hpow).tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have hn : -(s+(k:ℂ))≠0 := by
    intro h;have e := congrArg Complex.re h;simp at e;linarith
  simp only [Pi.mul_apply,Complex.ofReal_zero,Complex.zero_cpow hn,mul_zero] at h₀
  have hlow := head_limit k ha (hs.trans zero_lt_one)
  have hhi := head_limit (k+1) ha (s:=s) (by push_cast;linarith)
  have H := (h₀.const_sub ((bernoulliKernel (k+1) 0:ℂ)*(a:ℂ)^(-(s+k)))).add (hhi.const_mul (s+k))
  rw [sub_zero] at H
  apply tendsto_nhds_unique hlow
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT ha] with δ hδ
  dsimp only [Pi.mul_apply]
  rw [he,he]
  have e := integral_hurwitzBernoulliIntegrand_parts hk (x:=δ-a) (y:=0) (a:=a)
    (by linarith [hδ.1]) (by linarith [hδ.2]) s
  simpa only [zero_add,sub_add_cancel] using e.symm

end AnalyticNumberTheory.RiemannZeta
