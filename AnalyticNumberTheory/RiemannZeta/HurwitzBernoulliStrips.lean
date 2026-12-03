import AnalyticNumberTheory.RiemannZeta.HurwitzBernoulliHead
import AnalyticNumberTheory.RiemannZeta.HurwitzEulerMaclaurin

/-! # Single Bernoulli integral for Hurwitz zeta on each open left strip -/

noncomputable section
open Set Real Complex Filter MeasureTheory Finset HurwitzZeta
open scoped Topology
open AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.RiemannZeta

private theorem head_one {a : ℝ} (ha : a∈Set.Ioc (0:ℝ) 1) {s : ℂ} (hs : s.re<0) :
    -s*hurwitzBernoulliHead 1 a s=(a:ℂ)^(1-s)/(s-1)+(1/2:ℂ)*(a:ℂ)^(-s) := by
  have hs₀ : s≠0 := by intro h;subst s;norm_num at hs
  have hs₁ : s≠1 := by intro h;subst s;norm_num at hs
  have hpow : -1<(-s).re := by simp;linarith
  have hpow' : -1<(-(s+1)).re := by simp;linarith
  have he : hurwitzBernoulliHead 1 a s=∫ t : ℝ in 0..a,
      (t:ℂ)^(-s)+(1/2-(a:ℂ))*(t:ℂ)^(-(s+1)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le ha.1.le
    intro t ht
    have hm : t-a∈Set.Ico ((-1:ℤ):ℝ) (((-1:ℤ):ℝ)+1) := by
      norm_num;constructor <;> linarith [ht.1,ht.2,ha.2]
    have h₁ : bernoulliKernel 1 (t-a) = t-a+1/2 := by rw [bernoulliKernel_one,sawtooth_eq_on_Ico hm];norm_num;ring
    have hmul := Complex.cpow_add (-(s+1)) 1 (Complex.ofReal_ne_zero.mpr ht.1.ne')
    rw [Complex.cpow_one,show -(s+1)+1= -s by ring] at hmul
    dsimp only [Nat.cast_one]
    rw [h₁,hmul];push_cast;ring
  rw [he,intervalIntegral.integral_add (intervalIntegral.intervalIntegrable_cpow' hpow)
    ((intervalIntegral.intervalIntegrable_cpow' hpow').const_mul _),intervalIntegral.integral_const_mul,
    integral_cpow (Or.inl hpow),integral_cpow (Or.inl hpow'),
    show -s+1=1-s by ring,show -(s+1)+1= -s by ring]
  simp only [Complex.ofReal_zero,Complex.zero_cpow (sub_ne_zero.mpr hs₁.symm),
    Complex.zero_cpow (neg_ne_zero.mpr hs₀),sub_zero]
  have hp : (a:ℂ)^(1-s)=(a:ℂ)^(-s)*(a:ℂ) := by
    rw [show 1-s= -s+1 by ring,Complex.cpow_add (-s) 1 (Complex.ofReal_ne_zero.mpr ha.1.ne'),Complex.cpow_one]
  rw [hp,show 1-s= -(s-1) by ring,div_neg]
  field_simp [hs₀,sub_ne_zero.mpr hs₁,sub_ne_zero.mpr hs₁.symm]
  ring

private theorem neg_head_eq (m : ℕ) {a : ℝ} (ha : a∈Set.Ioc (0:ℝ) 1) {s : ℂ}
    (hs : s.re+((m+1:ℕ):ℝ)<1) :
    -(ascPochhammer ℂ (m+1)).eval s*hurwitzBernoulliHead (m+1) a s =
      (a:ℂ)^(-s)+(a:ℂ)^(1-s)/(s-1)+∑ j ∈ range (m+1),hurwitzEulerMaclaurinTerm j a 0 s := by
  induction m with
  | zero =>
    have h := head_one ha (s:=s) (by push_cast at hs;linarith)
    have hb : bernoulliKernel 1 0= -1/2 := by norm_num [sawtooth]
    simp only [zero_add,sum_range_one,ascPochhammer_succ_eval,ascPochhammer_zero,Polynomial.eval_one,
      Nat.cast_zero,add_zero,one_mul,hurwitzEulerMaclaurinTerm,hb,Complex.ofReal_div,Complex.ofReal_neg,
      Complex.ofReal_one,Complex.ofReal_ofNat] at *
    linear_combination h
  | succ m ih =>
    have hσ : s.re+((m+1:ℕ):ℝ)<0 := by push_cast at hs ⊢;linarith
    have H := ih (hσ.trans zero_lt_one)
    rw [hurwitzBernoulliHead_parts (k:=m+1) (by omega) ha.1 hσ] at H
    rw [sum_range_succ,ascPochhammer_succ_eval,hurwitzEulerMaclaurinTerm]
    simp only [zero_add]
    linear_combination H

/-- In -k < Re s < 1-k all finite endpoint corrections cancel against the integral
from the power singularity to the first positive shifted lattice point. -/
theorem hurwitzZeta_eq_bernoulli_strip {a : ℝ} (ha : a∈Set.Ioc (0:ℝ) 1)
    {k : ℕ} (hk : 1≤k) {s : ℂ} (hl : 0<s.re+k) (hr : s.re+k<1) :
    hurwitzZeta a s= -(ascPochhammer ℂ k).eval s*
      (hurwitzBernoulliHead k a s+hurwitzBernoulliRemainder k a 0 s) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have hs₁ : s≠1 := by intro h;subst s;norm_num at hr;linarith [Nat.cast_nonneg (α:=ℝ) m]
  rw [hurwitzZeta_eulerMaclaurin_all_orders ha le_rfl hk (by linarith only [hl]) hs₁,hurwitzEulerMaclaurinExpansion]
  simp only [Nat.floor_zero,Finset.Icc_self,Finset.sum_singleton,Nat.cast_zero,zero_add]
  linear_combination -(neg_head_eq m ha hr)

/-- The single improper integral from zero to infinity represents Hurwitz zeta in the strip
-k < Re s < 1-k with multiplier minus the rising factorial (s)_k. -/
theorem tendsto_hurwitzZeta_bernoulliIntegral {a : ℝ} (ha : a∈Set.Ioc (0:ℝ) 1)
    {k : ℕ} (hk : 1≤k) {s : ℂ} (hl : 0<s.re+k) (hr : s.re+k<1) :
    Tendsto (fun Y : ℝ => -(ascPochhammer ℂ k).eval s*
      ∫ t in 0..Y,(bernoulliKernel k (t-a):ℂ)*(t:ℂ)^(-(s+k))) atTop (𝓝 (hurwitzZeta a s)) := by
  let g := fun t : ℝ => (bernoulliKernel k (t-a):ℂ)*(t:ℂ)^(-(s+k))
  have hx : 0<0+a := by simpa using ha.1
  have H := (tendsto_hurwitzBernoulliRemainder hk hx hl).comp (show Tendsto (fun t : ℝ => t-a) atTop atTop by exact tendsto_atTop_add_const_right _ (-a) tendsto_id)
  rw [hurwitzZeta_eq_bernoulli_strip ha hk hl hr]
  apply Filter.Tendsto.const_mul
  apply (H.const_add (hurwitzBernoulliHead k a s)).congr'
  filter_upwards [eventually_ge_atTop a] with Y hY
  have htail : (∫ t in a..Y,g t)=∫ u in (0:ℝ)..Y-a,hurwitzBernoulliIntegrand k a s u := by
    simpa only [g,hurwitzBernoulliIntegrand,sub_add_cancel,sub_self] using
      intervalIntegral.integral_comp_sub_right (a:=a) (b:=Y) (hurwitzBernoulliIntegrand k a s) a
  have hi : IntervalIntegrable g volume a Y := by
    have hi' : IntervalIntegrable (hurwitzBernoulliIntegrand k a s) volume 0 (Y-a) :=
      intervalIntegrable_bernoulliKernel_mul_complex k (sub_nonneg.mpr hY)
        (fun t ht => (cpow_shift_hasDerivAt (a:=a) (t:=t) (add_pos_of_nonneg_of_pos ht.1 ha.1)
          (-(s+k))).continuousAt.continuousWithinAt)
    have he := hi'.comp_sub_right a
    simpa only [g,hurwitzBernoulliIntegrand,zero_add,sub_add_cancel] using he
  change (∫ t in (0:ℝ)..a,g t)+(∫ t in (0:ℝ)..Y-a,hurwitzBernoulliIntegrand k a s t)=∫ t in 0..Y,g t
  rw [←htail,intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_hurwitzBernoulliHead k ha.1 hr) hi]

/-- On the strip -2 < Re s < -1 the continuous second Bernoulli function gives
the integral used to obtain the two Fourier series of the functional equation. -/
theorem tendsto_hurwitzZeta_secondBernoulliIntegral {a : ℝ} (ha : a∈Set.Ioc (0:ℝ) 1)
    {s : ℂ} (hl : -2<s.re) (hr : s.re< -1) :
    Tendsto (fun Y : ℝ => -(s*(s+1))*
      ∫ t in 0..Y,(bernoulliKernel 2 (t-a):ℂ)*(t:ℂ)^(-(s+2))) atTop (𝓝 (hurwitzZeta a s)) := by
  have H := tendsto_hurwitzZeta_bernoulliIntegral ha (k:=2) (by decide) (s:=s)
    (by push_cast;linarith) (by push_cast;linarith)
  simpa [show (2:ℕ)=1+1 by decide,ascPochhammer_succ_eval] using H

end AnalyticNumberTheory.RiemannZeta
