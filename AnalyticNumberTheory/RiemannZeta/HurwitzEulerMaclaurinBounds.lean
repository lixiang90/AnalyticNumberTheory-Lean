import AnalyticNumberTheory.RiemannZeta.HurwitzEulerMaclaurin

/-! # Quantitative bounds for the all-order Hurwitz remainders -/

noncomputable section
open Set Complex Real MeasureTheory
open AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.RiemannZeta

/-- A uniform bound on the periodic Bernoulli coefficient gives the integral-test bound
for the absolute tail at order k. -/
theorem norm_hurwitzBernoulliTail_le (k : ℕ) {a x M : ℝ} (hx : 0<x+a)
    (hM : ∀ t, |bernoulliKernel k t|≤M) {s : ℂ} (hs : 1<s.re+k) :
    ‖∫ t in Ioi x,hurwitzBernoulliIntegrand k a s t‖≤M*((x+a)^(1-s.re-k)/(s.re+k-1)) := by
  let σ := s.re+(k:ℝ)
  have hσ : -σ < -1 := neg_lt_neg hs
  let τ := fun u : ℝ => u+a
  have hset : τ ⁻¹' Ioi (x+a)=Ioi x := by ext t;change (x+a<t+a) ↔ x<t;exact add_lt_add_iff_right a
  have hmp : MeasurePreserving τ volume volume := measurePreserving_add_right volume a
  have hi := (hmp.integrableOn_comp_preimage (measurableEmbedding_addRight a)).mpr (integrableOn_Ioi_rpow_of_lt hσ hx)
  rw [hset] at hi
  have he := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight a) (fun t : ℝ => t^(-σ)) (Ioi (x+a))
  rw [hset,integral_Ioi_rpow_of_lt hσ hx] at he
  have h := (hurwitzBernoulliTail_absolute k hx hs).1
  calc
    _ ≤ ∫ t in Ioi x,‖hurwitzBernoulliIntegrand k a s t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi x,M*(t+a)^(-σ) := by
      apply integral_mono_ae h.norm (hi.const_mul M)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x<t)
      have hp : 0<t+a := by linarith
      rw [hurwitzBernoulliIntegrand,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_cpow_eq_rpow_re_of_pos hp]
      exact mul_le_mul_of_nonneg_right (hM t) (Real.rpow_nonneg hp.le _)
    _ = _ := by
      rw [integral_const_mul]
      change M*(∫ t in Ioi x,(τ t)^(-σ))=_
      rw [he,show -σ+1=1-s.re-k by dsimp only [σ];ring]
      rw [show s.re+(k:ℝ)-1= -(1-s.re-k) by ring,div_neg,neg_div]

/-- The conditionally convergent order-k tail is bounded throughout Re s > -k using
the next Bernoulli function and one integration by parts. -/
theorem norm_hurwitzBernoulliRemainder_le (k : ℕ) {a x M : ℝ} (hx : 0<x+a)
    (hM : ∀ t, |bernoulliKernel (k+1) t|≤M) {s : ℂ} (hs : 0<s.re+k) :
    ‖hurwitzBernoulliRemainder k a x s‖ ≤
      M*(x+a)^(-(s.re+k))*(1+‖s+k‖/(s.re+k)) := by
  have h := norm_hurwitzBernoulliTail_le (k+1) hx hM (s:=s) (by push_cast;linarith)
  push_cast at h
  rw [show 1-s.re-((k:ℝ)+1)= -(s.re+k) by ring,
    show s.re+((k:ℝ)+1)-1=s.re+k by ring] at h
  unfold hurwitzBernoulliRemainder
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,Complex.norm_cpow_eq_rpow_re_of_pos hx,norm_mul]
  simp only [Complex.neg_re,Complex.add_re,Complex.natCast_re]
  apply (add_le_add (mul_le_mul_of_nonneg_right (hM x) (Real.rpow_nonneg hx.le _))
    (mul_le_mul_of_nonneg_left h (norm_nonneg _))).trans_eq
  ring

end AnalyticNumberTheory.RiemannZeta
