import AnalyticNumberTheory.AnalyticTools.Summation.LogarithmicWindowTails
import AnalyticNumberTheory.AnalyticTools.ReciprocalHeightIntegrals
import AnalyticNumberTheory.DirichletSeries.LogPerronDifferenceBounds

/-! # Logarithmic moments with a sharp Perron weight on the whole line -/

noncomputable section
open Complex Real Filter MeasureTheory
open AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.DirichletSeries

/-- A truncated reciprocal-height moment with k logarithms gives a
whole-line moment with the same k logarithms and the sharp Perron weight.
The constant depends only on k. -/
theorem sharpPerron_integral_of_truncated_moment (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {σ H q B : ℝ} {a : ℝ → ℝ}, 0 < σ → 2 ≤ H → 1 ≤ q → 0 ≤ B →
    Continuous a → (∀ t, 0 ≤ a t) →
    (∀ T : ℝ, H ≤ T → (∫ t in -T..T, a t/‖(σ : ℂ)+t*I‖) ≤ B*(Real.log (q*T))^k) →
    Integrable (fun t : ℝ => sharpPerronWeight σ H t*a t) ∧
      (∫ t : ℝ, sharpPerronWeight σ H t*a t) ≤ C*B*(Real.log (q*H))^k := by
  obtain ⟨C,hC,use⟩ := integral_of_logarithmic_window_mean k
  refine ⟨C,hC,?_⟩
  intro σ H q B a hσ hH hq hB ca ha moment
  let d (t : ℝ) := ‖(σ : ℂ)+t*I‖
  let L := Real.log (q*H)
  have hd (t : ℝ) : 0 < d t := norm_pos_iff.mpr fun h => hσ.ne' (by simpa using congrArg Complex.re h)
  have cd : Continuous d := by dsimp only [d]; fun_prop
  have hH₀ : 0 < H := by linarith
  have hqH : 2 ≤ q*H := hH.trans (le_mul_of_one_le_left hH₀.le hq)
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hqH
  have hL₀ := (Real.log_pos one_lt_two).le.trans hL
  let f (t : ℝ) := a t/d t
  let g (t : ℝ) := sharpPerronWeight σ H t*a t
  have cf : Continuous f := ca.div cd fun t => (hd t).ne'
  have cg : Continuous g := (continuous_sharpPerronWeight hσ H).mul ca
  have hf (t : ℝ) : 0 ≤ f t := div_nonneg (ha _) (hd _).le
  have hg (t : ℝ) : 0 ≤ g t := mul_nonneg (sharpPerronWeight_nonneg hH₀.le _ _) (ha _)
  have hc (t : ℝ) : g t ≤ f t :=
    (mul_le_mul_of_nonneg_right (min_le_left (d t)⁻¹ (H/(d t)^2)) (ha t)).trans_eq (by dsimp only [f];ring)
  have hy (j : ℕ) (t : ℝ) (ht : (2 : ℝ)^j*H ≤ |t|) : g t ≤ f t/(2 : ℝ)^j := by
    have him : |t| ≤ d t := by simpa only [d,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,
      Complex.ofReal_re,zero_add] using Complex.abs_im_le_norm ((σ : ℂ)+t*I)
    have hdiv : H/d t ≤ 1/(2 : ℝ)^j := (div_le_div_iff₀ (hd t) (by positivity)).mpr (by linarith only [ht,him])
    apply (mul_le_mul_of_nonneg_right (min_le_right (d t)⁻¹ (H/(d t)^2)) (ha t)).trans
    calc H/(d t)^2*a t = H/d t*f t := by dsimp only [f]; field_simp
         _ ≤ (1/(2 : ℝ)^j)*f t := mul_le_mul_of_nonneg_right hdiv (hf t)
         _ = _ := by ring
  have hm (j : ℕ) : (∫ t in -((2 : ℝ)^j*H)..(2 : ℝ)^j*H, f t) ≤
      (B*L^k)*((j : ℝ)+1)^k := by
    have hp : 1 ≤ (2 : ℝ)^j := one_le_pow₀ (by norm_num)
    have ht := le_mul_of_one_le_left hH₀.le hp
    have he : Real.log (q*((2 : ℝ)^j*H)) = L+(j : ℝ)*Real.log 2 := by
      rw [show q*((2 : ℝ)^j*H)=(q*H)*(2 : ℝ)^j by ring,
        Real.log_mul (by linarith : q*H≠0) (by positivity), Real.log_pow]
    have hbound : L+(j : ℝ)*Real.log 2 ≤ L*((j : ℝ)+1) := by
      nlinarith only [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) j)]
    apply (moment _ ht).trans
    rw [he]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity [Real.log_pos one_lt_two]) hbound k) hB).trans_eq
    rw [mul_pow];ring
  obtain ⟨hI,hb⟩ := use hH₀ (mul_nonneg hB (pow_nonneg hL₀ k)) cf cg hf hg hc hy hm
  exact ⟨hI,hb.trans_eq (by ring)⟩

private theorem norm_vertical_mono {σ τ : ℝ} (hσ : 0 ≤ σ) (hστ : σ ≤ τ) (t : ℝ) :
    ‖(σ : ℂ)+t*I‖ ≤ ‖(τ : ℂ)+t*I‖ := by
  have hs (y : ℝ) : ‖(y : ℂ)+t*I‖^2=y^2+t^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply];simp [sq]
  nlinarith only [hs σ,hs τ,pow_le_pow_left₀ hσ hστ 2,norm_nonneg ((τ : ℂ)+t*I)]

/-- The total mass of the sharp weight is logarithmic in H, uniformly
on all vertical lines with real part at least one half. -/
theorem sharpPerronWeight_integral : ∃ C : ℝ, 0 < C ∧ ∀ {σ H : ℝ}, 1/2 ≤ σ → 2 ≤ H →
    Integrable (sharpPerronWeight σ H) ∧ (∫ t : ℝ, sharpPerronWeight σ H t) ≤ C*Real.log H := by
  obtain ⟨K,hK,window⟩ := sharpPerron_integral_of_truncated_moment 1
  refine ⟨K*72,by positivity,?_⟩
  intro σ H hσ hH
  have hσ₀ : 0 < σ := by linarith
  have hd (v : ℝ) (hv : 0 < v) (t : ℝ) : 0 < ‖(v : ℂ)+t*I‖ :=
    norm_pos_iff.mpr fun he => hv.ne' (by simpa using congrArg Complex.re he)
  have cont (v : ℝ) (hv : 0 < v) : Continuous (fun t : ℝ => 1/‖(v : ℂ)+t*I‖) := by
    exact continuous_const.div (by fun_prop) fun t => (hd v hv t).ne'
  have h := window (q:=1) (B:=72) (a:=fun _ => 1) hσ₀ hH le_rfl (by norm_num)
    continuous_const (fun _ => zero_le_one) (fun T ht => ?_)
  · simpa only [mul_one,one_mul,pow_one] using h
  have hT := hH.trans ht
  have hb := critical_perron_integral_of_linear_mean (f:=fun _ => 1) continuous_const
    (fun _ => zero_le_one) hT (by norm_num : (0 : ℝ) ≤ 2) (fun u _ _ => by simp; linarith)
  have hm := intervalIntegral.integral_mono_on (μ:=volume) (show -T ≤ T by linarith)
    ((cont σ hσ₀).intervalIntegrable ..) ((cont (1/2) (by norm_num)).intervalIntegrable ..)
    (fun t _ => one_div_le_one_div_of_le (hd _ (by norm_num) t) (norm_vertical_mono (by norm_num) hσ t))
  apply hm.trans
  rw [show ((1/2 : ℝ) : ℂ) = 1/2 by norm_num]
  apply hb.trans
  simp only [one_mul,pow_one]
  have h₂ : 1/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog := Real.log_le_log zero_lt_two hT
  have hratio : Real.log T / Real.log 2 ≤ 2*Real.log T := (div_le_iff₀ (Real.log_pos one_lt_two)).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right h₂ ((Real.log_pos one_lt_two).le.trans hlog)])
  linarith

end AnalyticNumberTheory.DirichletSeries
