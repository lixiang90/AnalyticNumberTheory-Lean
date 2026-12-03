import AnalyticNumberTheory.AnalyticTools.Summation.DyadicWindowMeans
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Passing from logarithmic window means to an integral on the whole line -/

noncomputable section
open Real Filter MeasureTheory Set
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- A mass growing like a fixed power of the dyadic height index remains
integrable after damping by one factor of two per annulus. The constant
is uniform in the starting height H, the functions, and the mass bound B. -/
theorem integral_of_logarithmic_window_mean (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {H B : ℝ} {f g : ℝ → ℝ}, 0 < H → 0 ≤ B → Continuous f → Continuous g →
    (∀ t, 0 ≤ f t) → (∀ t, 0 ≤ g t) → (∀ t, g t ≤ f t) →
    (∀ (j : ℕ) (t : ℝ), (2 : ℝ)^j*H ≤ |t| → g t ≤ f t/(2 : ℝ)^j) →
    (∀ j : ℕ, (∫ t in -((2 : ℝ)^j*H)..(2 : ℝ)^j*H, f t) ≤ B*((j : ℝ)+1)^k) →
    Integrable g ∧ (∫ t : ℝ, g t) ≤ C*B := by
  obtain ⟨K,hK,window⟩ := localized_dyadic_mean k
  refine ⟨2*K,by positivity,?_⟩
  intro H B f g hH hB cf cg hf hg hcentral htail hmass
  let F (t : ℝ) := (1+|t|/H)*f t
  have cF : Continuous F := (continuous_const.add (continuous_abs.div_const H)).mul cf
  have hF (t : ℝ) : 0 ≤ F t := mul_nonneg (by positivity) (hf t)
  have hc (t : ℝ) : g t ≤ 1*F t := by
    rw [one_mul]
    exact (hcentral t).trans (le_mul_of_one_le_left (hf t) (le_add_of_nonneg_right (by positivity)))
  have hdy (j : ℕ) (t : ℝ) (ht : (2 : ℝ)^j*H ≤ |t|) :
      g t ≤ (4*1/(2 : ℝ)^(2*j))*F t := by
    let u := (2 : ℝ)^j
    have hu : 0 < u := by dsimp only [u]; positivity
    have hr : u ≤ |t|/H := (le_div_iff₀ hH).mpr ht
    have he : (2 : ℝ)^(2*j)=u^2 := by dsimp only [u]; rw [Nat.mul_comm 2 j,pow_mul]
    rw [he,mul_one]
    apply (htail j t ht).trans
    calc f t/(2 : ℝ)^j = ((1/u^2)*u)*f t := by dsimp only [u];field_simp
         _ ≤ ((4/u^2)*(1+|t|/H))*f t := mul_le_mul_of_nonneg_right
           (mul_le_mul (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 4) (sq_nonneg u))
             (by linarith only [hr]) hu.le (by positivity)) (hf t)
         _ = _ := by dsimp only [F];ring
  have hm (j : ℕ) : (∫ t in -((2 : ℝ)^j*H)..(2 : ℝ)^j*H, F t) ≤
      (2*B)*(2 : ℝ)^j*((j : ℝ)+1)^k := by
    let u := (2 : ℝ)^j
    have hu : 1 ≤ u := one_le_pow₀ (by norm_num)
    have hab : -(u*H) ≤ u*H := neg_le_self (mul_nonneg (zero_le_one.trans hu) hH.le)
    have h := intervalIntegral.integral_mono_on (μ:=volume) hab (cF.intervalIntegrable ..)
      ((cf.const_mul (2*u)).intervalIntegrable ..) (fun t ht => ?_)
    · change (∫ t in -(u*H)..u*H,F t) ≤ ∫ t in -(u*H)..u*H,(2*u)*f t at h
      rw [intervalIntegral.integral_const_mul] at h
      exact (h.trans (mul_le_mul_of_nonneg_left (hmass j) (by positivity))).trans_eq (by dsimp only [u];ring)
    · have hr : |t|/H ≤ u := (div_le_iff₀ hH).mpr (abs_le.mpr ht)
      exact mul_le_mul_of_nonneg_right (by linarith only [hu,hr] : 1+|t|/H ≤ 2*u) (hf t)
  have hall := window hH.le (by norm_num : (0 : ℝ) ≤ 1) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB)
    cF cg hF hc hdy hm
  let u (j : ℕ) := (2 : ℝ)^j*H
  have hu : Tendsto u atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ)<2)).atTop_mul_const hH
  have bound (j : ℕ) : (∫ t in -(u j)..u j, g t) ≤ (2*K)*B :=
    (hall j).trans_eq (by ring)
  have hi : Integrable g := by
    apply integrable_of_intervalIntegral_norm_bounded ((2*K)*B) (fun j => ?_) (tendsto_neg_atTop_atBot.comp hu) hu
    · exact Eventually.of_forall fun j => by simpa only [Function.comp_apply,Real.norm_of_nonneg (hg _)] using bound j
    · exact cg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact ⟨hi,le_of_tendsto (intervalIntegral_tendsto_integral hi (tendsto_neg_atTop_atBot.comp hu) hu)
    (Eventually.of_forall bound)⟩

end AnalyticNumberTheory.AnalyticTools.Summation
