import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Logarithmic separation from finitely many real points -/

noncomputable section

open Finset MeasureTheory intervalIntegral
open scoped Classical Interval Real

namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

private lemma log_distance_integral_lower {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    -2 ≤ ∫ t in (1/2:ℝ)..(3/4:ℝ), Real.log (t-a) := by
  rw [intervalIntegral.integral_comp_sub_right]
  have h := intervalIntegral.integral_mono_interval (c:=(-1:ℝ)) (d:=1)
    (a:=1/2-a) (b:=3/4-a) (f:=fun x : ℝ => -Real.log x)
    (by linarith [ha.2]) (by linarith) (by linarith [ha.1]) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      change 0 ≤ -Real.log x
      apply neg_nonneg.mpr
      rw [←Real.log_abs]
      exact Real.log_nonpos (abs_nonneg _) (abs_le.mpr ⟨hx.1.le,hx.2⟩))
    intervalIntegrable_log'.neg
  simp only [intervalIntegral.integral_neg] at h
  have hfull : (∫ x in (-1:ℝ)..1, Real.log x) = -2 := by
    rw [integral_log]; norm_num
  linarith

/-- A radius in `[1/2,3/4]` with product separation from any finite family of
real numbers in `[0,1]`. Repeated radii are allowed. -/
theorem exists_radius_prod_distance {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ S, a i ∈ Set.Icc (0:ℝ) 1) :
    ∃ r ∈ Set.Icc (1/2:ℝ) (3/4), Real.exp (-(8*(S.card:ℝ)+1)) ≤ ∏ i ∈ S, |r-a i| := by
  let g (t : ℝ) := ∑ i ∈ S, Real.log (t-a i)
  have hi (i : ι) : IntervalIntegrable (fun t => Real.log (t-a i)) volume (1/2:ℝ) (3/4:ℝ) := by
    simpa only [sub_add_cancel] using
      (intervalIntegrable_log' (a:=1/2-a i) (b:=3/4-a i)).comp_sub_right (a i)
  have hlow : -2*(S.card:ℝ) ≤ ∫ t in (1/2:ℝ)..(3/4:ℝ), g t := by
    rw [show (∫ t in (1/2:ℝ)..(3/4:ℝ), g t) = ∑ i ∈ S, (∫ t in (1/2:ℝ)..(3/4:ℝ), Real.log (t-a i))
      from intervalIntegral.integral_finsetSum (fun i _ => hi i)]
    simpa only [sum_const,nsmul_eq_mul,mul_comm (S.card:ℝ)] using sum_le_sum fun i h => log_distance_integral_lower (ha i h)
  have hg : IntervalIntegrable g volume (1/2:ℝ) (3/4:ℝ) := by
    have he : g = (∑ i ∈ S, fun t => Real.log (t-a i)) := by ext t; simp [g]
    rw [he]
    exact IntervalIntegrable.sum S (fun i _ => hi i)
  by_contra! h
  have hub : (∫ t in (1/2:ℝ)..(3/4:ℝ), g t) ≤ ∫ _t in (1/2:ℝ)..(3/4:ℝ), -(8*(S.card:ℝ)+1) := by
    apply intervalIntegral.integral_mono_ae_restrict (by norm_num) hg intervalIntegrable_const
    have hne : ∀ᵐ x : ℝ ∂volume, ∀ i ∈ S, x ≠ a i := by
      apply (ae_ball_iff (S:=(S:Set ι)) S.countable_toSet).mpr
      exact fun i _ => volume.ae_ne (a i)
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with t ht ht'
    have hlt := h t ht
    have hprod : 0 < ∏ i ∈ S, |t-a i| := prod_pos fun i hi => abs_pos.mpr (sub_ne_zero.mpr (ht' i hi))
    have hl := Real.log_lt_log hprod hlt
    rw [Real.log_exp,Real.log_prod (fun i hi => (abs_pos.mpr (sub_ne_zero.mpr (ht' i hi))).ne')] at hl
    simpa only [g,Real.log_abs] using hl.le
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hub
  linarith

/-- The product separation also holds for arbitrary real points: projecting them
to [0,1] only decreases their distances from a radius in [1/2,3/4]. -/
theorem exists_radius_prod_distance_real {ι : Type*} (S : Finset ι) (γ : ι → ℝ) :
    ∃ t ∈ Set.Icc (1/2 : ℝ) (3/4), Real.exp (-(8*(S.card : ℝ)+1)) ≤ ∏ n ∈ S, |t-γ n| := by
  let a (n : ι) := min 1 (max 0 (γ n))
  have ha (n : ι) : a n ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  obtain ⟨t, ht, hp⟩ := exists_radius_prod_distance S a (fun n _ => ha n)
  refine ⟨t, ht, hp.trans (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun n _ => ?_))⟩
  by_cases h₀ : γ n ≤ 0
  · simp only [a, max_eq_left h₀, min_eq_right zero_le_one, sub_zero]
    rw [abs_of_nonneg (by linarith [ht.1] : 0 ≤ t), abs_of_nonneg (by linarith [ht.1])]
    linarith
  by_cases h₁ : γ n ≤ 1
  · simp [a, max_eq_right (le_of_not_ge h₀), min_eq_right h₁]
  · simp only [a, max_eq_right (le_of_not_ge h₀), min_eq_left (le_of_not_ge h₁)]
    rw [abs_of_nonpos (by linarith [ht.2] : t-1 ≤ 0), abs_of_nonpos (by linarith [ht.2])]
    linarith

/-- Given points within 2d of T, some ordinate in [T,T+d] avoids all of them
and has total logarithmic loss at most 8N+1. Points may occur with multiplicity. -/
theorem exists_point_logarithmic_separation {ι : Type*} (S : Finset ι) (γ : ι → ℝ)
    {T d : ℝ} (hd : 0 < d) (hγ : ∀ i ∈ S, |γ i-T| ≤ 2*d) :
    ∃ t ∈ Set.Icc T (T+d), (∀ i ∈ S, 0 < |t-γ i| ∧ |t-γ i| ≤ 4*d) ∧
      ∑ i ∈ S, -Real.log (|t-γ i|/(4*d)) ≤ 8*(S.card : ℝ)+1 := by
  let a (i : ι) := (γ i-T+2*d)/(4*d)
  have hd₄ : 0 < 4*d := by positivity
  have ha (i : ι) (hi : i ∈ S) : a i ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hγ i hi)
    exact ⟨div_nonneg (by linarith) hd₄.le, (div_le_one hd₄).mpr (by linarith)⟩
  obtain ⟨r, hr, hprod⟩ := exists_radius_prod_distance S a ha
  let t := T+(4*r-2)*d
  have ht : t ∈ Set.Icc T (T+d) := by
    constructor <;> dsimp only [t] <;> nlinarith [mul_nonneg (sub_nonneg.mpr hr.1) hd.le,
      mul_nonneg (sub_nonneg.mpr hr.2) hd.le]
  have he (i : ι) : |r-a i| = |t-γ i|/(4*d) := by
    rw [show r-a i = (t-γ i)/(4*d) by dsimp [a,t]; field_simp [hd.ne']; ring,
      abs_div, abs_of_pos hd₄]
  have hp := (Real.exp_pos _).trans_le hprod
  have hne (i : ι) (hi : i ∈ S) : 0 < |r-a i| := by
    refine (abs_nonneg _).lt_of_ne' fun heq => hp.ne' ?_
    exact Finset.prod_eq_zero hi heq
  have hlog := Real.log_le_log (Real.exp_pos _) hprod
  rw [Real.log_exp, Real.log_prod (fun i hi => (hne i hi).ne')] at hlog
  refine ⟨t, ht, fun i hi => ⟨?_, ?_⟩, ?_⟩
  · exact (div_pos_iff_of_pos_right hd₄).mp ((he i) ▸ hne i hi)
  · obtain ⟨hl, hu⟩ := abs_le.mp (hγ i hi)
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · simp_rw [← he, Finset.sum_neg_distrib]
    linarith

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
