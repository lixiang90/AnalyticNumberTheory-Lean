import AnalyticNumberTheory.AnalyticTools.Summation.MonotoneTails
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # From ordinary improper convergence to absolute convergence on monotone tails -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.Summation

private theorem tail_sign {f : ℝ → ℝ} {b : ℝ}
    (h : MonotoneOn f (Ici b) ∨ AntitoneOn f (Ici b)) :
    ∃ d ≥ b, ∃ c : ℝ, ∀ t ≥ d, ‖f t‖ = c * f t := by
  rcases h with hp | hn
  · by_cases hpos : ∃ x ≥ b, 0 ≤ f x
    · obtain ⟨x,hx,hfx⟩ := hpos
      exact ⟨x,hx,1,fun t ht => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hfx.trans (hp hx (hx.trans ht) ht)),one_mul]⟩
    · push Not at hpos
      exact ⟨b,le_rfl,-1,fun t ht => by rw [Real.norm_eq_abs,abs_of_neg (hpos t ht),neg_one_mul]⟩
  · by_cases hneg : ∃ x ≥ b, f x ≤ 0
    · obtain ⟨x,hx,hfx⟩ := hneg
      exact ⟨x,hx,-1,fun t ht => by
        rw [Real.norm_eq_abs,abs_of_nonpos ((hn hx (hx.trans ht) ht).trans hfx),neg_one_mul]⟩
    · push Not at hneg
      exact ⟨b,le_rfl,1,fun t ht => by rw [Real.norm_eq_abs,abs_of_pos (hneg t ht),one_mul]⟩

private theorem tail_sign_left {f : ℝ → ℝ} {a : ℝ}
    (h : MonotoneOn f (Iic a) ∨ AntitoneOn f (Iic a)) :
    ∃ d ≤ a, ∃ c : ℝ, ∀ t ≤ d, ‖f t‖ = c * f t := by
  have h' : MonotoneOn (fun t => f (-t)) (Ici (-a)) ∨ AntitoneOn (fun t => f (-t)) (Ici (-a)) := by
    have hmem {x : ℝ} (hx : x ∈ Ici (-a)) : -x ∈ Iic a :=
      mem_Iic.mpr (neg_le.mp (mem_Ici.mp hx))
    rcases h with h | h
    · exact Or.inr fun _ hx _ hy hxy => h (hmem hy) (hmem hx) (neg_le_neg hxy)
    · exact Or.inl fun _ hx _ hy hxy => h (hmem hy) (hmem hx) (neg_le_neg hxy)
  obtain ⟨d,hd,c,hc⟩ := tail_sign h'
  refine ⟨-d,by linarith,c,fun t ht => ?_⟩
  simpa using hc (-t) (by linarith)

/-- If a locally integrable real function is monotone on each tail and
both improper integrals converge separately, it is absolutely integrable.
No sign conditions on the original tails are needed. -/
theorem integrable_of_improper_monotone_tails {f : ℝ → ℝ}
    (hi : ∀ u v, IntervalIntegrable f volume u v)
    {a b : ℝ} (hab : a ≤ b)
    (hl : MonotoneOn f (Iic a) ∨ AntitoneOn f (Iic a))
    (hr : MonotoneOn f (Ici b) ∨ AntitoneOn f (Ici b))
    {L R : ℝ} (hL : Tendsto (fun x => ∫ t in x..0, f t) atBot (𝓝 L))
    (hR : Tendsto (fun x => ∫ t in (0:ℝ)..x, f t) atTop (𝓝 R)) :
    Integrable f := by
  obtain ⟨u,hu,c,hc⟩ := tail_sign_left hl
  obtain ⟨v,hv,d,hd⟩ := tail_sign hr
  have h₁ : IntegrableOn f (Iic u) := by
    apply integrableOn_Iic_of_intervalIntegral_norm_tendsto
      (c * (L - ∫ t in u..0, f t)) u (fun i => (hi i u).1) tendsto_id
    apply ((hL.sub_const _).const_mul c).congr'
    filter_upwards [eventually_le_atBot u] with x hx
    have he := intervalIntegral.integral_add_adjacent_intervals (hi x u) (hi u 0)
    change c * ((∫ t in x..0, f t) - (∫ t in u..0, f t)) = ∫ t in x..u, ‖f t‖
    rw [← he,add_sub_cancel_right,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx]
    exact fun t ht => (hc t ht.2).symm
  have h₂ : IntegrableOn f (Ioi v) := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_tendsto
      (d * (R - ∫ t in (0:ℝ)..v, f t)) v (fun i => (hi v i).1) tendsto_id
    apply ((hR.sub_const _).const_mul d).congr'
    filter_upwards [eventually_ge_atTop v] with x hx
    have he := intervalIntegral.integral_add_adjacent_intervals (hi 0 v) (hi v x)
    change d * ((∫ t in (0:ℝ)..x, f t) - (∫ t in (0:ℝ)..v, f t)) = ∫ t in v..x, ‖f t‖
    rw [← he,add_sub_cancel_left,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx]
    exact fun t ht => (hd t ht.1).symm
  have huv := hu.trans (hab.trans hv)
  have h₃ := (h₁.union ((intervalIntegrable_iff_integrableOn_Icc_of_le huv).mp (hi u v))).union h₂
  rwa [Iic_union_Icc_eq_Iic huv,Iic_union_Ioi,integrableOn_univ] at h₃

end AnalyticNumberTheory.AnalyticTools.Summation
