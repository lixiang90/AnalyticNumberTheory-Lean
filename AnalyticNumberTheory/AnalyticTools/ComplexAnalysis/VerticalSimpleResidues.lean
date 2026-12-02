import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.RectangleResidues
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.VerticalLineShift

/-! # Shifting full vertical integrals across finitely many simple poles -/

noncomputable section

open Complex Real Set Filter MeasureTheory Finset
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- Shift the two integrable vertical sides across a finite set of simple
poles. Quadratic decay is needed only at large height, uniformly across
the strip, and the ordinates of the poles may differ. -/
theorem integral_verticalLines_sub_sum_residues {f : ℂ → ℂ} {a b D T : ℝ} (hab : a<b)
    (Z : Finset ℂ) (r : ℂ → ℂ) (hZ : ∀ p∈Z,p.re∈Ioo a b)
    (hreg : ∀ z : ℂ, z.re∈Icc a b → z∉Z → DifferentiableAt ℂ f z)
    (hpole : ∀ p∈Z,HasSimplePrincipalPartAt f p (r p))
    (ha : Integrable (fun t : ℝ => f ((a:ℂ)+t*I))) (hb : Integrable (fun t : ℝ => f ((b:ℂ)+t*I)))
    (hd : ∀ x∈Icc a b, ∀ t : ℝ, T≤|t| → ‖f ((x:ℂ)+t*I)‖≤D/(1+t^2)) :
    (∫ t : ℝ, f ((b:ℂ)+t*I))-(∫ t : ℝ, f ((a:ℂ)+t*I))=2*π*∑ p∈Z,r p := by
  let V (x t : ℝ) := f ((x:ℂ)+t*I)
  let E (t : ℝ) := ∫ x in a..b,V x t
  have he (t : ℝ) (ht : T≤|t|) : ‖E t‖≤((b-a)*D)/(1+t^2) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b) (f:=fun x => V x t)
      (C:=D/(1+t^2)) (fun x hx => hd x (Ioc_subset_Icc_self (by simpa only [uIoc_of_le hab.le] using hx)) t ht)
    rw [abs_of_nonneg (sub_nonneg.mpr hab.le)] at hh
    exact hh.trans_eq (by ring)
  have hlim : Tendsto (fun t : ℝ => ((b-a)*D)/(1+t^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by decide : 2≠0)))
  have hEu : Tendsto E atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (by
      filter_upwards [eventually_ge_atTop T] with t ht; exact he t (ht.trans (le_abs_self t))) hlim)
  have hEl : Tendsto (fun t => E (-t)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (by
      filter_upwards [eventually_ge_atTop T] with t ht
      simpa only [neg_sq] using he (-t) (by rw [abs_neg]; exact ht.trans (le_abs_self t))) hlim)
  have hl := intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  have hr := intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  have hI : Tendsto (fun _ : ℝ => I) atTop (𝓝 I) := tendsto_const_nhds
  have H := (((hEl.sub hEu).add (hI.mul hr)).sub (hI.mul hl))
  change Tendsto (fun t : ℝ => E (-t)-E t+I*(∫ y in (-t)..t,V b y)-I*(∫ y in (-t)..t,V a y))
    atTop (𝓝 (0-0+I*(∫ y,V b y)-I*(∫ y,V a y))) at H
  let M := ∑ p∈Z,|p.im|
  have hM : 0≤M := sum_nonneg fun p _ => abs_nonneg p.im
  have HH : ∀ᶠ t : ℝ in atTop, E (-t)-E t+I*(∫ y in (-t)..t,V b y)-I*(∫ y in (-t)..t,V a y)
      =2*π*I*∑ p∈Z,r p := by
    filter_upwards [eventually_gt_atTop M] with t ht
    have hz (p : ℂ) (hp : p∈Z) : p.im∈Ioo (-t) t := by
      have hh : |p.im|≤M := single_le_sum (fun z _ => abs_nonneg z.im) hp
      exact abs_lt.mp (hh.trans_lt ht)
    have hrect := rectangleBoundary_eq_sum_simpleResidues (f:=f) hab (show -t<t by linarith) Z r
      (fun p hp => ⟨hZ p hp,hz p hp⟩) (fun z h => hreg z h.1) hpole
    simpa only [rectangleBoundary,Complex.ofReal_neg,E,V] using hrect
  have heq := tendsto_nhds_unique H (tendsto_const_nhds.congr' (HH.mono fun _ h => h.symm))
  change (∫ t,V b t)-(∫ t,V a t) = _
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination heq

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
