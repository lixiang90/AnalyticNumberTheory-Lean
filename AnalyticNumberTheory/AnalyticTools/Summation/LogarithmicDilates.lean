import AnalyticNumberTheory.AnalyticTools.Summation.IntegratedDilates

/-! # Transfer of a logarithmic summatory law through multiplicative smoothing -/

noncomputable section
open Real Finset MeasureTheory

namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- A signed kernel of arbitrary mass transfers a logarithmic summatory law.
The mass multiplies the logarithm and constant, while its logarithmic moment
supplies a further correction. This includes cutoffs with vanishing mass. -/
theorem abs_smoothed_logarithmic_mean_mass {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (w₀ : w 0 = 0)
    {C K δ : ℝ} (hK : 0 ≤ K)
    (hW : ∀ {v : ℝ}, 0 < v → |(∑ n ∈ Icc 1 ⌊v⌋₊, w n) - log v - C| ≤ K*v^(-δ))
    {D : ℝ → ℝ} (hD : IntegrableOn D (Set.Ioi 0))
    (hL : IntegrableOn (fun t : ℝ => |log t| * |D t|) (Set.Ioi 0))
    (hP : IntegrableOn (fun t : ℝ => t^δ * |D t|) (Set.Ioi 0))
    {x : ℝ} (hx : 0 < x) (hs : Summable (fun n : ℕ => w n * ∫ t in Set.Ioc 0 (x/n), D t)) :
    |(∑' n : ℕ, w n * ∫ t in Set.Ioc 0 (x/n), D t) -
      ((log x + C)*(∫ t in Set.Ioi 0, D t) - ∫ t in Set.Ioi 0, log t * D t)| ≤
        (K*x^(-δ)) * ∫ t in Set.Ioi 0, t^δ * |D t| := by
  let W (n : ℕ) := ∑ d ∈ Icc 1 n, w d
  let V (t : ℝ) := W ⌊x/t⌋₊
  let M := log x + C
  let k := K*x^(-δ)
  have hV : Measurable V := (measurable_of_countable W).comp (by fun_prop : Measurable fun t : ℝ => ⌊x/t⌋₊)
  have hV₀ (t : ℝ) : 0 ≤ V t := sum_nonneg (fun n _ => hw n)
  have hR (t : ℝ) (ht : 0 < t) : |V t - M + log t| ≤ k*t^δ := by
    have H := hW (div_pos hx ht)
    rw [Real.log_div hx.ne' ht.ne', Real.div_rpow hx.le ht.le, Real.rpow_neg ht.le, div_inv_eq_mul] at H
    simpa only [V, W, M, k, ← mul_assoc, show ∀ a b c e : ℝ, a-(b-c)-e=a-(b+e)+c by intros; ring] using H
  have hDabs : IntegrableOn (fun t => |D t|) (Set.Ioi 0) := by simpa only [IntegrableOn, Real.norm_eq_abs] using hD.norm
  have hB : IntegrableOn (fun t => V t*|D t|) (Set.Ioi 0) := by
    apply (((hDabs.const_mul |M|).add hL).add (hP.const_mul k)).mono'
      (hV.aestronglyMeasurable.mul hDabs.aestronglyMeasurable)
    apply (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ ?_)
    intro t ht
    have hpoint : V t ≤ |M| + |log t| + k*t^δ := by
      linarith only [(le_abs_self _).trans (hR t ht), le_abs_self M, neg_abs_le (log t)]
    change ‖V t * |D t|‖ ≤ |M| * |D t| + |log t| * |D t| + k*(t^δ * |D t|)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hV₀ _) (abs_nonneg _))]
    exact (mul_le_mul_of_nonneg_right hpoint (abs_nonneg _)).trans_eq (by ring)
  rw [tsum_integrated_dilates hw w₀ hD hx hB hs]
  have hVd : IntegrableOn (fun t => V t*D t) (Set.Ioi 0) :=
    hB.mono' (hV.aestronglyMeasurable.mul hD.aestronglyMeasurable) (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hV₀ _)])
  have hLD : IntegrableOn (fun t => log t * D t) (Set.Ioi 0) :=
    hL.mono' (Real.measurable_log.aestronglyMeasurable.mul hD.aestronglyMeasurable) (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_mul])
  let R (t : ℝ) := V t*D t - M*D t + log t*D t
  have hsum : (∫ t in Set.Ioi 0, R t) =
      (∫ t in Set.Ioi 0, V t*D t) - (M*(∫ t in Set.Ioi 0, D t) - ∫ t in Set.Ioi 0, log t*D t) := by
    dsimp only [R]
    rw [integral_add (hVd.sub' (hD.const_mul M)) hLD, integral_sub hVd (hD.const_mul M),
      integral_const_mul]
    ring
  change |(∫ t in Set.Ioi 0, V t*D t) - (M*_ - _)| ≤ _
  rw [← hsum, ← integral_const_mul]
  have hInt : IntegrableOn R (Set.Ioi 0) := by
    simpa only [IntegrableOn, R, Pi.add_def] using (hVd.sub' (hD.const_mul M)).add hLD
  have hh := norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioi 0)) R
  rw [Real.norm_eq_abs] at hh
  apply hh.trans
  apply setIntegral_mono_on (μ := volume) hInt.norm (hP.const_mul k) measurableSet_Ioi
  intro t ht
  dsimp only [R]
  rw [Real.norm_eq_abs, show V t*D t - M*D t + log t*D t = (V t-M+log t)*D t by ring, abs_mul]
  exact (mul_le_mul_of_nonneg_right (hR t ht) (abs_nonneg _)).trans_eq (by ring)

/-- A normalized kernel transfers a logarithmic summatory law with power saving.
Its signed logarithmic moment changes the constant, and its absolute δ-moment
bounds the new remainder. All endpoints are positive real numbers. -/
theorem abs_smoothed_logarithmic_mean {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (w₀ : w 0 = 0)
    {C K δ : ℝ} (hK : 0 ≤ K)
    (hW : ∀ {v : ℝ}, 0 < v → |(∑ n ∈ Icc 1 ⌊v⌋₊, w n) - log v - C| ≤ K*v^(-δ))
    {D : ℝ → ℝ} (hD : IntegrableOn D (Set.Ioi 0)) (hMass : (∫ t in Set.Ioi 0, D t) = 1)
    (hL : IntegrableOn (fun t : ℝ => |log t| * |D t|) (Set.Ioi 0))
    (hP : IntegrableOn (fun t : ℝ => t^δ * |D t|) (Set.Ioi 0))
    {x : ℝ} (hx : 0 < x) (hs : Summable (fun n : ℕ => w n * ∫ t in Set.Ioc 0 (x/n), D t)) :
    |(∑' n : ℕ, w n * ∫ t in Set.Ioc 0 (x/n), D t) -
      (log x + C - ∫ t in Set.Ioi 0, log t * D t)| ≤
        (K*x^(-δ)) * ∫ t in Set.Ioi 0, t^δ * |D t| := by
  simpa only [hMass, mul_one] using
    (abs_smoothed_logarithmic_mean_mass hw w₀ hK hW hD hL hP hx hs)

end AnalyticNumberTheory.AnalyticTools.Summation
